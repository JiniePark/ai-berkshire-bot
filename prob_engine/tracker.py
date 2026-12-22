import os
import json
import pandas as pd
import numpy as np

LEDGER_PATH = "data/prob_ledger/events_ledger.csv"
STATE_PATH = "data/prob_ledger/stock_history_state.json"


def load_ledger() -> pd.DataFrame:
    if os.path.exists(LEDGER_PATH):
        df = pd.read_csv(LEDGER_PATH, dtype={"stock_code": str, "rcept_no": str})
        return df
    cols = [
        "rcept_no", "event_date", "stock_code", "corp_name", "signal_type",
        "is_correction", "report_nm", "regime", "hist_count_1y", "risk_flag_1y",
        "t0_close", "t0_daily_gain_pct", "window_days", "elapsed_days",
        "mfe_pct", "mae_pct", "status"
    ]
    return pd.DataFrame(columns=cols)


def load_history_state() -> dict:
    if os.path.exists(STATE_PATH):
        with open(STATE_PATH, "r", encoding="utf-8") as f:
            return json.load(f)
    return {}


def save_ledger_and_state(ledger: pd.DataFrame, state: dict):
    os.makedirs(os.path.dirname(LEDGER_PATH), exist_ok=True)
    ledger.to_csv(LEDGER_PATH, index=False, encoding="utf-8-sig")
    with open(STATE_PATH, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2)


def classify_signal(report_nm: str, keyword_map: dict) -> str:
    nm = str(report_nm)
    for sig, kws in keyword_map.items():
        if any(k in nm for k in kws):
            return sig
    return ""


def append_new_events(
    ledger: pd.DataFrame,
    state: dict,
    disc_df: pd.DataFrame,
    regime_df: pd.DataFrame,
    cfg: dict
) -> pd.DataFrame:
    if disc_df.empty:
        return ledger

    existing_ids = set(ledger["rcept_no"].astype(str).tolist()) if not ledger.empty else set()
    regime_map = dict(zip(regime_df["date"], regime_df["regime"])) if not regime_df.empty else {}
    primary_win = cfg["primary_window_days"]
    kw_map = cfg["signal_keywords"]

    new_rows = []
    for _, row in disc_df.iterrows():
        rno = str(row["rcept_no"]).strip()
        if rno in existing_ids:
            continue

        sig = classify_signal(row["report_nm"], kw_map)
        if not sig:
            continue

        code = str(row["stock_code"]).zfill(6)
        raw_dt = str(row["rcept_dt"]).strip()
        ev_date = f"{raw_dt[:4]}-{raw_dt[4:6]}-{raw_dt[6:8]}" if len(raw_dt) == 8 else raw_dt
        is_corr = 1 if "기재정정" in str(row["report_nm"]) else 0

        # 종목별 공시 History 상태 누적
        st = state.get(code, {"counts": {}, "risk_hits": 0})
        prev_cnt = st["counts"].get(sig, 0)
        st["counts"][sig] = prev_cnt + 1
        if sig in ("DILUTION_RISK", "GOVERNANCE_RISK"):
            st["risk_hits"] = st.get("risk_hits", 0) + 1
        state[code] = st

        new_rows.append({
            "rcept_no": rno,
            "event_date": ev_date,
            "stock_code": code,
            "corp_name": str(row["corp_name"]).strip(),
            "signal_type": sig,
            "is_correction": is_corr,
            "report_nm": str(row["report_nm"]).strip(),
            "regime": regime_map.get(ev_date, "NEUTRAL"),
            "hist_count_1y": prev_cnt,
            "risk_flag_1y": 1 if st.get("risk_hits", 0) > 0 else 0,
            "t0_close": np.nan,
            "t0_daily_gain_pct": np.nan,
            "window_days": primary_win,
            "elapsed_days": 0,
            "mfe_pct": 0.0,
            "mae_pct": 0.0,
            "status": "ACTIVE"
        })
        existing_ids.add(rno)

    if new_rows:
        ledger = pd.concat([ledger, pd.DataFrame(new_rows)], ignore_index=True)
    return ledger


def update_mfe_mae(ledger: pd.DataFrame, fetch_ohlcv_fn, end_date: str) -> pd.DataFrame:
    """ACTIVE 상태 종목들의 T0가 대비 장중 최고가(MFE)/최저가(MAE)를 갱신하고 만료 시 CLOSED 처리합니다."""
    if ledger.empty:
        return ledger

    active_idx = ledger.index[ledger["status"] == "ACTIVE"].tolist()
    if not active_idx:
        return ledger

    # 종목별로 한 번만 OHLCV 호출해 API/속도 절약
    by_code = {}
    for idx in active_idx:
        code = str(ledger.at[idx, "stock_code"]).zfill(6)
        by_code.setdefault(code, []).append(idx)

    for code, indices in by_code.items():
        min_date = min(str(ledger.at[i, "event_date"]) for i in indices)
        ohlcv = fetch_ohlcv_fn(code, min_date, end_date)
        if ohlcv.empty:
            continue

        for idx in indices:
            ev_dt = str(ledger.at[idx, "event_date"])
            win = int(ledger.at[idx, "window_days"])
            sub = ohlcv[ohlcv["date"] >= ev_dt].copy()
            if sub.empty:
                continue

            t0_close = float(sub.iloc[0]["Close"])
            if t0_close <= 0:
                continue

            t0_open = float(sub.iloc[0]["Open"])
            daily_gain = ((t0_close - t0_open) / t0_open * 100.0) if t0_open > 0 else 0.0

            # 보유기간(거래일) 슬라이스
            hold_sub = sub.iloc[:win + 1]
            elapsed = max(0, len(hold_sub) - 1)

            if len(hold_sub) > 1:
                after = hold_sub.iloc[1:]
                mfe = ((float(after["High"].max()) - t0_close) / t0_close) * 100.0
                mae = ((float(after["Low"].min()) - t0_close) / t0_close) * 100.0
            else:
                mfe, mae = 0.0, 0.0

            ledger.at[idx, "t0_close"] = round(t0_close, 2)
            ledger.at[idx, "t0_daily_gain_pct"] = round(daily_gain, 2)
            ledger.at[idx, "elapsed_days"] = elapsed
            ledger.at[idx, "mfe_pct"] = round(mfe, 2)
            ledger.at[idx, "mae_pct"] = round(mae, 2)
            if elapsed >= win:
                ledger.at[idx, "status"] = "CLOSED"

    return ledger
