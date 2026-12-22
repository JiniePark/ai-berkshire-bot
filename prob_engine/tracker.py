import os
import re
import json
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta

import numpy as np
import pandas as pd

LEDGER_PATH = "data/prob_ledger/events_ledger.csv"
STATE_PATH = "data/prob_ledger/stock_history_state.json"

LEDGER_COLUMNS = [
    "rcept_no", "event_date", "stock_code", "corp_name", "corp_cls",
    "signal_type", "is_correction", "report_nm", "regime",
    "hist_count_1y", "risk_flag_1y",
    "t0_close", "t0_daily_gain_pct", "pre_20d_ret_pct", "vol_ratio_5d",
    "curr_close", "curr_ret_pct", "end_ret_pct",
    "window_days", "elapsed_days",
    "mfe_pct", "mae_pct", "mfe_day", "mae_day",
    "first_touch_20", "first_touch_30",
    "status",
]

_STR_COLS = {"rcept_no", "event_date", "stock_code", "corp_name", "corp_cls", "signal_type", "report_nm", "regime", "first_touch_20", "first_touch_30", "status"}
_NUM_COLS = {
    "is_correction", "hist_count_1y", "risk_flag_1y",
    "t0_close", "t0_daily_gain_pct", "pre_20d_ret_pct", "vol_ratio_5d",
    "curr_close", "curr_ret_pct", "end_ret_pct",
    "window_days", "elapsed_days", "mfe_pct", "mae_pct", "mfe_day", "mae_day",
}


def _normalize_text(text: str) -> str:
    s = re.sub(r"\s+", "", str(text or ""))
    return s.replace("ㆍ", "·").replace("･", "·")


def is_correction_report(report_nm: str) -> bool:
    nm = _normalize_text(report_nm)
    return ("[기재정정]" in nm) or ("[첨부정정]" in nm) or ("기재정정" in nm)


def classify_signal(report_nm: str, keyword_map: dict) -> str:
    nm = _normalize_text(report_nm)
    for sig, rule in keyword_map.items():
        if isinstance(rule, dict):
            inc = [_normalize_text(k) for k in rule.get("include", [])]
            exc = [_normalize_text(k) for k in rule.get("exclude", [])]
            if any(k and k in nm for k in inc) and not any(k and k in nm for k in exc):
                return sig
        else:
            inc = [_normalize_text(k) for k in (rule or [])]
            if any(k and k in nm for k in inc):
                return sig
    return ""


def is_event_valid_by_cfg(row, cfg: dict) -> tuple:
    """현재 config.json 규칙으로 기존 원장 행의 유효성을 재검증합니다."""
    if cfg.get("skip_corrections", True):
        is_corr = int(row["is_correction"]) if pd.notna(row.get("is_correction")) else 0
        if is_corr == 1 or is_correction_report(row.get("report_nm", "")):
            return (False, "correction")

    allowed_cls = set(cfg.get("allowed_corp_cls", []))
    c_cls = str(row.get("corp_cls", "")).strip()
    if allowed_cls and c_cls and c_cls not in allowed_cls:
        return (False, "corp_cls")

    matched_sig = classify_signal(row.get("report_nm", ""), cfg.get("signal_keywords", {}))
    if not matched_sig or matched_sig != str(row.get("signal_type", "")).strip():
        return (False, "keyword")

    return (True, "")


def load_ledger() -> pd.DataFrame:
    if os.path.exists(LEDGER_PATH):
        df = pd.read_csv(
            LEDGER_PATH,
            dtype={c: str for c in _STR_COLS},
            low_memory=False,
        )
        for col in LEDGER_COLUMNS:
            if col not in df.columns:
                df[col] = "" if col in _STR_COLS else np.nan
        for col in _STR_COLS:
            df[col] = df[col].fillna("").astype(str).str.strip()
        for col in _NUM_COLS:
            df[col] = pd.to_numeric(df[col], errors="coerce")
        df["stock_code"] = df["stock_code"].apply(lambda x: x.zfill(6) if x else "")
        df["window_days"] = df["window_days"].fillna(60).astype(int)
        df["elapsed_days"] = df["elapsed_days"].fillna(0).astype(int)
        df["is_correction"] = df["is_correction"].fillna(0).astype(int)
        df["hist_count_1y"] = df["hist_count_1y"].fillna(0).astype(int)
        df["risk_flag_1y"] = df["risk_flag_1y"].fillna(0).astype(int)
        return df[LEDGER_COLUMNS]
    return pd.DataFrame(columns=LEDGER_COLUMNS)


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


def append_new_events(
    ledger: pd.DataFrame,
    state: dict,
    disc_df: pd.DataFrame,
    regime_df: pd.DataFrame,
    cfg: dict,
) -> pd.DataFrame:
    if disc_df.empty:
        return ledger

    existing_ids = set(ledger["rcept_no"].astype(str).tolist()) if not ledger.empty else set()
    dedup_same_day = cfg.get("dedup_same_day_signal", True)
    seen_day_sig = set()
    if dedup_same_day and not ledger.empty:
        for _, r in ledger[["event_date", "stock_code", "signal_type"]].iterrows():
            seen_day_sig.add((str(r["event_date"]), str(r["stock_code"]).zfill(6), str(r["signal_type"])))

    regime_map = dict(zip(regime_df["date"], regime_df["regime"])) if not regime_df.empty else {}
    primary_win = int(cfg["primary_window_days"])
    kw_map = cfg["signal_keywords"]
    skip_corr = cfg.get("skip_corrections", True)

    new_rows = []
    skipped_corr = 0
    skipped_dup = 0

    for _, row in disc_df.iterrows():
        rno = str(row["rcept_no"]).strip()
        if rno in existing_ids:
            continue

        report_nm = str(row["report_nm"]).strip()
        is_corr = 1 if is_correction_report(report_nm) else 0
        if skip_corr and is_corr:
            skipped_corr += 1
            continue

        sig = classify_signal(report_nm, kw_map)
        if not sig:
            continue

        code = str(row["stock_code"]).zfill(6)
        raw_dt = str(row["rcept_dt"]).strip()
        ev_date = f"{raw_dt[:4]}-{raw_dt[4:6]}-{raw_dt[6:8]}" if len(raw_dt) == 8 else raw_dt

        day_key = (ev_date, code, sig)
        if dedup_same_day and day_key in seen_day_sig:
            skipped_dup += 1
            continue

        st = state.get(code, {"counts": {}, "risk_hits": 0})
        prev_cnt = int(st["counts"].get(sig, 0))
        st["counts"][sig] = prev_cnt + 1
        if sig in ("DILUTION_RISK", "GOVERNANCE_RISK"):
            st["risk_hits"] = int(st.get("risk_hits", 0)) + 1
        state[code] = st

        new_rows.append({
            "rcept_no": rno,
            "event_date": ev_date,
            "stock_code": code,
            "corp_name": str(row["corp_name"]).strip(),
            "corp_cls": str(row.get("corp_cls", "")).strip(),
            "signal_type": sig,
            "is_correction": is_corr,
            "report_nm": report_nm,
            "regime": regime_map.get(ev_date, "NEUTRAL"),
            "hist_count_1y": prev_cnt,
            "risk_flag_1y": 1 if st.get("risk_hits", 0) > 0 else 0,
            "t0_close": np.nan,
            "t0_daily_gain_pct": np.nan,
            "pre_20d_ret_pct": np.nan,
            "vol_ratio_5d": np.nan,
            "curr_close": np.nan,
            "curr_ret_pct": np.nan,
            "end_ret_pct": np.nan,
            "window_days": primary_win,
            "elapsed_days": 0,
            "mfe_pct": 0.0,
            "mae_pct": 0.0,
            "mfe_day": np.nan,
            "mae_day": np.nan,
            "first_touch_20": "",
            "first_touch_30": "",
            "status": "ACTIVE",
        })
        existing_ids.add(rno)
        seen_day_sig.add(day_key)

    if new_rows:
        ledger = pd.concat([ledger, pd.DataFrame(new_rows)], ignore_index=True)
    print(
        f"[INFO] 신규 시그널 추가: {len(new_rows)}건 (정정제외={skipped_corr}, 당일중복제외={skipped_dup}, 누적={len(ledger)}건)",
        flush=True,
    )
    return ledger


def _calc_first_touch(after_df: pd.DataFrame, t0_close: float, th_pct: float) -> str:
    if after_df.empty or t0_close <= 0:
        return "NONE"
    up_lvl = t0_close * (1.0 + th_pct / 100.0)
    dn_lvl = t0_close * (1.0 - th_pct / 100.0)
    for _, r in after_df.iterrows():
        hit_up = float(r["High"]) >= up_lvl
        hit_dn = float(r["Low"]) <= dn_lvl
        if hit_up and hit_dn:
            return "BOTH_SAME_DAY"
        if hit_up:
            return "UP"
        if hit_dn:
            return "DOWN"
    return "NONE"


def _compute_metrics_from_ohlcv(ohlcv: pd.DataFrame, ev_dt: str, win: int) -> dict | None:
    sub = ohlcv[ohlcv["date"] >= ev_dt].copy()
    if sub.empty:
        return None

    t0_close = float(sub.iloc[0]["Close"])
    if t0_close <= 0:
        return None

    t0_open = float(sub.iloc[0]["Open"])
    t0_vol = float(sub.iloc[0]["Volume"]) if pd.notna(sub.iloc[0]["Volume"]) else 0.0
    pre = ohlcv[ohlcv["date"] < ev_dt]

    if len(pre) >= 1 and float(pre.iloc[-1]["Close"]) > 0:
        prev_close = float(pre.iloc[-1]["Close"])
        daily_gain = ((t0_close - prev_close) / prev_close) * 100.0
    elif t0_open > 0:
        daily_gain = ((t0_close - t0_open) / t0_open) * 100.0
    else:
        daily_gain = 0.0

    pre_20d_ret = np.nan
    if len(pre) >= 20 and float(pre.iloc[-20]["Close"]) > 0:
        pre_20d_ret = round(((t0_close - float(pre.iloc[-20]["Close"])) / float(pre.iloc[-20]["Close"])) * 100.0, 2)

    vol_ratio_5d = np.nan
    if len(pre) >= 5:
        avg_v5 = float(pre.iloc[-5:]["Volume"].mean())
        if avg_v5 > 0:
            vol_ratio_5d = round(t0_vol / avg_v5, 2)

    hold_sub = sub.iloc[: win + 1]
    elapsed = max(0, len(hold_sub) - 1)
    curr_close = float(sub.iloc[-1]["Close"])
    curr_ret = ((curr_close - t0_close) / t0_close) * 100.0
    end_close = float(hold_sub.iloc[-1]["Close"])
    end_ret = ((end_close - t0_close) / t0_close) * 100.0

    mfe, mae = 0.0, 0.0
    mfe_day, mae_day = np.nan, np.nan
    ft20, ft30 = "NONE", "NONE"

    if len(hold_sub) > 1:
        after = hold_sub.iloc[1:].reset_index(drop=True)
        highs = after["High"].astype(float)
        lows = after["Low"].astype(float)
        mfe_pos = int(highs.idxmax())
        mae_pos = int(lows.idxmin())
        mfe = ((float(highs.iloc[mfe_pos]) - t0_close) / t0_close) * 100.0
        mae = ((float(lows.iloc[mae_pos]) - t0_close) / t0_close) * 100.0
        mfe_day = mfe_pos + 1
        mae_day = mae_pos + 1
        ft20 = _calc_first_touch(after, t0_close, 20.0)
        ft30 = _calc_first_touch(after, t0_close, 30.0)

    return {
        "t0_close": round(t0_close, 2),
        "t0_daily_gain_pct": round(daily_gain, 2),
        "pre_20d_ret_pct": pre_20d_ret,
        "vol_ratio_5d": vol_ratio_5d,
        "curr_close": round(curr_close, 2),
        "curr_ret_pct": round(curr_ret, 2),
        "end_ret_pct": round(end_ret, 2),
        "elapsed_days": elapsed,
        "mfe_pct": round(mfe, 2),
        "mae_pct": round(mae, 2),
        "mfe_day": mfe_day,
        "mae_day": mae_day,
        "first_touch_20": ft20,
        "first_touch_30": ft30,
        "status": "CLOSED" if elapsed >= win else "ACTIVE",
    }


def update_mfe_mae(
    ledger: pd.DataFrame,
    fetch_ohlcv_fn,
    end_date: str,
    include_closed: bool = False,
    only_missing_ft: bool = False,
) -> pd.DataFrame:
    """병렬 OHLCV 수집으로 MFE/MAE·선도달(First-Touch)·만료수익률·가격/수급 근거를 갱신합니다."""
    if ledger.empty:
        return ledger

    if include_closed:
        if only_missing_ft:
            mask = (ledger["status"] == "ACTIVE") | (ledger["first_touch_20"].fillna("") == "")
        else:
            mask = pd.Series(True, index=ledger.index)
    else:
        mask = ledger["status"] == "ACTIVE"

    target_idx = ledger.index[mask].tolist()
    if not target_idx:
        return ledger

    by_code = {}
    for idx in target_idx:
        code = str(ledger.at[idx, "stock_code"]).zfill(6)
        by_code.setdefault(code, []).append(idx)

    total_codes = len(by_code)
    print(
        f"[INFO] OHLCV 병렬 추적 시작: {total_codes}개 종목 ({len(target_idx)}건 이벤트 | include_closed={include_closed})",
        flush=True,
    )

    def _fetch_one(code: str, indices: list):
        min_ev = min(str(ledger.at[i, "event_date"]) for i in indices)
        fetch_from = (datetime.strptime(min_ev, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d")
        return code, indices, fetch_ohlcv_fn(code, fetch_from, end_date)

    done = 0
    ok = 0
    with ThreadPoolExecutor(max_workers=8) as executor:
        futures = [executor.submit(_fetch_one, c, idxs) for c, idxs in by_code.items()]
        for fut in as_completed(futures):
            code, indices, ohlcv = fut.result()
            done += 1
            if not ohlcv.empty:
                ok += 1
                for idx in indices:
                    ev_dt = str(ledger.at[idx, "event_date"])
                    win = int(ledger.at[idx, "window_days"])
                    m = _compute_metrics_from_ohlcv(ohlcv, ev_dt, win)
                    if not m:
                        continue
                    for k, v in m.items():
                        ledger.at[idx, k] = v
            if done % 50 == 0 or done == total_codes:
                print(f"[PROGRESS] OHLCV {done}/{total_codes} 종목 완료 (성공 {ok})", flush=True)

    return ledger


def refresh_candidates_live(candidates: list, fetch_ohlcv_fn, end_date: str) -> dict:
    """weekly/monthly 모드에서도 최종 후보 종목들의 최신가·등락률·직전20일·거래량 배수를 즉시 갱신합니다."""
    if not candidates:
        return {}

    by_code = {}
    for c in candidates:
        code = str(c["stock_code"]).zfill(6)
        ev_dt = str(c["event_date"])
        by_code.setdefault(code, min(ev_dt, by_code.get(code, ev_dt)))

    print(f"[INFO] 후보 종목 실시간 시세·거래량 보강 시작: {len(by_code)}개 종목", flush=True)

    def _fetch_one(code: str, min_ev: str):
        fetch_from = (datetime.strptime(min_ev, "%Y-%m-%d") - timedelta(days=45)).strftime("%Y-%m-%d")
        return code, fetch_ohlcv_fn(code, fetch_from, end_date)

    ohlcv_map = {}
    with ThreadPoolExecutor(max_workers=8) as executor:
        futures = [executor.submit(_fetch_one, code, dt) for code, dt in by_code.items()]
        for fut in as_completed(futures):
            code, df = fut.result()
            if not df.empty:
                ohlcv_map[code] = df

    live_map = {}
    for c in candidates:
        code = str(c["stock_code"]).zfill(6)
        df = ohlcv_map.get(code)
        if df is None or df.empty:
            continue
        m = _compute_metrics_from_ohlcv(df, str(c["event_date"]), int(c.get("window_days", 60)))
        if m:
            key = f"{code}|{c['event_date']}"
            live_map[key] = m

    print(f"[INFO] 후보 종목 실시간 보강 완료: {len(live_map)}건", flush=True)
    return live_map
