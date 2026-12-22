import os
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta

import numpy as np
import pandas as pd

LEDGER_PATH = "data/prob_ledger/events_ledger.csv"
LEDGER_COLS = [
    "rcept_no", "event_date", "stock_code", "corp_name", "signal_type",
    "report_nm", "regime", "t0_close", "t0_daily_gain_pct", "cur_ret_pct",
    "window_days", "elapsed_days", "mfe_pct", "mae_pct", "status",
]
CORRECTION_TAGS = ("기재정정", "첨부정정", "첨부추가", "정정신고")


def _compact(text: str) -> str:
    s = re.sub(r"\s+", "", str(text or ""))
    return s.replace("·", "ㆍ")


def load_ledger() -> pd.DataFrame:
    if not os.path.exists(LEDGER_PATH):
        return pd.DataFrame(columns=LEDGER_COLS)

    df = pd.read_csv(LEDGER_PATH, dtype={"stock_code": str, "rcept_no": str})
    for col in LEDGER_COLS:
        if col not in df.columns:
            df[col] = np.nan
    df = df[LEDGER_COLS].copy()
    df["rcept_no"] = df["rcept_no"].astype(str).str.strip()
    df["stock_code"] = df["stock_code"].astype(str).str.strip().str.zfill(6)
    for col in ("t0_close", "t0_daily_gain_pct", "cur_ret_pct", "mfe_pct", "mae_pct"):
        df[col] = pd.to_numeric(df[col], errors="coerce")
    df["window_days"] = pd.to_numeric(df["window_days"], errors="coerce").fillna(60).astype(int)
    df["elapsed_days"] = pd.to_numeric(df["elapsed_days"], errors="coerce").fillna(0).astype(int)
    return df


def save_ledger(ledger: pd.DataFrame):
    os.makedirs(os.path.dirname(LEDGER_PATH), exist_ok=True)
    out = ledger[LEDGER_COLS].copy()
    out.to_csv(LEDGER_PATH, index=False, encoding="utf-8-sig")


def classify_signal(report_nm: str, cfg: dict) -> str:
    norm_nm = _compact(report_nm)
    for sig, rule in cfg.get("signal_keywords", {}).items():
        if isinstance(rule, list):
            includes, excludes = rule, []
        else:
            includes = rule.get("include", [])
            excludes = rule.get("exclude", [])
        if any(_compact(k) in norm_nm for k in includes):
            if any(_compact(ex) in norm_nm for ex in excludes):
                return ""
            return sig
    return ""


def append_new_events(
    ledger: pd.DataFrame,
    disc_df: pd.DataFrame,
    regime_df: pd.DataFrame,
    cfg: dict,
) -> pd.DataFrame:
    if disc_df.empty:
        return ledger

    existing_ids = set(ledger["rcept_no"].astype(str)) if not ledger.empty else set()
    existing_day_sig = (
        set(zip(ledger["event_date"].astype(str), ledger["stock_code"].astype(str), ledger["signal_type"].astype(str)))
        if not ledger.empty
        else set()
    )
    regime_map = dict(zip(regime_df["date"], regime_df["regime"])) if not regime_df.empty else {}
    primary_win = int(cfg["primary_window_days"])
    allowed_cls = set(cfg.get("allowed_corp_cls", ["Y", "K"]))
    skip_corr = bool(cfg.get("skip_corrections", True))
    dedup_day = bool(cfg.get("dedup_same_day_signal", True))
    has_corp_cls = "corp_cls" in disc_df.columns

    skipped_corr = 0
    skipped_dup = 0
    skipped_mkt = 0
    new_rows = []

    for _, row in disc_df.iterrows():
        rno = str(row["rcept_no"]).strip()
        if rno in existing_ids:
            continue

        if has_corp_cls:
            cls_val = str(row.get("corp_cls", "")).strip()
            if cls_val and cls_val not in allowed_cls:
                skipped_mkt += 1
                continue

        report_nm = str(row["report_nm"]).strip()
        if skip_corr and any(tag in _compact(report_nm) for tag in CORRECTION_TAGS):
            skipped_corr += 1
            continue

        sig = classify_signal(report_nm, cfg)
        if not sig:
            continue

        code = str(row["stock_code"]).strip().zfill(6)
        raw_dt = str(row["rcept_dt"]).strip()
        ev_date = f"{raw_dt[:4]}-{raw_dt[4:6]}-{raw_dt[6:8]}" if len(raw_dt) == 8 else raw_dt

        day_sig_key = (ev_date, code, sig)
        if dedup_day and day_sig_key in existing_day_sig:
            skipped_dup += 1
            continue

        new_rows.append({
            "rcept_no": rno,
            "event_date": ev_date,
            "stock_code": code,
            "corp_name": str(row["corp_name"]).strip(),
            "signal_type": sig,
            "report_nm": report_nm,
            "regime": regime_map.get(ev_date, "NEUTRAL"),
            "t0_close": np.nan,
            "t0_daily_gain_pct": np.nan,
            "cur_ret_pct": np.nan,
            "window_days": primary_win,
            "elapsed_days": 0,
            "mfe_pct": 0.0,
            "mae_pct": 0.0,
            "status": "ACTIVE",
        })
        existing_ids.add(rno)
        existing_day_sig.add(day_sig_key)

    if new_rows:
        new_df = pd.DataFrame(new_rows, columns=LEDGER_COLS)
        ledger = new_df if ledger.empty else pd.concat([ledger, new_df], ignore_index=True)

    print(
        f"[INFO] 신규 시그널 추가: {len(new_rows)}건 "
        f"(정정제외={skipped_corr} / 중복제외={skipped_dup} / 시장제외={skipped_mkt} / 누적={len(ledger)}건)",
        flush=True,
    )
    return ledger


def update_mfe_mae(ledger: pd.DataFrame, fetch_ohlcv_fn, end_date: str) -> pd.DataFrame:
    if ledger.empty:
        return ledger

    active_idx = ledger.index[ledger["status"] == "ACTIVE"].tolist()
    if not active_idx:
        return ledger

    by_code = {}
    for idx in active_idx:
        code = str(ledger.at[idx, "stock_code"]).zfill(6)
        by_code.setdefault(code, []).append(idx)

    total_codes = len(by_code)
    print(f"[INFO] OHLCV 병렬 추적 시작: {total_codes}개 종목 ({len(active_idx)}건 이벤트)", flush=True)

    def _job(item):
        code, indices = item
        min_dt = min(str(ledger.at[i, "event_date"]) for i in indices)
        fetch_start = (datetime.strptime(min_dt, "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")
        try:
            df = fetch_ohlcv_fn(code, fetch_start, end_date)
        except Exception:
            df = pd.DataFrame()
        return code, df

    ohlcv_map = {}
    ok_cnt = 0
    done_cnt = 0
    with ThreadPoolExecutor(max_workers=8) as executor:
        futures = [executor.submit(_job, item) for item in by_code.items()]
        for fut in as_completed(futures):
            code, df = fut.result()
            done_cnt += 1
            if df is not None and not df.empty:
                ohlcv_map[code] = df
                ok_cnt += 1
            if done_cnt % 50 == 0 or done_cnt == total_codes:
                print(f"[PROGRESS] OHLCV {done_cnt}/{total_codes} 종목 완료 (성공 {ok_cnt})", flush=True)

    # DataFrame 수정은 메인 스레드에서만 수행
    for code, indices in by_code.items():
        ohlcv = ohlcv_map.get(code)
        if ohlcv is None or ohlcv.empty:
            continue

        ohlcv = ohlcv.copy()
        for col in ("Open", "High", "Low", "Close"):
            ohlcv[col] = pd.to_numeric(ohlcv[col], errors="coerce")
        ohlcv = ohlcv.dropna(subset=["Close"]).sort_values("date")

        for idx in indices:
            ev_dt = str(ledger.at[idx, "event_date"])
            win = int(ledger.at[idx, "window_days"])
            sub = ohlcv[ohlcv["date"] >= ev_dt]
            if sub.empty:
                continue

            t0_close = float(sub.iloc[0]["Close"])
            if t0_close <= 0:
                continue

            prev_sub = ohlcv[ohlcv["date"] < ev_dt]
            if not prev_sub.empty and float(prev_sub.iloc[-1]["Close"]) > 0:
                prev_close = float(prev_sub.iloc[-1]["Close"])
                daily_gain = (t0_close - prev_close) / prev_close * 100.0
            else:
                t0_open = float(sub.iloc[0]["Open"]) if pd.notna(sub.iloc[0]["Open"]) else 0.0
                daily_gain = ((t0_close - t0_open) / t0_open * 100.0) if t0_open > 0 else np.nan

            hold_sub = sub.iloc[: win + 1]
            elapsed = max(0, len(hold_sub) - 1)
            cur_close = float(hold_sub.iloc[-1]["Close"])
            cur_ret = (cur_close - t0_close) / t0_close * 100.0

            if len(hold_sub) > 1:
                after = hold_sub.iloc[1:]
                mfe = (float(after["High"].max()) - t0_close) / t0_close * 100.0
                mae = (float(after["Low"].min()) - t0_close) / t0_close * 100.0
            else:
                mfe, mae = 0.0, 0.0

            ledger.at[idx, "t0_close"] = round(t0_close, 2)
            ledger.at[idx, "t0_daily_gain_pct"] = round(daily_gain, 2) if pd.notna(daily_gain) else np.nan
            ledger.at[idx, "cur_ret_pct"] = round(cur_ret, 2)
            ledger.at[idx, "elapsed_days"] = elapsed
            ledger.at[idx, "mfe_pct"] = round(mfe, 2)
            ledger.at[idx, "mae_pct"] = round(mae, 2)
            if elapsed >= win:
                ledger.at[idx, "status"] = "CLOSED"

    return ledger
