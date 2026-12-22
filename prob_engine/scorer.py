import json
import os
import numpy as np
import pandas as pd

MATRIX_PATH = "data/prob_ledger/probability_matrix.json"


def _to_float(val, default=None):
    if val is None or (isinstance(val, float) and np.isnan(val)):
        return default
    try:
        v = float(val)
        return default if np.isnan(v) or np.isinf(v) else v
    except (TypeError, ValueError):
        return default


def _calc_probs(df: pd.DataFrame, thresholds: list[int], m_smooth: float, prior_up: dict, prior_dn: dict):
    n = len(df)
    mfe = pd.to_numeric(df.get("mfe_pct"), errors="coerce").dropna()
    mae = pd.to_numeric(df.get("mae_pct"), errors="coerce").dropna()

    up_probs = {}
    dn_probs = {}
    for th in thresholds:
        up_hits = int((mfe >= th).sum()) if len(mfe) else 0
        up_base = len(mfe)
        p_up = (up_hits + m_smooth * prior_up.get(f"+{th}%", 0.25)) / (up_base + m_smooth) if up_base else prior_up.get(f"+{th}%", 0.25)
        up_probs[f"+{th}%"] = round(float(p_up), 4)

        dn_hits = int((mae <= -th).sum()) if len(mae) else 0
        dn_base = len(mae)
        p_dn = (dn_hits + m_smooth * prior_dn.get(f"-{th}%", 0.25)) / (dn_base + m_smooth) if dn_base else prior_dn.get(f"-{th}%", 0.25)
        dn_probs[f"-{th}%"] = round(float(p_dn), 4)

    p20_up = up_probs.get("+20%", 0.0)
    p20_dn = max(dn_probs.get("-20%", 0.0), 0.05)
    rr_ratio = round(float(p20_up / p20_dn), 2)

    return {
        "n": int(n),
        "avg_mfe_pct": round(float(mfe.mean()), 2) if len(mfe) else 0.0,
        "avg_mae_pct": round(float(mae.mean()), 2) if len(mae) else 0.0,
        "up_probs": up_probs,
        "down_probs": dn_probs,
        "rr_ratio": rr_ratio,
    }


def build_probability_matrix(ledger_df: pd.DataFrame, cfg: dict) -> dict:
    thresholds = cfg.get("thresholds_pct", [20, 30, 40, 50])
    m_smooth = float(cfg.get("bayesian_smoothing_m", 10))

    closed = ledger_df[ledger_df.get("status") == "CLOSED"].copy() if "status" in ledger_df.columns else ledger_df.copy()
    if closed.empty:
        return {"by_signal": {}, "by_bucket": {}}

    global_prior_up = {f"+{th}%": 0.25 for th in thresholds}
    global_prior_dn = {f"-{th}%": 0.25 for th in thresholds}

    by_signal = {}
    for sig, grp in closed.groupby("signal_type"):
        by_signal[str(sig)] = _calc_probs(grp, thresholds, m_smooth, global_prior_up, global_prior_dn)

    by_bucket = {}
    for (sig, regime), grp in closed.groupby(["signal_type", "regime"]):
        key = f"{sig}__{regime}"
        prior_up = by_signal.get(str(sig), {}).get("up_probs", global_prior_up)
        prior_dn = by_signal.get(str(sig), {}).get("down_probs", global_prior_dn)
        by_bucket[key] = _calc_probs(grp, thresholds, m_smooth, prior_up, prior_dn)

    return {"by_signal": by_signal, "by_bucket": by_bucket}


def save_matrix(matrix: dict, path: str = MATRIX_PATH):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(matrix, f, ensure_ascii=False, indent=2)


def load_matrix(path: str = MATRIX_PATH) -> dict:
    if not os.path.exists(path):
        return {"by_signal": {}, "by_bucket": {}}
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def score_active_targets(
    ledger_df: pd.DataFrame,
    matrix: dict,
    cfg: dict,
    as_of_date: str | None = None,
    min_event_date: str | None = None,
) -> dict:
    rules = cfg.get("targeting_rules", {})
    min_p20 = float(rules.get("upside_min_p20", 0.45))
    min_rr = float(rules.get("upside_min_rr_ratio", 1.5))
    alert_min_p20 = float(rules.get("downside_alert_min_p20", 0.45))
    max_t0_gain = float(cfg.get("chase_filter_max_daily_gain_pct", 4.0))
    min_n = int(cfg.get("min_sample_alert", 15))
    report_top_n = int(cfg.get("report_top_n", 20))

    by_bucket = matrix.get("by_bucket", {}) if isinstance(matrix, dict) else {}
    by_signal = matrix.get("by_signal", {}) if isinstance(matrix, dict) else {}

    active = ledger_df[ledger_df.get("status") == "ACTIVE"].copy() if "status" in ledger_df.columns else ledger_df.copy()
    if "event_date" in active.columns:
        ev_dates = active["event_date"].astype(str).str.slice(0, 10)
        if as_of_date:
            active = active[ev_dates <= str(as_of_date)[:10]]
            ev_dates = active["event_date"].astype(str).str.slice(0, 10)
        if min_event_date:
            active = active[ev_dates >= str(min_event_date)[:10]]

    recent_bad_codes = set()
    if "signal_type" in ledger_df.columns and "stock_code" in ledger_df.columns:
        bad_df = ledger_df[ledger_df["signal_type"].isin(["DILUTION_RISK", "GOVERNANCE_RISK"])]
        recent_bad_codes = set(bad_df["stock_code"].astype(str).str.strip())

    upside, watch, downside = [], [], []

    for _, row in active.iterrows():
        sig = str(row.get("signal_type", "")).strip()
        regime = str(row.get("regime", "NEUTRAL")).strip()
        code = str(row.get("stock_code", "")).strip()
        rcept_no = str(row.get("rcept_no", "")).strip()

        bucket_stat = by_bucket.get(f"{sig}__{regime}")
        signal_stat = by_signal.get(sig)
        stat = bucket_stat if (bucket_stat and int(bucket_stat.get("n", 0) or 0) >= min_n) else (signal_stat or bucket_stat or {})

        n = int(stat.get("n", 0) or 0)
        reliable = n >= min_n
        up_probs = stat.get("up_probs", {"+20%": 0.0, "+30%": 0.0})
        dn_probs = stat.get("down_probs", {"-20%": 0.0, "-30%": 0.0})
        p20_up = float(up_probs.get("+20%", 0.0) or 0.0)
        p20_dn = float(dn_probs.get("-20%", 0.0) or 0.0)
        rr = float(stat.get("rr_ratio", 0.0) or 0.0)

        t0_gain = _to_float(row.get("t0_daily_gain_pct"))
        cur_ret = _to_float(row.get("cur_ret_pct"))

        item = {
            "rcept_no": rcept_no,
            "event_date": str(row.get("event_date", ""))[:10],
            "stock_code": code,
            "corp_name": str(row.get("corp_name", "")).strip(),
            "signal_type": sig,
            "report_nm": str(row.get("report_nm", "")).strip(),
            "regime": regime,
            "sample_n": n,
            "reliable": reliable,
            "t0_daily_gain_pct": t0_gain,
            "cur_ret_pct": cur_ret,
            "up_probs": up_probs,
            "down_probs": dn_probs,
            "rr_ratio": rr,
        }

        has_bad = sig in ("DILUTION_RISK", "GOVERNANCE_RISK") or (
            code in recent_bad_codes and sig not in ("BUYBACK_BURN", "DIVIDEND")
        )
        chase_ok = (t0_gain is None) or (t0_gain <= max_t0_gain)

        if not has_bad and chase_ok and reliable and p20_up >= min_p20 and rr >= min_rr:
            upside.append(item)
        elif not has_bad and chase_ok and sig in ("BUYBACK_BURN", "DIVIDEND", "ORDER_WIN") and rr >= 1.0:
            watch.append(item)

        if sig in ("GOVERNANCE_RISK", "DILUTION_RISK") or (reliable and p20_dn >= alert_min_p20):
            alert_item = dict(item)
            alert_item["reason"] = "악재공시" if sig in ("GOVERNANCE_RISK", "DILUTION_RISK") else "하락확률"
            downside.append(alert_item)

    upside.sort(key=lambda x: (x["event_date"], x["rr_ratio"], x["up_probs"].get("+20%", 0.0)), reverse=True)
    watch.sort(key=lambda x: (x["event_date"], x["reliable"], x["rr_ratio"]), reverse=True)
    downside.sort(key=lambda x: (x["event_date"], x["signal_type"] == "GOVERNANCE_RISK", x["down_probs"].get("-20%", 0.0)), reverse=True)

    return {
        "upside_targets": upside[:report_top_n],
        "watch_targets": watch[:report_top_n],
        "downside_alerts": downside[:report_top_n],
    }
