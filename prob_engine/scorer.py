import os
import json
from datetime import datetime, timedelta

import pandas as pd

MATRIX_PATH = "data/prob_ledger/probability_matrix.json"


def _smooth_prob(k: int, n: int, p0: float, m: int) -> float:
    return round((k + m * p0) / (n + m), 4) if (n + m) > 0 else round(p0, 4)


def _calc_rr(p_up20: float, p_dn20: float) -> float:
    return round(p_up20 / max(p_dn20, 0.05), 2)


def build_probability_matrix(ledger: pd.DataFrame, cfg: dict) -> dict:
    thresholds = cfg["thresholds_pct"]
    m = int(cfg["bayesian_smoothing_m"])
    closed = ledger[ledger["status"] == "CLOSED"].copy() if not ledger.empty else pd.DataFrame()

    matrix = {"meta": {"closed_samples": int(len(closed))}, "by_signal": {}, "by_bucket": {}}
    if closed.empty:
        return matrix

    for sig, grp in closed.groupby("signal_type"):
        n = len(grp)
        up = {f"+{th}%": round(float((grp["mfe_pct"] >= th).mean()), 4) for th in thresholds}
        dn = {f"-{th}%": round(float((grp["mae_pct"] <= -th).mean()), 4) for th in thresholds}
        matrix["by_signal"][sig] = {
            "n": int(n),
            "avg_mfe": round(float(grp["mfe_pct"].mean()), 2),
            "avg_mae": round(float(grp["mae_pct"].mean()), 2),
            "rr_ratio": _calc_rr(up.get("+20%", 0.0), dn.get("-20%", 0.0)),
            "up": up,
            "down": dn,
        }

    for (sig, regime), grp in closed.groupby(["signal_type", "regime"]):
        n = len(grp)
        base = matrix["by_signal"][sig]
        up, dn = {}, {}
        for th in thresholds:
            k_up = int((grp["mfe_pct"] >= th).sum())
            k_dn = int((grp["mae_pct"] <= -th).sum())
            up[f"+{th}%"] = _smooth_prob(k_up, n, base["up"][f"+{th}%"], m)
            dn[f"-{th}%"] = _smooth_prob(k_dn, n, base["down"][f"-{th}%"], m)
        matrix["by_bucket"][f"{sig}|{regime}"] = {
            "n": int(n),
            "rr_ratio": _calc_rr(up.get("+20%", 0.0), dn.get("-20%", 0.0)),
            "up": up,
            "down": dn,
        }

    return matrix


def save_matrix(matrix: dict):
    os.makedirs(os.path.dirname(MATRIX_PATH), exist_ok=True)
    with open(MATRIX_PATH, "w", encoding="utf-8") as f:
        json.dump(matrix, f, ensure_ascii=False, indent=2)


def load_matrix() -> dict:
    if os.path.exists(MATRIX_PATH):
        with open(MATRIX_PATH, "r", encoding="utf-8") as f:
            return json.load(f)
    return {"meta": {"closed_samples": 0}, "by_signal": {}, "by_bucket": {}}


def _dedup_by_stock_latest(items: list) -> list:
    best = {}
    for x in items:
        code = x["stock_code"]
        if code not in best or x["event_date"] > best[code]["event_date"]:
            best[code] = x
    return list(best.values())


def score_active_targets(ledger: pd.DataFrame, matrix: dict, cfg: dict, as_of_date: str) -> dict:
    max_age = int(cfg.get("max_signal_age_days", 14))
    top_n = int(cfg.get("report_top_n", 20))
    cutoff = (datetime.strptime(as_of_date, "%Y-%m-%d") - timedelta(days=max_age)).strftime("%Y-%m-%d")

    if ledger.empty:
        return {"cutoff_date": cutoff, "upside_targets": [], "downside_alerts": []}

    active = ledger[
        (ledger["status"] == "ACTIVE") & (ledger["event_date"].astype(str) >= cutoff)
    ].copy()
    if active.empty:
        return {"cutoff_date": cutoff, "upside_targets": [], "downside_alerts": []}

    rules = cfg["targeting_rules"]
    max_gain = float(cfg["chase_filter_max_daily_gain_pct"])
    min_n = int(cfg.get("min_sample_alert", 15))
    risk_sigs = set(cfg.get("risk_signals", ["GOVERNANCE_RISK", "DILUTION_RISK"]))

    recent_risk_codes = set(
        active.loc[active["signal_type"].isin(risk_sigs), "stock_code"].astype(str).str.zfill(6)
    )

    upside, downside = [], []
    for _, row in active.iterrows():
        sig = str(row["signal_type"])
        regime = str(row["regime"])
        code = str(row["stock_code"]).zfill(6)
        is_risk = sig in risk_sigs

        probs = (
            matrix.get("by_bucket", {}).get(f"{sig}|{regime}")
            or matrix.get("by_signal", {}).get(sig)
        )
        if not probs:
            if not is_risk:
                continue
            probs = {"n": 0, "up": {}, "down": {}}

        p_up20 = float(probs["up"].get("+20%", 0.0))
        p_dn20 = float(probs["down"].get("-20%", 0.0))
        rr = _calc_rr(p_up20, p_dn20)
        sample_n = int(probs.get("n", 0))
        has_price = pd.notna(row["t0_close"]) and pd.notna(row["t0_daily_gain_pct"])

        item = {
            "event_date": str(row["event_date"]),
            "stock_code": code,
            "corp_name": str(row["corp_name"]),
            "signal_type": sig,
            "regime": regime,
            "sample_n": sample_n,
            "reliable": sample_n >= min_n,
            "is_risk_event": is_risk,
            "reason": "악재공시" if is_risk else "하락확률경고",
            "t0_daily_gain_pct": round(float(row["t0_daily_gain_pct"]), 2) if has_price else None,
            "cur_ret_pct": round(float(row["cur_ret_pct"]), 2) if pd.notna(row["cur_ret_pct"]) else None,
            "p_up20": p_up20,
            "p_dn20": p_dn20,
            "rr_ratio": rr,
            "up_probs": probs["up"],
            "down_probs": probs["down"],
        }

        if is_risk or (sample_n > 0 and p_dn20 >= float(rules["downside_alert_min_p20"])):
            downside.append(item)
        elif (
            code not in recent_risk_codes
            and has_price
            and sample_n > 0
            and p_up20 >= float(rules["upside_min_p20"])
            and rr >= float(rules["upside_min_rr_ratio"])
            and float(row["t0_daily_gain_pct"]) <= max_gain
        ):
            upside.append(item)

    upside = _dedup_by_stock_latest(upside)
    downside = _dedup_by_stock_latest(downside)

    upside.sort(key=lambda x: (x["reliable"], x["p_up20"], x["rr_ratio"], x["event_date"]), reverse=True)
    downside.sort(key=lambda x: (x["is_risk_event"], x["event_date"], x["p_dn20"]), reverse=True)
    return {
        "cutoff_date": cutoff,
        "upside_targets": upside[:top_n],
        "downside_alerts": downside[:top_n],
    }
