import os
import json
import pandas as pd

MATRIX_PATH = "data/prob_ledger/probability_matrix.json"


def _smooth_prob(k: int, n: int, p0: float, m: int) -> float:
    return round((k + m * p0) / (n + m), 4) if (n + m) > 0 else round(p0, 4)


def build_probability_matrix(ledger: pd.DataFrame, cfg: dict) -> dict:
    thresholds = cfg["thresholds_pct"]
    m = cfg["bayesian_smoothing_m"]
    closed = ledger[ledger["status"] == "CLOSED"].copy() if not ledger.empty else pd.DataFrame()

    matrix = {"meta": {"closed_samples": int(len(closed))}, "by_signal": {}, "by_bucket": {}}
    if closed.empty:
        return matrix

    # 1) 시그널 유형별 기본 확률(p0) 계산
    for sig, grp in closed.groupby("signal_type"):
        n = len(grp)
        entry = {"n": int(n), "up": {}, "down": {}}
        for th in thresholds:
            entry["up"][f"+{th}%"] = round(float((grp["mfe_pct"] >= th).mean()), 4)
            entry["down"][f"-{th}%"] = round(float((grp["mae_pct"] <= -th).mean()), 4)
        matrix["by_signal"][sig] = entry

    # 2) (시그널 유형 x 시황 국면) 조건 버킷별 베이지안 보정 확률 계산
    for (sig, regime), grp in closed.groupby(["signal_type", "regime"]):
        n = len(grp)
        base = matrix["by_signal"][sig]
        key = f"{sig}|{regime}"
        entry = {"n": int(n), "up": {}, "down": {}}
        for th in thresholds:
            k_up = int((grp["mfe_pct"] >= th).sum())
            k_dn = int((grp["mae_pct"] <= -th).sum())
            p0_up = base["up"][f"+{th}%"]
            p0_dn = base["down"][f"-{th}%"]
            entry["up"][f"+{th}%"] = _smooth_prob(k_up, n, p0_up, m)
            entry["down"][f"-{th}%"] = _smooth_prob(k_dn, n, p0_dn, m)
        matrix["by_bucket"][key] = entry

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


def score_active_targets(ledger: pd.DataFrame, matrix: dict, cfg: dict) -> dict:
    """ACTIVE 상태 종목에 확률표를 매핑해 상승 타겟 / 하락 경보를 분리 출력합니다."""
    if ledger.empty:
        return {"upside_targets": [], "downside_alerts": []}

    active = ledger[ledger["status"] == "ACTIVE"].copy()
    if active.empty:
        return {"upside_targets": [], "downside_alerts": []}

    rules = cfg["targeting_rules"]
    max_gain = cfg["chase_filter_max_daily_gain_pct"]
    upside, downside = [], []

    for _, row in active.iterrows():
        sig = str(row["signal_type"])
        regime = str(row["regime"])
        bucket_key = f"{sig}|{regime}"
        probs = matrix.get("by_bucket", {}).get(bucket_key) or matrix.get("by_signal", {}).get(sig)
        if not probs:
            continue

        p_up20 = probs["up"].get("+20%", 0.0)
        p_dn20 = probs["down"].get("-20%", 0.0)
        rr = round(p_up20 / max(p_dn20, 0.05), 2)
        daily_gain = float(row["t0_daily_gain_pct"]) if pd.notna(row["t0_daily_gain_pct"]) else 0.0

        item = {
            "event_date": row["event_date"],
            "stock_code": str(row["stock_code"]).zfill(6),
            "corp_name": row["corp_name"],
            "signal_type": sig,
            "regime": regime,
            "sample_n": probs["n"],
            "t0_daily_gain_pct": daily_gain,
            "rr_ratio": rr,
            "up_probs": probs["up"],
            "down_probs": probs["down"],
        }

        if sig in ("DILUTION_RISK", "GOVERNANCE_RISK") or p_dn20 >= rules["downside_alert_min_p20"]:
            downside.append(item)
        elif (
            p_up20 >= rules["upside_min_p20"]
            and rr >= rules["upside_min_rr_ratio"]
            and daily_gain <= max_gain
        ):
            upside.append(item)

    upside.sort(key=lambda x: (x["up_probs"].get("+20%", 0), x["rr_ratio"]), reverse=True)
    downside.sort(key=lambda x: x["down_probs"].get("-20%", 0), reverse=True)
    return {"upside_targets": upside[:30], "downside_alerts": downside[:30]}
