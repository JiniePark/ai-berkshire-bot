import os
import json
import numpy as np
import pandas as pd

from prob_engine.tracker import is_event_valid_by_cfg

MATRIX_PATH = "data/prob_ledger/probability_matrix.json"
SCHEMA_VERSION = 2


def _smooth_prob(k: int, n: int, p0: float, m: int) -> float:
    return round((k + m * p0) / (n + m), 4) if (n + m) > 0 else round(p0, 4)


def _confidence_label(n: int, cfg: dict) -> str:
    high_n = int(cfg.get("high_confidence_n", 30))
    min_n = int(cfg.get("min_sample_alert", 15))
    if n >= high_n:
        return "높음"
    if n >= min_n:
        return "보통"
    return "표본부족"


def _safe_float(v, ndigits: int = 2):
    if v is None or pd.isna(v):
        return None
    f = float(v)
    if np.isnan(f) or np.isinf(f):
        return None
    return round(f, ndigits)


def _calc_ft_stats(grp: pd.DataFrame, base_ft: dict | None, m: int) -> dict:
    valid = grp[grp["first_touch_20"].isin(["UP", "DOWN", "BOTH_SAME_DAY", "NONE"])]
    n = int(len(valid))
    if n == 0:
        return {"n": 0, "up_pct": None, "down_pct": None, "both_pct": None, "none_pct": None, "raw_up_pct": None, "raw_down_pct": None}

    k_up = int((valid["first_touch_20"] == "UP").sum())
    k_dn = int((valid["first_touch_20"] == "DOWN").sum())
    k_both = int((valid["first_touch_20"] == "BOTH_SAME_DAY").sum())
    k_none = int((valid["first_touch_20"] == "NONE").sum())

    raw_up = round(k_up / n, 4)
    raw_dn = round(k_dn / n, 4)
    raw_both = round(k_both / n, 4)
    raw_none = round(k_none / n, 4)

    if base_ft and base_ft.get("n", 0) > 0 and base_ft.get("up_pct") is not None:
        return {
            "n": n,
            "up_pct": _smooth_prob(k_up, n, base_ft["raw_up_pct"], m),
            "down_pct": _smooth_prob(k_dn, n, base_ft["raw_down_pct"], m),
            "both_pct": _smooth_prob(k_both, n, base_ft["both_pct"], m),
            "none_pct": _smooth_prob(k_none, n, base_ft["none_pct"], m),
            "raw_up_pct": raw_up,
            "raw_down_pct": raw_dn,
        }
    return {
        "n": n,
        "up_pct": raw_up,
        "down_pct": raw_dn,
        "both_pct": raw_both,
        "none_pct": raw_none,
        "raw_up_pct": raw_up,
        "raw_down_pct": raw_dn,
    }


def _calc_end_ret_stats(grp: pd.DataFrame) -> dict:
    s = pd.to_numeric(grp["end_ret_pct"], errors="coerce").dropna()
    n = int(len(s))
    if n == 0:
        return {"n": 0, "mean_pct": None, "median_pct": None, "win_rate_pct": None, "avg_win_pct": None, "avg_loss_pct": None, "realized_rr": None}

    wins = s[s > 0]
    losses = s[s < 0]
    avg_win = float(wins.mean()) if len(wins) > 0 else 0.0
    avg_loss = float(losses.mean()) if len(losses) > 0 else 0.0
    realized_rr = round(avg_win / abs(avg_loss), 2) if avg_loss < 0 else None

    return {
        "n": n,
        "mean_pct": round(float(s.mean()), 2),
        "median_pct": round(float(s.median()), 2),
        "win_rate_pct": round(float((s > 0).mean()) * 100.0, 1),
        "avg_win_pct": round(avg_win, 2) if len(wins) > 0 else None,
        "avg_loss_pct": round(avg_loss, 2) if len(losses) > 0 else None,
        "realized_rr": realized_rr,
    }


def _sample_cases(grp: pd.DataFrame, limit: int = 3) -> list:
    sorted_grp = grp.sort_values(["event_date", "rcept_no"], ascending=False).head(limit)
    out = []
    for _, r in sorted_grp.iterrows():
        out.append({
            "event_date": str(r["event_date"]),
            "stock_code": str(r["stock_code"]).zfill(6),
            "corp_name": str(r["corp_name"]),
            "rcept_no": str(r["rcept_no"]),
            "report_nm": str(r["report_nm"]),
            "mfe_pct": _safe_float(r.get("mfe_pct")),
            "mae_pct": _safe_float(r.get("mae_pct")),
            "end_ret_pct": _safe_float(r.get("end_ret_pct")),
            "first_touch_20": str(r.get("first_touch_20", "")),
        })
    return out


def build_probability_matrix(ledger: pd.DataFrame, cfg: dict) -> dict:
    thresholds = cfg["thresholds_pct"]
    m = int(cfg["bayesian_smoothing_m"])

    meta = {
        "schema_version": SCHEMA_VERSION,
        "raw_total": int(len(ledger)),
        "raw_closed": 0,
        "clean_closed": 0,
        "dropped_correction": 0,
        "dropped_corp_cls": 0,
        "dropped_keyword": 0,
        "dropped_dedup": 0,
        "dropped_invalid_price": 0,
        "ft_covered_closed": 0,
        "closed_samples": 0,
    }
    matrix = {"meta": meta, "by_signal": {}, "by_bucket": {}}

    if ledger.empty:
        return matrix

    raw_closed = ledger[ledger["status"] == "CLOSED"].copy()
    meta["raw_closed"] = int(len(raw_closed))
    if raw_closed.empty:
        return matrix

    # 1) 원장 위생 재검증 (config.json 기준 정정공시·노이즈 키워드 제거)
    keep_idx = []
    for idx, row in raw_closed.iterrows():
        ok, reason = is_event_valid_by_cfg(row, cfg)
        if not ok:
            meta[f"dropped_{reason}"] = meta.get(f"dropped_{reason}", 0) + 1
            continue
        t0_c = row.get("t0_close")
        if pd.isna(t0_c) or float(t0_c) <= 0:
            meta["dropped_invalid_price"] += 1
            continue
        keep_idx.append(idx)

    clean = raw_closed.loc[keep_idx].copy()
    if cfg.get("dedup_same_day_signal", True) and not clean.empty:
        before_d = len(clean)
        clean = clean.sort_values(["event_date", "rcept_no"]).drop_duplicates(
            subset=["event_date", "stock_code", "signal_type"], keep="first"
        )
        meta["dropped_dedup"] = int(before_d - len(clean))

    meta["clean_closed"] = int(len(clean))
    meta["closed_samples"] = int(len(clean))
    meta["ft_covered_closed"] = int(clean["first_touch_20"].isin(["UP", "DOWN", "BOTH_SAME_DAY", "NONE"]).sum())

    if clean.empty:
        return matrix

    # 2) 시그널 유형별 기본 확률(p0)
    for sig, grp in clean.groupby("signal_type"):
        n = int(len(grp))
        entry = {
            "n": n,
            "confidence": _confidence_label(n, cfg),
            "up": {},
            "down": {},
            "first_touch_20": _calc_ft_stats(grp, None, m),
            "end_ret": _calc_end_ret_stats(grp),
            "sample_cases": _sample_cases(grp, 3),
        }
        for th in thresholds:
            entry["up"][f"+{th}%"] = round(float((grp["mfe_pct"] >= th).mean()), 4)
            entry["down"][f"-{th}%"] = round(float((grp["mae_pct"] <= -th).mean()), 4)
        matrix["by_signal"][str(sig)] = entry

    # 3) (시그널 유형 x 시황 국면) 조건 버킷별 베이지안 보정 확률
    for (sig, regime), grp in clean.groupby(["signal_type", "regime"]):
        sig_s, reg_s = str(sig), str(regime)
        n = int(len(grp))
        base = matrix["by_signal"][sig_s]
        key = f"{sig_s}|{reg_s}"
        entry = {
            "n": n,
            "confidence": _confidence_label(n, cfg),
            "up": {},
            "down": {},
            "raw_up": {},
            "raw_down": {},
            "first_touch_20": _calc_ft_stats(grp, base["first_touch_20"], m),
            "end_ret": _calc_end_ret_stats(grp),
            "sample_cases": _sample_cases(grp, 3),
        }
        for th in thresholds:
            k_up = int((grp["mfe_pct"] >= th).sum())
            k_dn = int((grp["mae_pct"] <= -th).sum())
            p0_up = base["up"][f"+{th}%"]
            p0_dn = base["down"][f"-{th}%"]
            entry["up"][f"+{th}%"] = _smooth_prob(k_up, n, p0_up, m)
            entry["down"][f"-{th}%"] = _smooth_prob(k_dn, n, p0_dn, m)
            entry["raw_up"][f"+{th}%"] = round(k_up / n, 4)
            entry["raw_down"][f"-{th}%"] = round(k_dn / n, 4)
        matrix["by_bucket"][key] = entry

    print(
        f"[INFO] 확률 매트릭스 갱신 완료 | 원본CLOSED={meta['raw_closed']} -> 정화CLOSED={meta['clean_closed']} "
        f"(정정제외={meta['dropped_correction']}, 키워드제외={meta['dropped_keyword']}, "
        f"중복제외={meta['dropped_dedup']}, 선도달커버={meta['ft_covered_closed']})",
        flush=True,
    )
    return matrix


def save_matrix(matrix: dict):
    os.makedirs(os.path.dirname(MATRIX_PATH), exist_ok=True)
    with open(MATRIX_PATH, "w", encoding="utf-8") as f:
        json.dump(matrix, f, ensure_ascii=False, indent=2)


def load_matrix() -> dict:
    if os.path.exists(MATRIX_PATH):
        with open(MATRIX_PATH, "r", encoding="utf-8") as f:
            return json.load(f)
    return {"meta": {"schema_version": 0, "closed_samples": 0}, "by_signal": {}, "by_bucket": {}}


def _lookup_bucket(matrix: dict, sig: str, regime: str) -> tuple:
    bucket_key = f"{sig}|{regime}"
    if bucket_key in matrix.get("by_bucket", {}):
        return bucket_key, matrix["by_bucket"][bucket_key]
    if sig in matrix.get("by_signal", {}):
        return f"{sig}|전체평균", matrix["by_signal"][sig]
    return "", None


def select_candidate_rows(ledger: pd.DataFrame, matrix: dict, cfg: dict, end_date: str) -> dict:
    """ACTIVE 원장에서 정화·종목 중복제거·최신 포착 우선으로 1차 후보군을 추립니다."""
    if ledger.empty:
        return {"upside_pool": [], "downside_pool": [], "used_stale_fallback": False, "active_clean_count": 0, "dedup_dropped_count": 0}

    active = ledger[ledger["status"] == "ACTIVE"].copy()
    if active.empty:
        return {"upside_pool": [], "downside_pool": [], "used_stale_fallback": False, "active_clean_count": 0, "dedup_dropped_count": 0}

    keep_idx = []
    for idx, row in active.iterrows():
        ok, _ = is_event_valid_by_cfg(row, cfg)
        if ok:
            keep_idx.append(idx)
    active = active.loc[keep_idx].copy()
    if active.empty:
        return {"upside_pool": [], "downside_pool": [], "used_stale_fallback": False, "active_clean_count": 0, "dedup_dropped_count": 0}

    # 종목별 가장 최신 공시 1건만 유지 (핑거 등 중복 방지)
    before_dedup = len(active)
    active = active.sort_values(["event_date", "rcept_no"], ascending=False).drop_duplicates(subset=["stock_code"], keep="first")
    dedup_dropped = int(before_dedup - len(active))

    rules = cfg["targeting_rules"]
    max_age_days = int(rules.get("max_active_age_days", 20))
    fetch_limit = int(rules.get("financial_fetch_limit", 25))
    max_gain = float(cfg.get("chase_filter_max_daily_gain_pct", 4.0))

    # elapsed_days 기준 신선도 필터 (단, 20거래일 이내 종목이 전무하면 최신순 대체 노출 + 경고)
    fresh = active[active["elapsed_days"] <= max_age_days].copy()
    used_stale_fallback = False
    if fresh.empty:
        fresh = active.copy()
        used_stale_fallback = True

    upside_pool, downside_pool = [], []
    for _, row in fresh.iterrows():
        sig = str(row["signal_type"])
        regime = str(row["regime"])
        bucket_key, probs = _lookup_bucket(matrix, sig, regime)
        if not probs:
            continue

        p_up20 = float(probs["up"].get("+20%", 0.0))
        p_dn20 = float(probs["down"].get("-20%", 0.0))
        base_rr = round(p_up20 / max(p_dn20, 0.05), 2)
        daily_gain = float(row["t0_daily_gain_pct"]) if pd.notna(row["t0_daily_gain_pct"]) else 0.0

        rec = {
            "rcept_no": str(row["rcept_no"]),
            "event_date": str(row["event_date"]),
            "stock_code": str(row["stock_code"]).zfill(6),
            "corp_name": str(row["corp_name"]),
            "signal_type": sig,
            "report_nm": str(row["report_nm"]),
            "regime": regime,
            "bucket_key": bucket_key,
            "window_days": int(row["window_days"]),
            "elapsed_days": int(row["elapsed_days"]),
            "hist_count_1y": int(row["hist_count_1y"]),
            "risk_flag_1y": int(row["risk_flag_1y"]),
            "t0_close": _safe_float(row.get("t0_close")),
            "t0_daily_gain_pct": daily_gain,
            "pre_20d_ret_pct": _safe_float(row.get("pre_20d_ret_pct")),
            "vol_ratio_5d": _safe_float(row.get("vol_ratio_5d")),
            "curr_close": _safe_float(row.get("curr_close")),
            "curr_ret_pct": _safe_float(row.get("curr_ret_pct")),
            "base_rr_prob": base_rr,
            "base_up20": p_up20,
            "base_dn20": p_dn20,
        }

        if sig in ("DILUTION_RISK", "GOVERNANCE_RISK") or p_dn20 >= float(rules["downside_alert_min_p20"]):
            downside_pool.append(rec)
        elif p_up20 >= float(rules["upside_min_p20"]) and base_rr >= float(rules["upside_min_rr_ratio"]) and daily_gain <= max_gain:
            upside_pool.append(rec)

    # 최신 포착일 우선, 동률이면 확률·손익비 우선
    upside_pool.sort(key=lambda x: (x["event_date"], x["base_up20"], x["base_rr_prob"]), reverse=True)
    downside_pool.sort(key=lambda x: (x["event_date"], x["base_dn20"]), reverse=True)

    return {
        "upside_pool": upside_pool[:fetch_limit],
        "downside_pool": downside_pool[:fetch_limit],
        "used_stale_fallback": used_stale_fallback,
        "active_clean_count": int(len(active)),
        "dedup_dropped_count": dedup_dropped,
    }


def _build_adjusted_item(rec: dict, probs: dict, live: dict | None, fin: dict | None, cfg: dict) -> dict:
    w = cfg.get("adjustment_weights", {})
    code = rec["stock_code"]
    rno = rec["rcept_no"]

    # 최신 시세/거래량 덮어쓰기 (있을 경우)
    t0_close = live["t0_close"] if live else rec.get("t0_close")
    curr_close = live["curr_close"] if live else rec.get("curr_close")
    curr_ret_pct = live["curr_ret_pct"] if live else rec.get("curr_ret_pct")
    elapsed_days = live["elapsed_days"] if live else rec.get("elapsed_days", 0)
    daily_gain = live["t0_daily_gain_pct"] if live else rec.get("t0_daily_gain_pct", 0.0)
    pre_20d = live["pre_20d_ret_pct"] if live else rec.get("pre_20d_ret_pct")
    vol_ratio = live["vol_ratio_5d"] if live else rec.get("vol_ratio_5d")

    pre_20d = _safe_float(pre_20d)
    vol_ratio = _safe_float(vol_ratio)
    curr_ret_pct = _safe_float(curr_ret_pct)
    daily_gain = _safe_float(daily_gain) or 0.0

    base_up20 = float(probs["up"].get("+20%", 0.0))
    base_dn20 = float(probs["down"].get("-20%", 0.0))
    delta_up = 0.0
    delta_dn = 0.0
    reasons = []

    # 1) 재무 건전성 근거
    fin_grade = (fin or {}).get("fin_grade", "미확인")
    opm = (fin or {}).get("opm_pct")
    debt_r = (fin or {}).get("debt_ratio_pct")
    op_yoy = (fin or {}).get("op_yoy_pct")
    rev_yoy = (fin or {}).get("rev_yoy_pct")
    op_yoy_lbl = (fin or {}).get("op_yoy_label", "")

    if fin_grade == "우량":
        du, dd = float(w.get("strong_fin_up", 0.05)), float(w.get("strong_fin_dn", -0.03))
        delta_up += du; delta_dn += dd
        reasons.append(f"재무우량(OPM {opm}%·부채 {debt_r}%): 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")
    elif fin_grade == "주의(자본잠식)":
        du, dd = float(w.get("capital_impair_up", -0.12)), float(w.get("capital_impair_dn", 0.12))
        delta_up += du; delta_dn += dd
        reasons.append(f"자본잠식 주의: 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")
    elif fin_grade in ("주의", "주의(금융적자)"):
        du, dd = float(w.get("weak_fin_up", -0.07)), float(w.get("weak_fin_dn", 0.08))
        delta_up += du; delta_dn += dd
        reasons.append(f"재무주의({fin.get('fin_reason','')}): 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")
    else:
        reasons.append(f"재무등급 {fin_grade}: 0%p")

    # 2) 이익 추세(YoY) 근거
    if (op_yoy is not None and op_yoy > 0 and rev_yoy is not None and rev_yoy > 0) or op_yoy_lbl == "흑자전환":
        du = float(w.get("growth_up", 0.03))
        delta_up += du
        reasons.append(f"실적개선(영업이익YoY {op_yoy_lbl or '상승'}): 상승{du*100:+.0f}%p")
    elif (op_yoy is not None and op_yoy <= -20.0) or op_yoy_lbl == "적자전환":
        du, dd = float(w.get("decline_up", -0.03)), float(w.get("decline_dn", 0.03))
        delta_up += du; delta_dn += dd
        reasons.append(f"실적둔화(영업이익YoY {op_yoy_lbl}): 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")

    # 3) 직전 20일 주가 위치(선반영/눌림)
    if pre_20d is not None:
        if pre_20d <= -5.0:
            du = float(w.get("pullback_up", 0.02))
            delta_up += du
            reasons.append(f"직전20일 눌림({pre_20d:+.1f}%): 상승{du*100:+.0f}%p")
        elif pre_20d >= 20.0:
            du, dd = float(w.get("overheat_20d_up", -0.05)), float(w.get("overheat_20d_dn", 0.05))
            delta_up += du; delta_dn += dd
            reasons.append(f"직전20일 급등선반영({pre_20d:+.1f}%): 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")

    # 4) 포착 당일 추격 과열
    max_gain = float(cfg.get("chase_filter_max_daily_gain_pct", 4.0))
    if daily_gain > max_gain:
        du, dd = float(w.get("chase_up", -0.04)), float(w.get("chase_dn", 0.04))
        delta_up += du; delta_dn += dd
        reasons.append(f"당일급등 추격({daily_gain:+.1f}%): 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")

    # 5) 거래량 수급 반응
    if vol_ratio is not None and vol_ratio >= 2.0 and daily_gain >= 0:
        du = float(w.get("vol_surge_up", 0.02))
        delta_up += du
        reasons.append(f"거래량 동반({vol_ratio:.1f}배): 상승{du*100:+.0f}%p")

    # 6) 과거 1년 악재 공시 이력
    if rec.get("risk_flag_1y", 0) == 1:
        du, dd = float(w.get("risk_hist_up", -0.05)), float(w.get("risk_hist_dn", 0.06))
        delta_up += du; delta_dn += dd
        reasons.append(f"과거1년 악재공시 이력: 상승{du*100:+.0f}%p / 하락{dd*100:+.0f}%p")

    pos_cap = float(w.get("max_pos_offset", 0.15))
    neg_cap = float(w.get("max_neg_offset", -0.18))
    raw_du, raw_dd = delta_up, delta_dn
    delta_up = max(neg_cap, min(pos_cap, delta_up))
    delta_dn = max(neg_cap, min(pos_cap, delta_dn))
    if abs(raw_du - delta_up) > 1e-6 or abs(raw_dd - delta_dn) > 1e-6:
        reasons.append(f"보정폭 한도적용({neg_cap*100:.0f}%p~{pos_cap*100:+.0f}%p)")

    adj_up20 = round(max(0.01, min(0.99, base_up20 + delta_up)), 4)
    adj_dn20 = round(max(0.01, min(0.99, base_dn20 + delta_dn)), 4)
    adj_prob_rr = round(adj_up20 / max(adj_dn20, 0.05), 2)

    return {
        "rcept_no": rno,
        "event_date": rec["event_date"],
        "stock_code": code,
        "corp_name": rec["corp_name"],
        "signal_type": rec["signal_type"],
        "report_nm": rec["report_nm"],
        "regime": rec["regime"],
        "bucket_key": rec["bucket_key"],
        "sample_n": int(probs["n"]),
        "confidence": probs.get("confidence", _confidence_label(int(probs["n"]), cfg)),
        "window_days": rec["window_days"],
        "elapsed_days": int(elapsed_days),
        "hist_count_1y": rec["hist_count_1y"],
        "risk_flag_1y": rec["risk_flag_1y"],
        "t0_close": _safe_float(t0_close, 0),
        "curr_close": _safe_float(curr_close, 0),
        "curr_ret_pct": curr_ret_pct,
        "t0_daily_gain_pct": daily_gain,
        "pre_20d_ret_pct": pre_20d,
        "vol_ratio_5d": vol_ratio,
        "base_up_probs": probs["up"],
        "base_down_probs": probs["down"],
        "first_touch_20": probs.get("first_touch_20", {}),
        "end_ret": probs.get("end_ret", {}),
        "sample_cases": probs.get("sample_cases", []),
        "adj_up20": adj_up20,
        "adj_dn20": adj_dn20,
        "delta_up20_pp": round(delta_up * 100.0, 1),
        "delta_dn20_pp": round(delta_dn * 100.0, 1),
        "adj_prob_rr": adj_prob_rr,
        "prob_reasons": reasons,
        "financials": fin or {"fin_grade": "미확인", "basis": "미확인", "fin_reason": "미조회"},
        "links": {
            "naver_main": f"https://finance.naver.com/item/main.naver?code={code}",
            "naver_sise": f"https://finance.naver.com/item/sise.naver?code={code}",
            "naver_frgn": f"https://finance.naver.com/item/frgn.naver?code={code}",
            "dart": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}" if rno else "",
        },
    }


def finalize_targets(pools: dict, matrix: dict, live_map: dict, fin_map: dict, cfg: dict) -> dict:
    max_out = int(cfg.get("targeting_rules", {}).get("max_output_per_side", 20))
    upside, downside = [], []

    for rec in pools.get("upside_pool", []):
        _, probs = _lookup_bucket(matrix, rec["signal_type"], rec["regime"])
        if not probs:
            continue
        live = live_map.get(f"{rec['stock_code']}|{rec['event_date']}")
        fin = fin_map.get(rec["stock_code"])
        upside.append(_build_adjusted_item(rec, probs, live, fin, cfg))

    for rec in pools.get("downside_pool", []):
        _, probs = _lookup_bucket(matrix, rec["signal_type"], rec["regime"])
        if not probs:
            continue
        live = live_map.get(f"{rec['stock_code']}|{rec['event_date']}")
        fin = fin_map.get(rec["stock_code"])
        downside.append(_build_adjusted_item(rec, probs, live, fin, cfg))

    # 상승: 보정 확률 → 최신순 → 신뢰도 우선 / 하락: 보정 하락확률 → 최신순
    upside.sort(key=lambda x: (x["adj_up20"], x["adj_prob_rr"], x["event_date"]), reverse=True)
    downside.sort(key=lambda x: (x["adj_dn20"], x["event_date"]), reverse=True)

    return {
        "upside_targets": upside[:max_out],
        "downside_alerts": downside[:max_out],
        "used_stale_fallback": pools.get("used_stale_fallback", False),
        "active_clean_count": pools.get("active_clean_count", 0),
        "dedup_dropped_count": pools.get("dedup_dropped_count", 0),
    }
