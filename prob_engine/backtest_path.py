import html
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo

import numpy as np
import pandas as pd

from prob_engine.collector import fetch_ohlcv, load_config
from prob_engine.dart_detail import load_details
from prob_engine.tracker import load_ledger

KST = ZoneInfo("Asia/Seoul")
OUT_DIR = "reports/prob"
TRADES_CSV = f"{OUT_DIR}/backtest_trades.csv"
GRID_CSV = f"{OUT_DIR}/backtest_grid.csv"
SUMMARY_JSON = f"{OUT_DIR}/backtest_summary.json"
SUMMARY_HTML = f"{OUT_DIR}/backtest_summary.html"


def wilson_ci(wins: int, n: int, z: float = 1.96) -> tuple[float, float]:
    if n <= 0:
        return 0.0, 0.0
    p = wins / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2 * n)) / denom
    half = z * math.sqrt((p * (1 - p) + (z * z) / (4 * n)) / n) / denom
    return round(max(0.0, center - half) * 100.0, 1), round(min(1.0, center + half) * 100.0, 1)


def _fetch_ohlcv_bulk(
    events: pd.DataFrame,
    end_date: str,
    max_workers: int = 5,
    fetch_fn=fetch_ohlcv,
) -> dict[str, pd.DataFrame]:
    if events.empty:
        return {}
    by_code = events.groupby("stock_code")["event_date"].min().to_dict()
    total = len(by_code)
    print(f"[BT] 일봉 수집 시작: {total}개 종목 ({len(events)}건 이벤트)", flush=True)

    def _job(item):
        code, min_dt = item
        s_dt = (datetime.strptime(str(min_dt), "%Y-%m-%d") - timedelta(days=10)).strftime("%Y-%m-%d")
        try:
            df = fetch_fn(str(code).zfill(6), s_dt, end_date)
        except Exception:
            df = pd.DataFrame()
        return str(code).zfill(6), df

    ohlcv_map: dict[str, pd.DataFrame] = {}
    ok = 0
    done = 0
    with ThreadPoolExecutor(max_workers=max_workers) as ex:
        futs = [ex.submit(_job, it) for it in by_code.items()]
        for fut in as_completed(futs):
            code, df = fut.result()
            done += 1
            if df is not None and not df.empty:
                df = df.copy()
                for c in ("Open", "High", "Low", "Close", "Volume"):
                    df[c] = pd.to_numeric(df[c], errors="coerce")
                df = df.dropna(subset=["Close"]).sort_values("date").drop_duplicates("date").reset_index(drop=True)
                ohlcv_map[code] = df
                ok += 1
            if done % 50 == 0 or done == total:
                print(f"[BT] 일봉 {done}/{total} 완료 (성공 {ok})", flush=True)
    return ohlcv_map


def _is_tradable(row) -> bool:
    o, h, l, c, v = row["Open"], row["High"], row["Low"], row["Close"], row["Volume"]
    if any(pd.isna(x) for x in (o, h, l, c)):
        return False
    if o <= 0 or h <= 0 or l <= 0 or c <= 0:
        return False
    if pd.notna(v) and v <= 0:
        return False
    return True


def _apply_costs(raw_ratio: float, bt_cfg: dict) -> float:
    fee_buy = (float(bt_cfg.get("commission_bps_per_side", 1.5)) + float(bt_cfg.get("slippage_bps_per_side", 10.0))) / 10000.0
    fee_sell = (
        float(bt_cfg.get("commission_bps_per_side", 1.5))
        + float(bt_cfg.get("slippage_bps_per_side", 10.0))
        + float(bt_cfg.get("sell_tax_bps", 15.0))
    ) / 10000.0
    net_ratio = raw_ratio * (1.0 - fee_sell) / (1.0 + fee_buy)
    return (net_ratio - 1.0) * 100.0


def _simulate_single(
    ev: dict,
    ohlcv: pd.DataFrame,
    entry_mode: str,
    tp_pct: float,
    sl_pct: float,
    tie_mode: str,
    bt_cfg: dict,
) -> dict | None:
    ev_dt = str(ev["event_date"])
    win = int(ev.get("window_days", 60))
    gap_max = float(bt_cfg.get("gap_filter_max_pct", 4.0))
    max_wait = int(bt_cfg.get("max_entry_wait_bars", 3))

    sub = ohlcv[ohlcv["date"] >= ev_dt].reset_index(drop=True)
    if len(sub) < 2:
        return None

    t0_bar = sub.iloc[0]
    t0_close = float(t0_bar["Close"])
    if t0_close <= 0:
        return None

    # 진입가·시작 인덱스 결정
    if entry_mode == "T0_CLOSE":
        if not _is_tradable(t0_bar):
            return None
        entry_idx = 0
        entry_px = t0_close
        entry_date = str(t0_bar["date"])
        gap_pct = 0.0
        check_start = 1
    else:
        entry_idx = -1
        for k in range(1, min(len(sub), 1 + max_wait)):
            if _is_tradable(sub.iloc[k]):
                entry_idx = k
                break
        if entry_idx == -1:
            return None
        entry_bar = sub.iloc[entry_idx]
        entry_px = float(entry_bar["Open"])
        entry_date = str(entry_bar["date"])
        gap_pct = (entry_px / t0_close - 1.0) * 100.0
        if entry_mode == "T1_OPEN_GAP_FILTER" and gap_pct > gap_max:
            return None
        # T1 시가 진입이므로 당일(entry_idx) 장중 고가/저가도 추적 대상에 포함
        check_start = entry_idx

    tp_px = entry_px * (1.0 + tp_pct / 100.0)
    sl_px = entry_px * (1.0 + sl_pct / 100.0)
    end_idx = min(len(sub) - 1, entry_idx + win)
    if end_idx < check_start:
        return None

    exit_px = None
    exit_date = ""
    exit_reason = ""
    hold_days = 0
    last_valid_close = entry_px
    last_valid_date = entry_date

    for k in range(check_start, end_idx + 1):
        bar = sub.iloc[k]
        if not _is_tradable(bar):
            continue
        b_open = float(bar["Open"])
        b_high = float(bar["High"])
        b_low = float(bar["Low"])
        b_close = float(bar["Close"])
        b_dt = str(bar["date"])
        last_valid_close = b_close
        last_valid_date = b_dt

        # 진입 당일 이후(k > entry_idx)는 시가 갭 돌파 체결을 우선 반영
        if k > entry_idx:
            if b_open <= sl_px:
                exit_px, exit_date, exit_reason, hold_days = b_open, b_dt, "SL_GAP", k - entry_idx
                break
            if b_open >= tp_px:
                exit_px, exit_date, exit_reason, hold_days = b_open, b_dt, "TP_GAP", k - entry_idx
                break

        hit_sl = b_low <= sl_px
        hit_tp = b_high >= tp_px
        if hit_sl and hit_tp:
            if tie_mode == "optimistic":
                exit_px, exit_date, exit_reason = tp_px, b_dt, "TP_BOTH"
            else:
                exit_px, exit_date, exit_reason = sl_px, b_dt, "SL_BOTH"
            hold_days = max(1, k - entry_idx) if entry_mode != "T0_CLOSE" else (k - entry_idx)
            break
        if hit_sl:
            exit_px, exit_date, exit_reason = sl_px, b_dt, "SL"
            hold_days = max(1, k - entry_idx) if entry_mode != "T0_CLOSE" else (k - entry_idx)
            break
        if hit_tp:
            exit_px, exit_date, exit_reason = tp_px, b_dt, "TP"
            hold_days = max(1, k - entry_idx) if entry_mode != "T0_CLOSE" else (k - entry_idx)
            break

    if exit_px is None:
        end_bar = sub.iloc[end_idx]
        if _is_tradable(end_bar):
            exit_px = float(end_bar["Close"])
            exit_date = str(end_bar["date"])
            exit_reason = "TIME"
        else:
            exit_px = last_valid_close
            exit_date = last_valid_date
            exit_reason = "HALTED_END"
        hold_days = end_idx - entry_idx

    raw_ret = (exit_px / entry_px - 1.0) * 100.0
    net_ret = _apply_costs(exit_px / entry_px, bt_cfg)

    return {
        "rcept_no": str(ev["rcept_no"]),
        "event_date": ev_dt,
        "entry_date": entry_date,
        "exit_date": exit_date,
        "stock_code": str(ev["stock_code"]).zfill(6),
        "corp_name": str(ev.get("corp_name", "")),
        "signal_type": str(ev["signal_type"]),
        "regime": str(ev.get("regime", "NEUTRAL")),
        "detail_grade": str(ev.get("detail_grade", "PENDING")),
        "entry_mode": entry_mode,
        "tie_mode": tie_mode,
        "tp_pct": tp_pct,
        "sl_pct": sl_pct,
        "gap_pct": round(gap_pct, 2),
        "entry_px": round(entry_px, 2),
        "exit_px": round(exit_px, 2),
        "exit_reason": exit_reason,
        "hold_days": int(hold_days),
        "raw_ret_pct": round(raw_ret, 2),
        "net_ret_pct": round(net_ret, 2),
    }


def _apply_cooldown(events: pd.DataFrame, cooldown_days: int) -> pd.DataFrame:
    if cooldown_days <= 0 or events.empty:
        return events
    ev = events.sort_values(["event_date", "rcept_no"]).copy()
    last_dt: dict[str, datetime] = {}
    keep = []
    for _, row in ev.iterrows():
        code = str(row["stock_code"]).zfill(6)
        dt = datetime.strptime(str(row["event_date"]), "%Y-%m-%d")
        prev = last_dt.get(code)
        if prev is not None and (dt - prev).days < cooldown_days:
            keep.append(False)
        else:
            keep.append(True)
            last_dt[code] = dt
    return ev.loc[keep].reset_index(drop=True)


def summarize_trades(df: pd.DataFrame) -> dict:
    n = int(len(df))
    if n == 0:
        return {
            "n": 0, "tp_rate": 0.0, "sl_rate": 0.0, "win_rate": 0.0,
            "ci_lo": 0.0, "ci_hi": 0.0, "avg_ret": 0.0, "median_ret": 0.0,
            "avg_win": 0.0, "avg_loss": 0.0, "profit_factor": 0.0,
            "expectancy": 0.0, "avg_hold": 0.0, "halted_end": 0,
        }
    rets = df["net_ret_pct"].astype(float)
    wins = rets[rets > 0]
    losses = rets[rets <= 0]
    win_cnt = int(len(wins))
    tp_cnt = int(df["exit_reason"].str.startswith("TP").sum())
    sl_cnt = int(df["exit_reason"].str.startswith("SL").sum())
    halt_cnt = int((df["exit_reason"] == "HALTED_END").sum())
    ci_lo, ci_hi = wilson_ci(win_cnt, n)
    sum_win = float(wins.sum()) if win_cnt > 0 else 0.0
    sum_loss = abs(float(losses.sum())) if len(losses) > 0 else 0.0
    pf = round(sum_win / sum_loss, 2) if sum_loss > 0 else (99.9 if sum_win > 0 else 0.0)
    return {
        "n": n,
        "tp_rate": round(tp_cnt / n * 100.0, 1),
        "sl_rate": round(sl_cnt / n * 100.0, 1),
        "win_rate": round(win_cnt / n * 100.0, 1),
        "ci_lo": ci_lo,
        "ci_hi": ci_hi,
        "avg_ret": round(float(rets.mean()), 2),
        "median_ret": round(float(rets.median()), 2),
        "avg_win": round(float(wins.mean()), 2) if win_cnt > 0 else 0.0,
        "avg_loss": round(float(losses.mean()), 2) if len(losses) > 0 else 0.0,
        "profit_factor": pf,
        "expectancy": round(float(rets.mean()), 2),
        "avg_hold": round(float(df["hold_days"].mean()), 1),
        "halted_end": halt_cnt,
    }


def _heat_color(val: float) -> str:
    if val >= 4.0:
        return "#b7e1cd"
    if val >= 1.5:
        return "#e6f4ea"
    if val >= 0.0:
        return "#f8f9fa"
    if val >= -2.5:
        return "#fce8e6"
    return "#f4c7c3"


def render_backtest_html(summary: dict, grid_df: pd.DataFrame) -> str:
    td = "style='border:1px solid #ddd;padding:6px;white-space:nowrap;text-align:right;'"
    td_l = "style='border:1px solid #ddd;padding:6px;white-space:nowrap;text-align:left;'"
    th = "style='border:1px solid #ddd;padding:6px;background:#f4f6f8;text-align:center;white-space:nowrap;'"

    def _stats_rows(mapping: dict, key_label: str) -> str:
        rows = []
        for k, st in mapping.items():
            rows.append(
                f"<tr><td {td_l}><b>{html.escape(str(k))}</b></td>"
                f"<td {td}>{st['n']:,}</td>"
                f"<td {td}>{st['win_rate']:.1f}% ({st['ci_lo']:.0f}~{st['ci_hi']:.0f}%)</td>"
                f"<td {td}>{st['tp_rate']:.1f}% / {st['sl_rate']:.1f}%</td>"
                f"<td {td} style='background:{_heat_color(st['expectancy'])};'><b>{st['expectancy']:+.2f}%</b></td>"
                f"<td {td}>{st['median_ret']:+.2f}%</td>"
                f"<td {td}>{st['profit_factor']:.2f}</td>"
                f"<td {td}>{st['avg_hold']:.1f}일</td>"
                f"<td {td}>{st['halted_end']}</td></tr>"
            )
        return "\n".join(rows) if rows else f"<tr><td colspan='9' {td_l}>표본 없음</td></tr>"

    # TP x SL 히트맵 (T1_OPEN_GAP_FILTER 기준)
    hm_sub = grid_df[grid_df["entry_mode"] == "T1_OPEN_GAP_FILTER"]
    if hm_sub.empty:
        hm_html = "<p>히트맵 표본 없음</p>"
    else:
        tps = sorted(hm_sub["tp_pct"].unique())
        sls = sorted(hm_sub["sl_pct"].unique(), reverse=True)
        head = "<tr>" + f"<th {th}>TP \\ SL</th>" + "".join(f"<th {th}>{int(s)}%</th>" for s in sls) + "</tr>"
        body_rows = []
        for tp in tps:
            cells = [f"<th {th}>+{int(tp)}%</th>"]
            for sl in sls:
                m = hm_sub[(hm_sub["tp_pct"] == tp) & (hm_sub["sl_pct"] == sl)]
                if m.empty:
                    cells.append(f"<td {td}>-</td>")
                else:
                    r = m.iloc[0]
                    bg = _heat_color(float(r["expectancy"]))
                    cells.append(
                        f"<td style='border:1px solid #ddd;padding:6px;text-align:center;background:{bg};'>"
                        f"<b>{float(r['expectancy']):+.2f}%</b><br>"
                        f"<span style='font-size:10px;color:#555;'>W{float(r['win_rate']):.0f}% / n={int(r['n'])}</span></td>"
                    )
            body_rows.append("<tr>" + "".join(cells) + "</tr>")
        hm_html = f"<table style='border-collapse:collapse;width:100%;font-size:12px;'>{head}{''.join(body_rows)}</table>"

    m = summary["meta"]
    hdr = (
        f"<tr><th {th}>구분</th><th {th}>n</th><th {th}>승률(95%CI)</th>"
        f"<th {th}>TP / SL%</th><th {th}>기대값(세후)</th><th {th}>중앙값</th>"
        f"<th {th}>PF</th><th {th}>평균보유</th><th {th}>정지만기</th></tr>"
    )
    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Path Backtest</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:1100px;margin:0 auto;padding:16px;color:#222;">
  <h2 style="color:#0f2747;border-bottom:2px solid #0f2747;padding-bottom:6px;">
    TP/SL 선후관계 백테스트 리포트 ({m['generated_at']})
  </h2>
  <p style="font-size:12px;color:#444;">
    분석 CLOSED 표본: <b>{m['closed_events']:,}건</b> | 쿨다운: <b>{m['cooldown_days']}일</b> |
    기준 TP/SL: <b>+{m['default_tp_pct']}% / {m['default_sl_pct']}%</b> |
    동시터치: <b>{m['tie_mode']}</b> | 갭필터: <b>≤{m['gap_filter_max_pct']}%</b> |
    왕복비용 가정: 수수료 {m['commission_bps_per_side']}bps×2 + 슬리피지 {m['slippage_bps_per_side']}bps×2 + 매도세 {m['sell_tax_bps']}bps |
    WF 분할일: <b>{m['split_date']}</b>
  </p>

  <h3>1. 진입 시점 비교 (비용 차감 후, 기준 TP/SL)</h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:16px;">{hdr}{_stats_rows(summary['by_entry_mode'], '진입')}</table>

  <h3>2. TP × SL 기대값 히트맵 (T1_OPEN_GAP_FILTER | {m['tie_mode']})</h3>
  {hm_html}

  <h3>3. 시그널 유형별 성과 (T1_OPEN_GAP_FILTER)</h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:16px;">{hdr}{_stats_rows(summary['by_signal'], '시그널')}</table>

  <h3>4. 원문 등급(detail_grade) 필터 전후 비교 (T1_OPEN_GAP_FILTER)</h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:16px;">{hdr}{_stats_rows(summary['by_grade'], '등급')}</table>

  <h3>5. Walk-Forward (IS vs OOS, {m['split_date']} 기준, T1_OPEN_GAP_FILTER)</h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:16px;">{hdr}{_stats_rows(summary['walk_forward'], '구간')}</table>

  <p style="font-size:11px;color:#666;">
    주의: T0_CLOSE는 장마감 후 공시의 Lookahead Bias가 포함된 이론 참고치입니다. 실전 판단은 T1_OPEN_GAP_FILTER 및 OOS 표본(n, 95% CI)을 기준으로 검증하세요.
    상장폐지로 차트가 소멸된 종목은 집계에서 누락될 수 있습니다.
  </p>
</body></html>"""


def run_backtest(
    ledger: pd.DataFrame | None = None,
    details: pd.DataFrame | None = None,
    cfg: dict | None = None,
    entry_modes: list[str] | None = None,
    tie_mode: str = "conservative",
    signal_filter: list[str] | None = None,
    min_date: str = "",
    split_date: str = "",
    cooldown_days: int | None = None,
    save_outputs: bool = True,
    fetch_fn=fetch_ohlcv,
) -> tuple[dict, pd.DataFrame, pd.DataFrame]:
    t0 = time.time()
    cfg = cfg or load_config()
    bt_cfg = dict(cfg.get("backtest", {}))
    ledger = ledger if ledger is not None else load_ledger()
    details = details if details is not None else load_details()

    closed = ledger[ledger["status"] == "CLOSED"].copy() if not ledger.empty else pd.DataFrame()
    if min_date:
        closed = closed[closed["event_date"] >= min_date]
    if signal_filter:
        allow = {s.strip().upper() for s in signal_filter if s.strip()}
        closed = closed[closed["signal_type"].isin(allow)]

    cd = int(cooldown_days if cooldown_days is not None else bt_cfg.get("cooldown_days", 0))
    closed = _apply_cooldown(closed, cd)

    if not details.empty and not closed.empty:
        d_sub = details[["rcept_no", "detail_grade", "amount_krw", "ratio_pct", "purpose"]].copy()
        d_sub["rcept_no"] = d_sub["rcept_no"].astype(str)
        closed["rcept_no"] = closed["rcept_no"].astype(str)
        closed = closed.merge(d_sub, on="rcept_no", how="left")
        closed["detail_grade"] = closed["detail_grade"].fillna("PENDING")
    else:
        closed["detail_grade"] = "PENDING"

    if closed.empty:
        print("[BT] CLOSED 표본이 없어 백테스트를 종료합니다.", flush=True)
        empty_sum = {
            "meta": {"generated_at": datetime.now(KST).strftime("%Y-%m-%d"), "closed_events": 0},
            "by_entry_mode": {}, "by_signal": {}, "by_grade": {}, "walk_forward": {},
        }
        return empty_sum, pd.DataFrame(), pd.DataFrame()

    end_dt = datetime.now(KST).strftime("%Y-%m-%d")
    ohlcv_map = _fetch_ohlcv_bulk(
        closed, end_date=end_dt, max_workers=int(bt_cfg.get("ohlcv_max_workers", 5)), fetch_fn=fetch_fn
    )

    modes = entry_modes or ["T0_CLOSE", "T1_OPEN", "T1_OPEN_GAP_FILTER"]
    tp_grid = [float(x) for x in bt_cfg.get("tp_grid_pct", [10, 15, 20, 25, 30])]
    sl_grid = [float(x) for x in bt_cfg.get("sl_grid_pct", [-5, -7, -10, -15, -20])]
    def_tp = float(bt_cfg.get("default_tp_pct", 20))
    def_sl = float(bt_cfg.get("default_sl_pct", -10))
    wf_split = split_date or str(bt_cfg.get("split_date", "2026-07-01"))

    records = closed.to_dict("records")
    default_trades = []
    grid_rows = []

    for mode in modes:
        mode_def = []
        for ev in records:
            df_px = ohlcv_map.get(str(ev["stock_code"]).zfill(6))
            if df_px is None or df_px.empty:
                continue
            tr = _simulate_single(ev, df_px, mode, def_tp, def_sl, tie_mode, bt_cfg)
            if tr is not None:
                mode_def.append(tr)
        default_trades.extend(mode_def)

        # TP x SL 그리드 (T1_OPEN_GAP_FILTER 중심 계산; 요청 모드가 단일이면 해당 모드로 계산)
        if mode == "T1_OPEN_GAP_FILTER" or len(modes) == 1:
            for tp in tp_grid:
                for sl in sl_grid:
                    g_trades = []
                    for ev in records:
                        df_px = ohlcv_map.get(str(ev["stock_code"]).zfill(6))
                        if df_px is None or df_px.empty:
                            continue
                        tr = _simulate_single(ev, df_px, mode, tp, sl, tie_mode, bt_cfg)
                        if tr is not None:
                            g_trades.append(tr)
                    st = summarize_trades(pd.DataFrame(g_trades))
                    st.update({"entry_mode": mode, "tie_mode": tie_mode, "tp_pct": tp, "sl_pct": sl})
                    grid_rows.append(st)

    trades_df = pd.DataFrame(default_trades)
    grid_df = pd.DataFrame(grid_rows)

    by_entry = {}
    if not trades_df.empty:
        for mode in modes:
            by_entry[mode] = summarize_trades(trades_df[trades_df["entry_mode"] == mode])

    focus_mode = "T1_OPEN_GAP_FILTER" if "T1_OPEN_GAP_FILTER" in modes else modes[0]
    focus = trades_df[trades_df["entry_mode"] == focus_mode] if not trades_df.empty else pd.DataFrame()

    by_sig = {}
    by_grade = {}
    wf = {}
    if not focus.empty:
        for sig, grp in focus.groupby("signal_type"):
            by_sig[sig] = summarize_trades(grp)
        by_grade["ALL"] = summarize_trades(focus)
        for grd, grp in focus.groupby("detail_grade"):
            by_grade[grd] = summarize_trades(grp)
        wf[f"IS (< {wf_split})"] = summarize_trades(focus[focus["event_date"] < wf_split])
        wf[f"OOS (>= {wf_split})"] = summarize_trades(focus[focus["event_date"] >= wf_split])

    summary = {
        "meta": {
            "generated_at": datetime.now(KST).strftime("%Y-%m-%d %H:%M KST"),
            "closed_events": int(len(closed)),
            "cooldown_days": cd,
            "default_tp_pct": def_tp,
            "default_sl_pct": def_sl,
            "tie_mode": tie_mode,
            "gap_filter_max_pct": float(bt_cfg.get("gap_filter_max_pct", 4.0)),
            "commission_bps_per_side": float(bt_cfg.get("commission_bps_per_side", 1.5)),
            "slippage_bps_per_side": float(bt_cfg.get("slippage_bps_per_side", 10.0)),
            "sell_tax_bps": float(bt_cfg.get("sell_tax_bps", 15.0)),
            "split_date": wf_split,
            "elapsed_sec": round(time.time() - t0, 1),
        },
        "by_entry_mode": by_entry,
        "by_signal": by_sig,
        "by_grade": by_grade,
        "walk_forward": wf,
    }

    if save_outputs:
        os.makedirs(OUT_DIR, exist_ok=True)
        trades_df.to_csv(TRADES_CSV, index=False, encoding="utf-8-sig")
        grid_df.to_csv(GRID_CSV, index=False, encoding="utf-8-sig")
        with open(SUMMARY_JSON, "w", encoding="utf-8") as f:
            json.dump(summary, f, ensure_ascii=False, indent=2)
        with open(SUMMARY_HTML, "w", encoding="utf-8") as f:
            f.write(render_backtest_html(summary, grid_df))
        print(f"[BT] 완료 | 거래={len(trades_df)} | 소요={summary['meta']['elapsed_sec']}초", flush=True)

    return summary, trades_df, grid_df


def main():
    entry_env = os.environ.get("ENTRY_MODE", "all").strip()
    entry_modes = None if entry_env.lower() == "all" else [entry_env]
    tie_mode = os.environ.get("TIE_MODE", "conservative").strip().lower()
    if tie_mode not in ("conservative", "optimistic"):
        tie_mode = "conservative"
    sig_env = os.environ.get("SIGNAL_FILTER", "").strip()
    sig_filter = [s for s in sig_env.split(",") if s.strip()] if sig_env else None
    min_date = os.environ.get("MIN_DATE", "").strip()
    split_date = os.environ.get("SPLIT_DATE", "").strip()
    cd_env = os.environ.get("COOLDOWN_DAYS", "").strip()
    cooldown = int(cd_env) if cd_env.isdigit() else None

    run_backtest(
        entry_modes=entry_modes,
        tie_mode=tie_mode,
        signal_filter=sig_filter,
        min_date=min_date,
        split_date=split_date,
        cooldown_days=cooldown,
        save_outputs=True,
    )


if __name__ == "__main__":
    main()
