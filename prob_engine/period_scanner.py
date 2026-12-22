import calendar
import html
import json
import os
from datetime import datetime
from zoneinfo import ZoneInfo

from prob_engine.collector import load_config
from prob_engine.runner import (
    COLOR_BLACK,
    COLOR_BLUE,
    COLOR_GREEN,
    COLOR_PURPLE,
    COLOR_RED,
    SIGNAL_KO_MAP,
    _dart_link,
    _fmt_pct,
    _naver_finance_url,
    _target_conclusion,
    send_naver_email,
)
from prob_engine.scorer import build_probability_matrix, load_matrix, score_active_targets
from prob_engine.tracker import load_ledger

KST = ZoneInfo("Asia/Seoul")


def build_windows(year: int, granularity: str) -> list[tuple[str, str, str]]:
    windows: list[tuple[str, str, str]] = []
    if granularity in ("all", "half"):
        windows.extend([
            (f"{year}-H1", f"{year}-01-01", f"{year}-06-30"),
            (f"{year}-H2", f"{year}-07-01", f"{year}-12-31"),
        ])
    if granularity in ("all", "quarterly"):
        windows.extend([
            (f"{year}-Q1", f"{year}-01-01", f"{year}-03-31"),
            (f"{year}-Q2", f"{year}-04-01", f"{year}-06-30"),
            (f"{year}-Q3", f"{year}-07-01", f"{year}-09-30"),
            (f"{year}-Q4", f"{year}-10-01", f"{year}-12-31"),
        ])
    if granularity in ("all", "monthly"):
        for m in range(1, 13):
            last_d = calendar.monthrange(year, m)[1]
            windows.append((f"{year}-{m:02d}", f"{year}-{m:02d}-01", f"{year}-{m:02d}-{last_d:02d}"))
    return windows


def _render_detail_table(items: list[dict], is_upside: bool, min_n: int, limit: int = 10) -> str:
    if not items:
        return f"<p style='font-size:11px;color:#57606a;margin:4px 0 10px;'>해당 종목 없음</p>"

    th = f"style='border:1px solid #d0d7de;padding:5px;background:#f4f6f8;color:{COLOR_BLACK};text-align:left;white-space:nowrap;'"
    td = f"style='border:1px solid #d0d7de;padding:5px;color:{COLOR_BLACK};vertical-align:top;'"
    td_nw = f"style='border:1px solid #d0d7de;padding:5px;color:{COLOR_BLACK};white-space:nowrap;vertical-align:top;'"

    rows_html = []
    for x in items[:limit]:
        u = x.get("up_probs", {})
        d = x.get("down_probs", {})
        n = int(x.get("sample_n", 0) or 0)
        mark = "" if x.get("reliable", n >= min_n) else "*"
        sig = str(x.get("signal_type", ""))
        sig_ko = SIGNAL_KO_MAP.get(sig, "기타 공시")
        sig_label = html.escape(sig)
        if not is_upside and x.get("reason"):
            sig_label = f"[{html.escape(str(x.get('reason')))}] {sig_label}"

        corp = html.escape(str(x.get("corp_name", "")))
        code = html.escape(str(x.get("stock_code", "")))
        ev_dt = html.escape(str(x.get("event_date", "")))
        reg = html.escape(str(x.get("regime", "")))
        rr = float(x.get("rr_ratio", 0.0) or 0.0)
        c_color, c_text = _target_conclusion(x, is_upside=is_upside, min_n=min_n)

        cur_ret = x.get("cur_ret_pct")
        t0_ret = x.get("t0_daily_gain_pct")
        cur_str = "N/A" if cur_ret is None else _fmt_pct(cur_ret)
        t0_str = "N/A" if t0_ret is None else _fmt_pct(t0_ret)

        naver_url = _naver_finance_url(code)
        dart_url, dart_label = _dart_link(x)
        links = (
            f"<a href='{naver_url}' style='color:{COLOR_BLUE};text-decoration:none;font-weight:bold;'>네이버금융</a>"
            f" | <a href='{dart_url}' style='color:{COLOR_BLACK};text-decoration:none;'>{dart_label}</a>"
        )

        rows_html.append(
            f"<tr>"
            f"<td {td_nw}>{ev_dt}</td>"
            f"<td {td}><b>{corp}</b> ({code})<br><span style='font-size:10px;'>{links}</span></td>"
            f"<td {td}>{sig_label}<br><span style='font-size:10px;color:#57606a;'>{html.escape(sig_ko)}</span></td>"
            f"<td {td_nw}>{reg} (n={n}{mark})</td>"
            f"<td {td_nw}>{cur_str} / {t0_str}</td>"
            f"<td {td_nw} style='color:{COLOR_BLUE};font-weight:bold;'>{u.get('+20%',0)*100:.0f}%/{u.get('+30%',0)*100:.0f}%</td>"
            f"<td {td_nw} style='color:{COLOR_RED};font-weight:bold;'>{d.get('-20%',0)*100:.0f}%/{d.get('-30%',0)*100:.0f}%</td>"
            f"<td {td_nw} style='color:{c_color};font-weight:bold;text-align:center;'>{rr:.2f}</td>"
            f"<td {td} style='color:{c_color};font-size:10px;font-weight:bold;'>{html.escape(c_text)}</td>"
            f"</tr>"
        )

    extra = ""
    if len(items) > limit:
        extra = f"<div style='font-size:10px;color:#57606a;margin:3px 0 8px;'>* 상위 {limit}건 표시 (전체 {len(items)}건은 JSON 리포트 참조)</div>"

    return (
        f"<table style='border-collapse:collapse;width:100%;font-size:11px;margin-bottom:6px;'>"
        f"<tr>"
        f"<th {th}>포착일</th><th {th}>종목/링크</th><th {th}>유형</th><th {th}>시황(표본)</th>"
        f"<th {th}>현재/T0</th><th {th}>+20/+30%</th><th {th}>-20/-30%</th><th {th}>손익비</th><th {th}>결론</th>"
        f"</tr>"
        + "\n".join(rows_html)
        + f"</table>{extra}"
    )


def main():
    cfg = load_config()
    min_n = int(cfg.get("min_sample_alert", 15))
    detail_limit = int(os.environ.get("DETAIL_LIMIT", "10"))
    year = int(os.environ.get("SCAN_YEAR", "2026"))
    granularity = os.environ.get("GRANULARITY", "all").strip().lower()
    rebuild = os.environ.get("REBUILD_EACH_WINDOW", "true").lower() == "true"
    send_mail = os.environ.get("SEND_MAIL", "true").lower() == "true"

    ledger = load_ledger()
    if ledger.empty:
        print("[WARN] events_ledger.csv가 비어 있습니다.", flush=True)
        return

    global_matrix = load_matrix() if os.path.exists("data/prob_ledger/probability_matrix.json") else {}
    ledger["event_date_str"] = ledger["event_date"].astype(str).str.slice(0, 10)

    windows_data = []
    summary_rows_html = []
    detail_sections_html = []

    for label, start_dt, end_dt in build_windows(year, granularity):
        sub = ledger[(ledger["event_date_str"] >= start_dt) & (ledger["event_date_str"] <= end_dt)].copy()
        total = len(sub)
        closed = int((sub["status"] == "CLOSED").sum()) if total else 0
        active = int((sub["status"] == "ACTIVE").sum()) if total else 0

        upside_list = []
        downside_list = []
        best_name, best_rr = "-", 0.0
        matrix_note = "CLOSED 표본 없음"

        if total:
            mat = build_probability_matrix(sub, cfg) if (rebuild and closed >= min_n) else global_matrix
            if not mat and global_matrix:
                mat = global_matrix
            if isinstance(mat, dict) and mat.get("by_signal"):
                by_sig = mat["by_signal"]
                best_sig = max(by_sig.items(), key=lambda kv: kv[1].get("rr_ratio", 0), default=("NONE", {}))
                best_name = best_sig[0]
                best_rr = float(best_sig[1].get("rr_ratio", 0.0)) if best_sig[1] else 0.0
                matrix_note = "구간 매트릭스" if (rebuild and closed >= min_n) else "누적 매트릭스 폴백"

            targets = score_active_targets(sub, mat or {}, cfg, as_of_date=end_dt)
            upside_list = targets.get("upside_targets", [])
            downside_list = targets.get("downside_alerts", [])

        win_obj = {
            "label": label,
            "range": f"{start_dt}~{end_dt}",
            "total": total,
            "closed": closed,
            "active": active,
            "upside": len(upside_list),
            "downside": len(downside_list),
            "best_signal": best_name,
            "best_rr": round(best_rr, 2),
            "matrix_source": matrix_note,
            "upside_targets": upside_list,
            "downside_alerts": downside_list,
        }
        windows_data.append(win_obj)

        rr_color = COLOR_GREEN if best_rr >= 1.2 else (COLOR_BLUE if best_rr >= 1.0 else (COLOR_PURPLE if best_name == "-" else COLOR_RED))
        summary_rows_html.append(
            f"<tr>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLACK};'><b>{html.escape(label)}</b></td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLACK};white-space:nowrap;'>{html.escape(start_dt)}~{html.escape(end_dt)}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;text-align:right;'>{total:,}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;text-align:right;'>{closed:,} / {active:,}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLUE};font-weight:bold;text-align:right;'>{len(upside_list)}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_RED};font-weight:bold;text-align:right;'>{len(downside_list)}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{rr_color};font-weight:bold;'>{html.escape(best_name)} ({best_rr:.2f})</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;font-size:11px;color:#57606a;'>{html.escape(matrix_note)}</td>"
            f"</tr>"
        )

        if upside_list or downside_list:
            sec_html = (
                f"<div style='margin-top:16px;border:1px solid #d0d7de;border-radius:6px;padding:10px;'>"
                f"<h4 style='margin:0 0 8px;color:{COLOR_BLACK};'>{html.escape(label)} ({start_dt}~{end_dt}) — "
                f"<span style='color:{COLOR_BLUE};'>상승 {len(upside_list)}건</span> / "
                f"<span style='color:{COLOR_RED};'>경보 {len(downside_list)}건</span></h4>"
                f"<div style='font-size:11px;font-weight:bold;color:{COLOR_BLUE};margin-bottom:3px;'>상승 확률 타겟</div>"
                + _render_detail_table(upside_list, is_upside=True, min_n=min_n, limit=detail_limit)
                + f"<div style='font-size:11px;font-weight:bold;color:{COLOR_RED};margin:6px 0 3px;'>하락·악재 경보</div>"
                + _render_detail_table(downside_list, is_upside=False, min_n=min_n, limit=detail_limit)
                + "</div>"
            )
            detail_sections_html.append(sec_html)

    out_dir = "reports/prob"
    os.makedirs(out_dir, exist_ok=True)
    json_path = f"{out_dir}/period_scan_{year}_{granularity}.json"
    html_path = f"{out_dir}/period_scan_{year}_{granularity}.html"

    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({"year": year, "granularity": granularity, "windows": windows_data}, f, ensure_ascii=False, indent=2)

    html_body = (
        f"<!DOCTYPE html><html lang='ko'><body style='font-family:Malgun Gothic,Arial,sans-serif;max-width:1080px;margin:0 auto;padding:14px;color:{COLOR_BLACK};'>"
        f"<h2 style='border-bottom:2px solid {COLOR_BLACK};padding-bottom:6px;'>Prob Period Scanner ({year} | {html.escape(granularity)})</h2>"
        f"<h3 style='background:{COLOR_BLACK};color:#fff;padding:6px 10px;border-radius:4px;font-size:13px;'>1. 구간별 요약</h3>"
        f"<table style='border-collapse:collapse;width:100%;font-size:12px;margin-bottom:14px;'>"
        f"<tr style='background:#f4f6f8;'><th>구간</th><th>기간</th><th>누적</th><th>완료/진행</th><th>상승</th><th>경보</th><th>최고 손익비 유형</th><th>기준</th></tr>"
        + "\n".join(summary_rows_html)
        + "</table>"
        f"<h3 style='background:{COLOR_PURPLE};color:#fff;padding:6px 10px;border-radius:4px;font-size:13px;'>2. 구간별 종목 세부 내역 (상위 {detail_limit}건 기준)</h3>"
        + ("".join(detail_sections_html) if detail_sections_html else "<p>상세 포착 종목이 없습니다.</p>")
        + "</body></html>"
    )
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_body)

    print(f"[DONE] 기간 스캔 저장 완료: {json_path}", flush=True)
    if send_mail:
        report_stub = {
            "mode": f"period-{granularity}",
            "generated_at": datetime.now(KST).strftime("%Y-%m-%d"),
            "upside_targets": [{}] * sum(x["upside"] for x in windows_data),
            "downside_alerts": [{}] * sum(x["downside"] for x in windows_data),
        }
        send_naver_email(report_stub, html_body)


if __name__ == "__main__":
    main()
