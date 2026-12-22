import calendar
import html
import json
import os
from datetime import datetime
from zoneinfo import ZoneInfo

import pandas as pd

from prob_engine.collector import load_config
from prob_engine.runner import COLOR_BLACK, COLOR_BLUE, COLOR_GREEN, COLOR_PURPLE, COLOR_RED, send_naver_email
from prob_engine.scorer import build_probability_matrix, score_active_targets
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


def main():
    cfg = load_config()
    year = int(os.environ.get("SCAN_YEAR", "2026"))
    granularity = os.environ.get("GRANULARITY", "all").strip().lower()
    rebuild = os.environ.get("REBUILD_EACH_WINDOW", "true").lower() == "true"
    send_mail = os.environ.get("SEND_MAIL", "true").lower() == "true"

    ledger = load_ledger()
    if ledger.empty:
        print("[WARN] events_ledger.csv가 비어 있습니다.", flush=True)
        return

    ledger["event_date_str"] = ledger["event_date"].astype(str).str.slice(0, 10)
    rows = []

    for label, start_dt, end_dt in build_windows(year, granularity):
        sub = ledger[(ledger["event_date_str"] >= start_dt) & (ledger["event_date_str"] <= end_dt)].copy()
        total = len(sub)
        closed = int((sub["status"] == "CLOSED").sum()) if total else 0
        active = int((sub["status"] == "ACTIVE").sum()) if total else 0

        if total:
            mat = build_probability_matrix(sub, cfg) if rebuild else {}
            targets = score_active_targets(sub, mat, cfg, as_of_date=end_dt) if rebuild else {
                "upside_targets": [],
                "downside_alerts": [],
            }
            up_n = len(targets.get("upside_targets", []))
            dn_n = len(targets.get("downside_alerts", []))
            by_sig = mat.get("by_signal", {}) if isinstance(mat, dict) else {}
            best_sig = max(by_sig.items(), key=lambda kv: kv[1].get("rr_ratio", 0), default=("NONE", {}))
            best_name = best_sig[0]
            best_rr = float(best_sig[1].get("rr_ratio", 0.0)) if best_sig[1] else 0.0
        else:
            up_n = dn_n = 0
            best_name, best_rr = "-", 0.0

        rows.append({
            "label": label,
            "range": f"{start_dt}~{end_dt}",
            "total": total,
            "closed": closed,
            "active": active,
            "upside": up_n,
            "downside": dn_n,
            "best_signal": best_name,
            "best_rr": round(best_rr, 2),
        })

    out_dir = "reports/prob"
    os.makedirs(out_dir, exist_ok=True)
    json_path = f"{out_dir}/period_scan_{year}_{granularity}.json"
    html_path = f"{out_dir}/period_scan_{year}_{granularity}.html"

    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({"year": year, "granularity": granularity, "windows": rows}, f, ensure_ascii=False, indent=2)

    tr_html = []
    for r in rows:
        rr_color = COLOR_GREEN if r["best_rr"] >= 1.2 else (COLOR_BLUE if r["best_rr"] >= 1.0 else COLOR_RED)
        tr_html.append(
            f"<tr>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLACK};'><b>{html.escape(r['label'])}</b></td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_PURPLE};'>{html.escape(r['range'])}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;'>{r['total']:,}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;'>{r['closed']:,} / {r['active']:,}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLUE};font-weight:bold;'>{r['upside']}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{COLOR_RED};font-weight:bold;'>{r['downside']}</td>"
            f"<td style='border:1px solid #d0d7de;padding:6px;color:{rr_color};font-weight:bold;'>{html.escape(r['best_signal'])} ({r['best_rr']:.2f})</td>"
            f"</tr>"
        )

    html_body = (
        f"<!DOCTYPE html><html lang='ko'><body style='font-family:Malgun Gothic,Arial,sans-serif;'>"
        f"<h2 style='color:{COLOR_BLACK};'>Prob Period Scanner ({year} | {granularity})</h2>"
        f"<table style='border-collapse:collapse;width:100%;font-size:12px;'>"
        f"<tr style='background:#f4f6f8;'><th>구간</th><th>기간</th><th>누적</th><th>완료/진행</th><th>상승</th><th>경보</th><th>최고 손익비 유형</th></tr>"
        + "\n".join(tr_html)
        + "</table></body></html>"
    )
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_body)

    print(f"[DONE] 기간 스캔 저장 완료: {json_path}", flush=True)
    if send_mail:
        report_stub = {
            "mode": f"period-{granularity}",
            "generated_at": datetime.now(KST).strftime("%Y-%m-%d"),
            "upside_targets": [{}] * sum(x["upside"] for x in rows),
            "downside_alerts": [{}] * sum(x["downside"] for x in rows),
        }
        send_naver_email(report_stub, html_body)


if __name__ == "__main__":
    main()
