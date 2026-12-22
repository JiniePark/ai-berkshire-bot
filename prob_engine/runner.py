import os
import json
import time
from datetime import datetime, timedelta

from prob_engine.collector import (
    load_config,
    get_dart_api_key,
    fetch_disclosures,
    fetch_market_regime,
    fetch_ohlcv,
)
from prob_engine.tracker import (
    load_ledger,
    load_history_state,
    save_ledger_and_state,
    append_new_events,
    update_mfe_mae,
)
from prob_engine.scorer import (
    build_probability_matrix,
    save_matrix,
    load_matrix,
    score_active_targets,
)

REPORT_JSON = "reports/prob/latest_targets.json"
REPORT_HTML = "reports/prob/latest_targets.html"


def detect_mode() -> str:
    mode = os.environ.get("RUN_MODE", "auto").lower().strip()
    if mode != "auto":
        return mode
    now = datetime.now()
    if now.day == 1:
        return "monthly"
    if now.weekday() == 5:
        return "weekly"
    return "daily"


def render_html(report: dict) -> str:
    def _rows(items):
        if not items:
            return "<tr><td colspan='7'>해당 조건 포착 종목 없음</td></tr>"
        out = []
        for x in items:
            u = x["up_probs"]
            d = x["down_probs"]
            out.append(
                f"<tr>"
                f"<td>{x['event_date']}</td>"
                f"<td><b>{x['corp_name']}</b> ({x['stock_code']})</td>"
                f"<td>{x['signal_type']}</td>"
                f"<td>{x['regime']} (n={x['sample_n']})</td>"
                f"<td>+20%:{u['+20%']*100:.0f}% / +30%:{u['+30%']*100:.0f}% / +40%:{u['+40%']*100:.0f}% / +50%:{u['+50%']*100:.0f}%</td>"
                f"<td>-20%:{d['-20%']*100:.0f}% / -30%:{d['-30%']*100:.0f}% / -40%:{d['-40%']*100:.0f}% / -50%:{d['-50%']*100:.0f}%</td>"
                f"<td>{x['rr_ratio']}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker Report</title>
<style>body{{font-family:sans-serif;padding:20px}}table{{border-collapse:collapse;width:100%;margin-bottom:24px}}th,td{{border:1px solid #ddd;padding:8px;font-size:13px}}th{{background:#f4f6f8}}</style>
</head><body>
<h2>AI Berkshire Prob Tracker 리포트 ({report['generated_at']} / 모드: {report['mode']})</h2>
<p>누적 이벤트: {report['total_events']}건 | 학습 완료(CLOSED): {report['closed_samples']}건 | 진행 중(ACTIVE): {report['active_samples']}건</p>
<h3>상승 확률 타겟 TOP</h3>
<table><tr><th>포착일</th><th>종목</th><th>유형</th><th>시황(표본)</th><th>상승확률</th><th>하락확률</th><th>손익비</th></tr>{_rows(report['upside_targets'])}</table>
<h3>하락·리스크 경보 TOP</h3>
<table><tr><th>포착일</th><th>종목</th><th>유형</th><th>시황(표본)</th><th>상승확률</th><th>하락확률</th><th>손익비</th></tr>{_rows(report['downside_alerts'])}</table>
</body></html>"""


def main():
    t0 = time.time()
    cfg = load_config()
    mode = detect_mode()
    dry_run = os.environ.get("DRY_RUN", "false").lower() == "true"
    today = datetime.now().strftime("%Y-%m-%d")
    env_start = os.environ.get("START_DATE", "").strip()
    env_end = os.environ.get("END_DATE", "").strip()
    end_dt = env_end or today

    print(f"[INFO] Prob Engine 실행 | mode={mode} | dry_run={dry_run} | end_date={end_dt}", flush=True)

    ledger = load_ledger()
    state = load_history_state()

    if mode in ("backfill", "daily"):
        api_key = get_dart_api_key()
        if env_start:
            start_dt = env_start
        elif dry_run:
            start_dt = (datetime.now() - timedelta(days=5)).strftime("%Y-%m-%d")
            print("[DRY-RUN] start_date 미입력으로 최근 5일만 빠르게 검증합니다.", flush=True)
        elif mode == "backfill":
            start_dt = cfg["backfill_start_date"]
        else:
            start_dt = (datetime.now() - timedelta(days=5)).strftime("%Y-%m-%d")

        print(f"[INFO] 공시·시황 수집 구간: {start_dt} ~ {end_dt}", flush=True)
        disc_df = fetch_disclosures(api_key, start_dt, end_dt, cfg)
        regime_df = fetch_market_regime(start_dt, end_dt, cfg)
        ledger = append_new_events(ledger, state, disc_df, regime_df, cfg)
        ledger = update_mfe_mae(ledger, fetch_ohlcv, end_dt)

    if mode in ("backfill", "weekly", "monthly") or not os.path.exists("data/prob_ledger/probability_matrix.json"):
        matrix = build_probability_matrix(ledger, cfg)
    else:
        matrix = load_matrix()

    targets = score_active_targets(ledger, matrix, cfg)

    report = {
        "generated_at": end_dt,
        "mode": mode,
        "total_events": int(len(ledger)),
        "closed_samples": int((ledger["status"] == "CLOSED").sum()) if not ledger.empty else 0,
        "active_samples": int((ledger["status"] == "ACTIVE").sum()) if not ledger.empty else 0,
        "upside_targets": targets["upside_targets"],
        "downside_alerts": targets["downside_alerts"],
    }

    elapsed = time.time() - t0
    print(
        f"[SUMMARY] 전체={report['total_events']} | CLOSED={report['closed_samples']} | "
        f"ACTIVE={report['active_samples']} | 상승타겟={len(report['upside_targets'])} | "
        f"하락경보={len(report['downside_alerts'])} | 소요={elapsed:.1f}초",
        flush=True,
    )

    if dry_run:
        print("[DRY-RUN] 파일 저장 및 커밋을 생략합니다.", flush=True)
        return

    save_ledger_and_state(ledger, state)
    save_matrix(matrix)
    os.makedirs(os.path.dirname(REPORT_JSON), exist_ok=True)
    with open(REPORT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
    with open(REPORT_HTML, "w", encoding="utf-8") as f:
        f.write(render_html(report))
    print("[DONE] 원장 및 타겟팅 리포트 저장 완료.", flush=True)


if __name__ == "__main__":
    main()
