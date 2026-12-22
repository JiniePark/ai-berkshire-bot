import html
import os
import json
import smtplib
import time
from datetime import datetime, timedelta
from email.header import Header
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from zoneinfo import ZoneInfo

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

KST = ZoneInfo("Asia/Seoul")
REPORT_JSON = "reports/prob/latest_targets.json"
REPORT_HTML = "reports/prob/latest_targets.html"


def detect_mode() -> str:
    mode = os.environ.get("RUN_MODE", "auto").lower().strip()
    if mode != "auto":
        return mode
    now = datetime.now(KST)
    if now.day == 1:
        return "monthly"
    if now.weekday() == 5:
        return "weekly"
    return "daily"


def render_html(report: dict) -> str:
    def _rows(items):
        if not items:
            return (
                "<tr><td colspan='7' style='border:1px solid #e0e0e0;padding:10px;"
                "text-align:center;color:#666;'>해당 조건 포착 종목 없음</td></tr>"
            )
        out = []
        for x in items:
            u = x.get("up_probs", {})
            d = x.get("down_probs", {})
            ev_dt = html.escape(str(x.get("event_date", "")))
            corp = html.escape(str(x.get("corp_name", "")))
            code = html.escape(str(x.get("stock_code", "")))
            sig = html.escape(str(x.get("signal_type", "")))
            reg = html.escape(str(x.get("regime", "")))
            up_str = (
                f"+20%:{u.get('+20%', 0)*100:.0f}% / +30%:{u.get('+30%', 0)*100:.0f}% / "
                f"+40%:{u.get('+40%', 0)*100:.0f}% / +50%:{u.get('+50%', 0)*100:.0f}%"
            )
            dn_str = (
                f"-20%:{d.get('-20%', 0)*100:.0f}% / -30%:{d.get('-30%', 0)*100:.0f}% / "
                f"-40%:{d.get('-40%', 0)*100:.0f}% / -50%:{d.get('-50%', 0)*100:.0f}%"
            )
            out.append(
                f"<tr>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;white-space:nowrap;'>{ev_dt}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;white-space:nowrap;'><b>{corp}</b> ({code})</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;'>{sig}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;white-space:nowrap;'>{reg} (n={x.get('sample_n',0)})</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;color:#0b57d0;'>{up_str}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;color:#c5221f;'>{dn_str}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:7px;text-align:center;'>{x.get('rr_ratio',0)}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    th = "style='border:1px solid #e0e0e0;padding:7px;background:#f4f6f8;text-align:left;'"
    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker Report</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:980px;margin:0 auto;padding:16px;color:#222;">
  <h2 style="color:#0f2747;border-bottom:2px solid #0f2747;padding-bottom:8px;">
    AI Berkshire Prob Tracker 리포트 ({report['generated_at']} / 모드: {report['mode']})
  </h2>
  <p style="font-size:13px;color:#444;">
    누적 이벤트: <b>{report['total_events']:,}건</b> |
    학습 완료(CLOSED): <b>{report['closed_samples']:,}건</b> |
    진행 중(ACTIVE): <b>{report['active_samples']:,}건</b>
  </p>
  <h3 style="margin:20px 0 8px;padding:7px 12px;background:#1a73e8;color:#fff;border-radius:4px;font-size:14px;">
    상승 확률 타겟 TOP ({len(report['upside_targets'])}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:20px;">
    <tr><th {th}>포착일</th><th {th}>종목</th><th {th}>유형</th><th {th}>시황(표본)</th><th {th}>상승확률</th><th {th}>하락확률</th><th {th}>손익비</th></tr>
    {_rows(report['upside_targets'])}
  </table>
  <h3 style="margin:20px 0 8px;padding:7px 12px;background:#c5221f;color:#fff;border-radius:4px;font-size:14px;">
    하락·리스크 경보 TOP ({len(report['downside_alerts'])}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;">
    <tr><th {th}>포착일</th><th {th}>종목</th><th {th}>유형</th><th {th}>시황(표본)</th><th {th}>상승확률</th><th {th}>하락확률</th><th {th}>손익비</th></tr>
    {_rows(report['downside_alerts'])}
  </table>
</body></html>"""


def send_naver_email(report: dict, html_body: str):
    naver_user = os.environ.get("NAVER_USER", "").strip()
    naver_pw = (
        os.environ.get("NAVER_PW", "").strip()
        or os.environ.get("NAVER_APP_PASS", "").strip()
    )
    to_email = os.environ.get("TO_EMAIL", "").strip() or naver_user

    if not naver_user or not naver_pw:
        print(
            "[WARN] NAVER_USER 또는 NAVER_PW(NAVER_APP_PASS) 미설정으로 메일 발송을 생략합니다.",
            flush=True,
        )
        return

    now_kst = datetime.now(KST).strftime("%H:%M")
    subject = (
        f"[Prob Tracker | {report['mode']}] {report['generated_at']} ({now_kst} KST) "
        f"상승타겟 {len(report['upside_targets'])}건 / 하락경보 {len(report['downside_alerts'])}건"
    )

    msg = MIMEMultipart("alternative")
    msg["Subject"] = Header(subject, "utf-8")
    msg["From"] = naver_user
    msg["To"] = to_email
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    try:
        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
            server.login(naver_user, naver_pw)
            server.sendmail(naver_user, to_email, msg.as_string())
        print(f"[MAIL] 네이버 메일 발송 완료 -> {to_email}", flush=True)
    except smtplib.SMTPAuthenticationError as e:
        print(
            f"[ERROR] 네이버 SMTP 인증 실패(535): NAVER_APP_PASS(앱 비밀번호) 및 POP3/SMTP 사용 설정을 확인하세요. ({e})",
            flush=True,
        )
    except Exception as e:
        print(f"[ERROR] 네이버 메일 발송 실패: {type(e).__name__}: {e}", flush=True)


def main():
    t0 = time.time()
    cfg = load_config()
    mode = detect_mode()
    dry_run = os.environ.get("DRY_RUN", "false").lower() == "true"
    today = datetime.now(KST).strftime("%Y-%m-%d")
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
            start_dt = (datetime.now(KST) - timedelta(days=5)).strftime("%Y-%m-%d")
            print("[DRY-RUN] start_date 미입력으로 최근 5일만 빠르게 검증합니다.", flush=True)
        elif mode == "backfill":
            start_dt = cfg["backfill_start_date"]
        else:
            start_dt = (datetime.now(KST) - timedelta(days=5)).strftime("%Y-%m-%d")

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
        print("[DRY-RUN] 파일 저장, 커밋 및 메일 발송을 생략합니다.", flush=True)
        return

    html_body = render_html(report)
    save_ledger_and_state(ledger, state)
    save_matrix(matrix)
    os.makedirs(os.path.dirname(REPORT_JSON), exist_ok=True)
    with open(REPORT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
    with open(REPORT_HTML, "w", encoding="utf-8") as f:
        f.write(html_body)
    print("[DONE] 원장 및 타겟팅 리포트 저장 완료.", flush=True)

    send_naver_email(report, html_body)


if __name__ == "__main__":
    main()
