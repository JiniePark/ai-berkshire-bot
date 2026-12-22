import html
import json
import os
import smtplib
import time
from datetime import datetime, timedelta
from email.header import Header
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from zoneinfo import ZoneInfo

from prob_engine.collector import (
    fetch_disclosures,
    fetch_market_regime,
    fetch_ohlcv,
    get_dart_api_key,
    load_config,
)
from prob_engine.scorer import (
    MATRIX_PATH,
    build_probability_matrix,
    load_matrix,
    save_matrix,
    score_active_targets,
)
from prob_engine.tracker import (
    append_new_events,
    load_ledger,
    save_ledger,
    update_mfe_mae,
)

KST = ZoneInfo("Asia/Seoul")
REPORT_JSON = "reports/prob/latest_targets.json"
REPORT_HTML = "reports/prob/latest_targets.html"


def detect_mode() -> str:
    mode = os.environ.get("RUN_MODE", "auto").lower().strip()
    if mode != "auto":
        return mode
    now = datetime.now(KST)
    # 오전 스케줄(09:00/09:30)만 월간·주간으로 처리하고, 평일 저녁 20:30은 1일이라도 daily 수집 실행
    if now.day == 1 and now.hour < 15:
        return "monthly"
    if now.weekday() == 5 and now.hour < 15:
        return "weekly"
    return "daily"


def _fmt_pct(val) -> str:
    if val is None:
        return "-"
    return f"{val:+.1f}%"


def render_html(report: dict, matrix: dict, cfg: dict) -> str:
    min_n = int(cfg.get("min_sample_alert", 15))
    td = "style='border:1px solid #e0e0e0;padding:6px;white-space:nowrap;'"
    th = "style='border:1px solid #e0e0e0;padding:6px;background:#f4f6f8;text-align:left;white-space:nowrap;'"

    # 1) 시그널 유형별 누적 통계 요약
    by_sig = matrix.get("by_signal", {})
    if by_sig:
        sig_rows = []
        for sig, st in sorted(by_sig.items(), key=lambda kv: kv[1].get("rr_ratio", 0), reverse=True):
            n = int(st.get("n", 0))
            mark = "" if n >= min_n else "*"
            p_u20 = st.get("up", {}).get("+20%", 0.0) * 100
            p_d20 = st.get("down", {}).get("-20%", 0.0) * 100
            sig_rows.append(
                f"<tr>"
                f"<td {td}><b>{html.escape(sig)}</b></td>"
                f"<td {td}>{n:,}{mark}</td>"
                f"<td {td} style='color:#0b57d0;'>{p_u20:.0f}%</td>"
                f"<td {td} style='color:#c5221f;'>{p_d20:.0f}%</td>"
                f"<td {td}>{st.get('avg_mfe', 0):+.1f}% / {st.get('avg_mae', 0):+.1f}%</td>"
                f"<td {td}>{st.get('rr_ratio', 0):.2f}</td>"
                f"</tr>"
            )
        sig_table_body = "\n".join(sig_rows)
    else:
        sig_table_body = f"<tr><td colspan='6' {td}>CLOSED 표본 없음 (백필 후 자동 생성)</td></tr>"

    # 2) 상승/하락 타겟 행 빌더
    def _target_rows(items: list, show_reason: bool) -> str:
        if not items:
            return f"<tr><td colspan='8' {td}>최근 {cfg.get('max_signal_age_days', 14)}일 내 해당 조건 종목 없음</td></tr>"
        out = []
        for x in items:
            u = x.get("up_probs", {})
            d = x.get("down_probs", {})
            n_mark = "" if x.get("reliable") else "*"
            sig_label = html.escape(str(x.get("signal_type", "")))
            if show_reason:
                sig_label = f"[{html.escape(str(x.get('reason', '')))}] {sig_label}"
            corp = html.escape(str(x.get("corp_name", "")))
            code = html.escape(str(x.get("stock_code", "")))
            ev_dt = html.escape(str(x.get("event_date", "")))
            reg = html.escape(str(x.get("regime", "")))
            up_str = f"{u.get('+20%', 0)*100:.0f}% / {u.get('+30%', 0)*100:.0f}%"
            dn_str = f"{d.get('-20%', 0)*100:.0f}% / {d.get('-30%', 0)*100:.0f}%"
            ret_str = f"{_fmt_pct(x.get('cur_ret_pct'))} / {_fmt_pct(x.get('t0_daily_gain_pct'))}"
            out.append(
                f"<tr>"
                f"<td {td}>{ev_dt}</td>"
                f"<td {td}><b>{corp}</b> ({code})</td>"
                f"<td style='border:1px solid #e0e0e0;padding:6px;'>{sig_label}</td>"
                f"<td {td}>{reg} (n={x.get('sample_n', 0)}{n_mark})</td>"
                f"<td {td}>{ret_str}</td>"
                f"<td {td} style='color:#0b57d0;'>{up_str}</td>"
                f"<td {td} style='color:#c5221f;'>{dn_str}</td>"
                f"<td {td} style='text-align:center;'>{x.get('rr_ratio', 0):.2f}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    upside_body = _target_rows(report["upside_targets"], show_reason=False)
    downside_body = _target_rows(report["downside_alerts"], show_reason=True)
    header_cols = (
        f"<th {th}>포착일</th><th {th}>종목</th><th {th}>유형</th><th {th}>시황(표본)</th>"
        f"<th {th}>현재/T0등락</th><th {th}>+20/+30%</th><th {th}>-20/-30%</th><th {th}>손익비</th>"
    )

    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:980px;margin:0 auto;padding:16px;color:#222;">
  <h2 style="color:#0f2747;border-bottom:2px solid #0f2747;padding-bottom:6px;margin-bottom:8px;">
    Prob Tracker 리포트 ({report['generated_at']} | {report['mode']})
  </h2>
  <p style="font-size:13px;color:#444;margin-top:0;">
    누적: <b>{report['total_events']:,}건</b> |
    완료(CLOSED): <b>{report['closed_samples']:,}건</b> |
    진행(ACTIVE): <b>{report['active_samples']:,}건</b> |
    포착 기준: <b>{report['cutoff_date']} 이후</b>
  </p>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:#37474f;color:#fff;border-radius:4px;font-size:13px;">
    1. 시그널 유형별 누적 성과 요약 (60거래일 만료 표본)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:18px;">
    <tr><th {th}>시그널 유형</th><th {th}>표본(n)</th><th {th}>P(+20%)</th><th {th}>P(-20%)</th><th {th}>평균 MFE/MAE</th><th {th}>손익비(P+20/P-20)</th></tr>
    {sig_table_body}
  </table>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:#1a73e8;color:#fff;border-radius:4px;font-size:13px;">
    2. 최근 상승 확률 타겟 TOP ({len(report['upside_targets'])}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:18px;">
    <tr>{header_cols}</tr>
    {upside_body}
  </table>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:#c5221f;color:#fff;border-radius:4px;font-size:13px;">
    3. 최근 하락·악재 경보 TOP ({len(report['downside_alerts'])}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:12px;">
    <tr>{header_cols}</tr>
    {downside_body}
  </table>

  <p style="font-size:11px;color:#666;">
    * 표본 부족(n &lt; {min_n}) 주의. OpenDART 공시 접수일(T0) 종가 기준 집계이므로 장마감 후 공시는 익일 시가 반응과 차이가 있을 수 있습니다.
  </p>
</body></html>"""


def send_naver_email(report: dict, html_body: str):
    naver_user = os.environ.get("NAVER_USER", "").strip()
    naver_pw = os.environ.get("NAVER_PW", "").strip() or os.environ.get("NAVER_APP_PASS", "").strip()
    to_email = os.environ.get("TO_EMAIL", "").strip() or naver_user

    if not naver_user or not naver_pw:
        print("[WARN] NAVER_USER 또는 NAVER_APP_PASS 미설정으로 메일 발송을 생략합니다.", flush=True)
        return

    now_kst = datetime.now(KST).strftime("%H:%M")
    subject = (
        f"[Prob Tracker | {report['mode']}] {report['generated_at']} ({now_kst} KST) "
        f"상승 {len(report['upside_targets'])}건 / 경보 {len(report['downside_alerts'])}건"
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
    ledger_updated = False

    if mode in ("backfill", "daily"):
        api_key = get_dart_api_key()
        if env_start:
            start_dt = env_start
        elif dry_run or mode == "daily":
            start_dt = (datetime.now(KST) - timedelta(days=5)).strftime("%Y-%m-%d")
        else:
            start_dt = cfg["backfill_start_date"]

        if start_dt > end_dt:
            raise ValueError(f"start_date({start_dt})가 end_date({end_dt})보다 늦습니다.")

        print(f"[INFO] 공시·시황 수집 구간: {start_dt} ~ {end_dt}", flush=True)
        disc_df = fetch_disclosures(api_key, start_dt, end_dt, cfg)
        regime_df = fetch_market_regime(start_dt, end_dt, cfg)
        ledger = append_new_events(ledger, disc_df, regime_df, cfg)
        ledger = update_mfe_mae(ledger, fetch_ohlcv, end_dt)
        ledger_updated = True

    rebuild_matrix = mode in ("backfill", "weekly", "monthly") or not os.path.exists(MATRIX_PATH)
    matrix = build_probability_matrix(ledger, cfg) if rebuild_matrix else load_matrix()

    targets = score_active_targets(ledger, matrix, cfg, as_of_date=end_dt)

    report = {
        "generated_at": end_dt,
        "mode": mode,
        "cutoff_date": targets["cutoff_date"],
        "total_events": int(len(ledger)),
        "closed_samples": int((ledger["status"] == "CLOSED").sum()) if not ledger.empty else 0,
        "active_samples": int((ledger["status"] == "ACTIVE").sum()) if not ledger.empty else 0,
        "upside_targets": targets["upside_targets"],
        "downside_alerts": targets["downside_alerts"],
    }

    elapsed = time.time() - t0
    print(
        f"[SUMMARY] 전체={report['total_events']} | CLOSED={report['closed_samples']} | "
        f"ACTIVE={report['active_samples']} | 상승={len(report['upside_targets'])} | "
        f"경보={len(report['downside_alerts'])} | 소요={elapsed:.1f}초",
        flush=True,
    )

    if dry_run:
        print("[DRY-RUN] 파일 저장, 커밋 및 메일 발송을 생략합니다.", flush=True)
        return

    html_body = render_html(report, matrix, cfg)
    if ledger_updated:
        save_ledger(ledger)
    if rebuild_matrix:
        save_matrix(matrix)

    os.makedirs(os.path.dirname(REPORT_JSON), exist_ok=True)
    with open(REPORT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
    with open(REPORT_HTML, "w", encoding="utf-8") as f:
        f.write(html_body)
    print("[DONE] 리포트 저장 완료.", flush=True)

    send_naver_email(report, html_body)


if __name__ == "__main__":
    main()
