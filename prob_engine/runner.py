import html
import inspect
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
from prob_engine.dart_detail import (
    enrich_targets_with_details,
    load_details,
    save_details,
    update_details,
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
    if now.day == 1 and now.hour < 15:
        return "monthly"
    if now.weekday() == 5 and now.hour < 15:
        return "weekly"
    return "daily"


def _fmt_pct(val) -> str:
    if val is None:
        return "-"
    try:
        fv = float(val)
        return f"{fv:+.1f}%"
    except Exception:
        return "-"


def _call_score_targets(ledger, matrix: dict, cfg: dict, end_dt: str) -> dict:
    """구·신버전 scorer.py 시그니처 모두와 안전 호환."""
    sig = inspect.signature(score_active_targets)
    if "as_of_date" in sig.parameters:
        res = score_active_targets(ledger, matrix, cfg, as_of_date=end_dt)
    else:
        print(
            "[WARN] 구버전 scorer.py 감지됨(as_of_date 미지원). "
            "최신 간소화 scorer.py 교체를 권장합니다.",
            flush=True,
        )
        res = score_active_targets(ledger, matrix, cfg)

    min_n = int(cfg.get("min_sample_alert", 15))
    max_age = int(cfg.get("max_signal_age_days", 14))
    cutoff = res.get("cutoff_date") or (
        datetime.strptime(end_dt, "%Y-%m-%d") - timedelta(days=max_age)
    ).strftime("%Y-%m-%d")

    def _norm(items: list) -> list:
        out = []
        for x in items:
            row = dict(x)
            if "reliable" not in row:
                row["reliable"] = int(row.get("sample_n", 0)) >= min_n
            if "reason" not in row:
                row["reason"] = "RISK" if row.get("signal_type") in cfg.get("risk_signals", []) else "PROB"
            out.append(row)
        return out

    return {
        "cutoff_date": cutoff,
        "upside_targets": _norm(res.get("upside_targets", [])),
        "downside_alerts": _norm(res.get("downside_alerts", [])),
    }


def _grade_badge(grade: str) -> str:
    colors = {
        "HIGH": ("#0b57d0", "#e8f0fe"),
        "NORMAL": ("#37474f", "#eceff1"),
        "LOW": ("#5f6368", "#f1f3f4"),
        "WARN_DILUTION": ("#b06000", "#fef7e0"),
        "WARN_GOV": ("#c5221f", "#fce8e6"),
        "PENDING": ("#757575", "#fafafa"),
        "UNKNOWN": ("#757575", "#fafafa"),
    }
    fg, bg = colors.get(grade, ("#5f6368", "#f1f3f4"))
    safe = html.escape(grade or "-")
    return (
        f"<span style='display:inline-block;padding:1px 5px;border-radius:3px;"
        f"font-size:10px;font-weight:bold;color:{fg};background:{bg};'>{safe}</span>"
    )


def render_html(report: dict, matrix: dict, cfg: dict) -> str:
    min_n = int(cfg.get("min_sample_alert", 15))
    td = "style='border:1px solid #e0e0e0;padding:6px;white-space:nowrap;'"
    td_wrap = "style='border:1px solid #e0e0e0;padding:6px;font-size:11px;'"
    th = "style='border:1px solid #e0e0e0;padding:6px;background:#f4f6f8;text-align:left;white-space:nowrap;'"

    by_sig = matrix.get("by_signal", {})
    if by_sig:
        def _sig_rr(st: dict) -> float:
            if "rr_ratio" in st:
                return float(st["rr_ratio"])
            pu = float(st.get("up", {}).get("+20%", 0.0))
            pdn = float(st.get("down", {}).get("-20%", 0.0))
            return pu / max(pdn, 0.05)

        sig_rows = []
        for sig, st in sorted(by_sig.items(), key=lambda kv: _sig_rr(kv[1]), reverse=True):
            n = int(st.get("n", 0))
            mark = "" if n >= min_n else "*"
            p_u20 = float(st.get("up", {}).get("+20%", 0.0)) * 100
            p_d20 = float(st.get("down", {}).get("-20%", 0.0)) * 100
            mfe_mae = (
                f"{st['avg_mfe']:+.1f}% / {st['avg_mae']:+.1f}%"
                if ("avg_mfe" in st and "avg_mae" in st)
                else "-"
            )
            sig_rows.append(
                f"<tr>"
                f"<td {td}><b>{html.escape(sig)}</b></td>"
                f"<td {td}>{n:,}{mark}</td>"
                f"<td {td} style='color:#0b57d0;'>{p_u20:.0f}%</td>"
                f"<td {td} style='color:#c5221f;'>{p_d20:.0f}%</td>"
                f"<td {td}>{mfe_mae}</td>"
                f"<td {td}>{_sig_rr(st):.2f}</td>"
                f"</tr>"
            )
        sig_table_body = "\n".join(sig_rows)
    else:
        sig_table_body = f"<tr><td colspan='6' {td}>CLOSED 표본 없음 (백필 후 자동 생성)</td></tr>"

    def _target_rows(items: list, show_reason: bool) -> str:
        if not items:
            return f"<tr><td colspan='9' {td}>최근 {cfg.get('max_signal_age_days', 14)}일 내 해당 조건 종목 없음</td></tr>"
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
            up_str = f"{float(u.get('+20%', 0))*100:.0f}% / {float(u.get('+30%', 0))*100:.0f}%"
            dn_str = f"{float(d.get('-20%', 0))*100:.0f}% / {float(d.get('-30%', 0))*100:.0f}%"
            ret_str = f"{_fmt_pct(x.get('cur_ret_pct'))} / {_fmt_pct(x.get('t0_daily_gain_pct'))}"

            badge = _grade_badge(str(x.get("detail_grade", "PENDING")))
            summary = html.escape(str(x.get("detail_summary", "-")))
            rep_nm = html.escape(str(x.get("report_nm", "")))
            url = str(x.get("dart_url", ""))
            if url:
                link_html = f"<a href='{html.escape(url)}' style='color:#1a73e8;text-decoration:none;'>원문</a>"
            else:
                link_html = ""
            detail_cell = f"{badge} {summary}"
            if rep_nm:
                detail_cell += f"<br><span style='color:#666;'>{rep_nm[:38]}</span>"
            if link_html:
                detail_cell += f" ({link_html})"

            out.append(
                f"<tr>"
                f"<td {td}>{ev_dt}</td>"
                f"<td {td}><b>{corp}</b> ({code})</td>"
                f"<td {td_wrap}>{sig_label}</td>"
                f"<td {td_wrap}>{detail_cell}</td>"
                f"<td {td}>{reg} (n={x.get('sample_n', 0)}{n_mark})</td>"
                f"<td {td}>{ret_str}</td>"
                f"<td {td} style='color:#0b57d0;'>{up_str}</td>"
                f"<td {td} style='color:#c5221f;'>{dn_str}</td>"
                f"<td {td} style='text-align:center;'>{float(x.get('rr_ratio', 0)):.2f}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    upside_body = _target_rows(report["upside_targets"], show_reason=False)
    downside_body = _target_rows(report["downside_alerts"], show_reason=True)
    header_cols = (
        f"<th {th}>포착일</th><th {th}>종목</th><th {th}>유형</th><th {th}>원문 핵심 / 링크</th>"
        f"<th {th}>시황(표본)</th><th {th}>현재/T0등락</th><th {th}>+20/+30%</th>"
        f"<th {th}>-20/-30%</th><th {th}>손익비</th>"
    )

    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:1180px;margin:0 auto;padding:16px;color:#222;">
  <h2 style="color:#0f2747;border-bottom:2px solid #0f2747;padding-bottom:6px;margin-bottom:8px;">
    Prob Tracker 리포트 ({report['generated_at']} | {report['mode']})
  </h2>
  <p style="font-size:13px;color:#444;margin-top:0;">
    누적: <b>{report['total_events']:,}건</b> |
    완료(CLOSED): <b>{report['closed_samples']:,}건</b> |
    진행(ACTIVE): <b>{report['active_samples']:,}건</b> |
    원문파싱: <b>{report['parsed_details']:,}건</b> |
    포착 기준: <b>{report['cutoff_date']} 이후</b>
  </p>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:#37474f;color:#fff;border-radius:4px;font-size:13px;">
    1. 시그널 유형별 누적 성과 요약 (60거래일 만료 표본)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:18px;">
    <tr><th {th}>시그널 유형</th><th {th}>표본(n)</th><th {th}>P(+20%)</th><th {th}>P(-20%)</th><th {th}>평균 MFE/MAE</th><th {th}>확률비(P+20/P-20)</th></tr>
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
    * 표본 부족(n &lt; {min_n}) 주의. 손익비 표기는 P(+20%)/P(-20%) 도달 확률 비대칭 지표이며, 실제 TP/SL 선후관계·비용 차감 기대값은 backtest_path.py 리포트를 함께 확인하세요.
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
    env_max_detail = os.environ.get("MAX_DETAIL_FETCH", "").strip()
    end_dt = env_end or today

    print(f"[INFO] Prob Engine 실행 | mode={mode} | dry_run={dry_run} | end_date={end_dt}", flush=True)
    ledger = load_ledger()
    details = load_details()
    ledger_updated = False
    details_updated = False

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

        # 일간 모드에서만 최근 공시 원문 자동 파싱 (백필 시 API 과부하 방지)
        if mode == "daily" and cfg.get("detail_parser", {}).get("enabled", True):
            max_fetch = int(env_max_detail) if env_max_detail.isdigit() else int(
                cfg["detail_parser"].get("daily_max_fetch", 40)
            )
            if dry_run:
                max_fetch = min(max_fetch, 5)
            details, details_updated = update_details(
                ledger, details, api_key, cfg, max_fetch=max_fetch, prioritize_recent=True
            )

    elif mode == "details":
        api_key = get_dart_api_key()
        max_fetch = int(env_max_detail) if env_max_detail.isdigit() else int(
            cfg.get("detail_parser", {}).get("backfill_max_fetch", 250)
        )
        if dry_run:
            max_fetch = min(max_fetch, 10)
        details, details_updated = update_details(
            ledger, details, api_key, cfg, max_fetch=max_fetch, prioritize_recent=True
        )

    rebuild_matrix = mode in ("backfill", "weekly", "monthly") or not os.path.exists(MATRIX_PATH)
    matrix = build_probability_matrix(ledger, cfg) if rebuild_matrix else load_matrix()

    targets = _call_score_targets(ledger, matrix, cfg, end_dt)
    upside = enrich_targets_with_details(targets["upside_targets"], ledger, details)
    downside = enrich_targets_with_details(targets["downside_alerts"], ledger, details)

    parsed_ok = int((details["parse_status"] == "OK").sum()) if not details.empty else 0
    report = {
        "generated_at": end_dt,
        "mode": mode,
        "cutoff_date": targets["cutoff_date"],
        "total_events": int(len(ledger)),
        "closed_samples": int((ledger["status"] == "CLOSED").sum()) if not ledger.empty else 0,
        "active_samples": int((ledger["status"] == "ACTIVE").sum()) if not ledger.empty else 0,
        "parsed_details": parsed_ok,
        "upside_targets": upside,
        "downside_alerts": downside,
    }

    elapsed = time.time() - t0
    print(
        f"[SUMMARY] 전체={report['total_events']} | CLOSED={report['closed_samples']} | "
        f"ACTIVE={report['active_samples']} | 원문OK={parsed_ok} | 상승={len(upside)} | "
        f"경보={len(downside)} | 소요={elapsed:.1f}초",
        flush=True,
    )

    if dry_run:
        print("[DRY-RUN] 파일 저장, 커밋 및 메일 발송을 생략합니다.", flush=True)
        return

    if ledger_updated:
        save_ledger(ledger)
    if details_updated:
        save_details(details)
    if rebuild_matrix:
        save_matrix(matrix)

    html_body = render_html(report, matrix, cfg)
    os.makedirs(os.path.dirname(REPORT_JSON), exist_ok=True)
    with open(REPORT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
    with open(REPORT_HTML, "w", encoding="utf-8") as f:
        f.write(html_body)
    print("[DONE] 리포트 저장 완료.", flush=True)

    # 대량 원문 백필(mode=details) 시 메일 스팸 방지 (SEND_MAIL=true 명시 시 발송)
    send_flag = os.environ.get("SEND_MAIL", "").lower().strip()
    if mode != "details" or send_flag == "true":
        send_naver_email(report, html_body)


if __name__ == "__main__":
    main()
