import html
import json
import os
import re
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

COLOR_RED = "#c5221f"
COLOR_BLUE = "#1a73e8"
COLOR_GREEN = "#00897b"
COLOR_PURPLE = "#5e35b1"
COLOR_BLACK = "#1f2328"

SIGNAL_KO_MAP = {
    "DIVIDEND": "배당 확대·특별배당 등 주주환원 공시",
    "BUYBACK_BURN": "자사주 매입·소각 공시",
    "CAPEX": "설비투자·증설 등 자본적 지출 공시",
    "ACTIVIST_5PCT": "행동주의·외부 투자자 5% 이상 지분 변동 공시",
    "ORDER_WIN": "신규 수주·공급계약 체결 공시",
    "DILUTION_RISK": "유상증자·CB/BW 등 주식가치 희석 우려 공시",
    "GOVERNANCE_RISK": "지배구조·경영권·내부통제 리스크 공시",
}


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
        return "N/A"
    try:
        fval = float(val)
    except (TypeError, ValueError):
        return "N/A"
    if fval != fval:
        return "N/A"
    if abs(fval) < 0.05:
        return "0.0%"
    return f"{fval:+.1f}%"


def _naver_finance_url(stock_code: str) -> str:
    code = "".join(ch for ch in str(stock_code or "") if ch.isalnum())
    return f"https://finance.naver.com/item/main.naver?code={code}" if code else "https://finance.naver.com/"


def _dart_link(item: dict) -> tuple[str, str]:
    raw_rcp = str(item.get("rcept_no") or item.get("rcp_no") or "").strip()
    digits_rcp = "".join(ch for ch in raw_rcp if ch.isdigit())
    if re.fullmatch(r"\d{14}", digits_rcp):
        return f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={digits_rcp}", "DART 원문"
    corp_name = str(item.get("corp_name") or item.get("stock_code") or "").strip()
    return (
        f"https://dart.fss.or.kr/dsab007/main.do?option=corp&textCrpNm={html.escape(corp_name)}",
        "DART 검색",
    )


def _signal_conclusion(rr: float, p_u20: float, p_d20: float, n: int, min_n: int) -> tuple[str, str]:
    if n < min_n:
        return COLOR_PURPLE, f"보라(주의): 표본 부족({min_n}건 미만) — 원문·details 보강 후 판단"
    if rr >= 1.20 and p_u20 >= p_d20:
        return COLOR_GREEN, "녹색(우위): 하방 대비 상대 우위 — 코어/선별 편입 검토"
    if rr >= 1.00:
        return COLOR_BLUE, "파랑(중립상방): 균형~상방 후보 — 촉매·수급 확인 후 분할 접근"
    if p_d20 >= 70 or rr < 0.60:
        return COLOR_RED, "빨강(경보): 고낙폭·하방 우세 — 신규 진입 보류·리스크 관리"
    return COLOR_BLACK, "검정(관망): 변동성 확대 구간 — 손절/익절 기준 엄수"


def _target_conclusion(x: dict, mode_kind: str, min_n: int) -> tuple[str, str]:
    n = int(x.get("sample_n", 0) or 0)
    rr = float(x.get("rr_ratio", 0.0) or 0.0)
    reliable = bool(x.get("reliable", n >= min_n))
    if not reliable:
        return COLOR_PURPLE, "보라(확인): 표본 부족 — 원문·재무 재검증"
    if mode_kind == "upside":
        if rr >= 1.20:
            return COLOR_GREEN, "녹색(적극관찰): 손익비 우위 — 장중 수급·체결 확인"
        return COLOR_BLUE, "파랑(상방후보): 반등 노림 — 분할·손절선 병행"
    if mode_kind == "watch":
        return COLOR_PURPLE, "보라(관찰): 기준 근접·보조 후보 — 촉매·거래대금 확인"
    sig = str(x.get("signal_type", "")).strip()
    if sig == "GOVERNANCE_RISK" or rr < 0.65:
        return COLOR_RED, "빨강(회피/헤지): 악재·하방 압력 — 진입 금지·비중 축소"
    return COLOR_BLACK, "검정(경계): 변동성 주의 — 익일 시가 반응 확인"


def render_html(report: dict, matrix: dict, cfg: dict) -> str:
    min_n = int(cfg.get("min_sample_alert", 15))
    td = f"style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLACK};vertical-align:top;'"
    td_nw = f"style='border:1px solid #d0d7de;padding:6px;color:{COLOR_BLACK};white-space:nowrap;vertical-align:top;'"
    th = f"style='border:1px solid #d0d7de;padding:6px;background:#f4f6f8;color:{COLOR_BLACK};text-align:left;white-space:nowrap;'"

    by_sig = matrix.get("by_signal", {})
    rr_list = []
    if by_sig:
        sig_rows = []
        for sig, st in sorted(by_sig.items(), key=lambda kv: kv[1].get("rr_ratio", 0), reverse=True):
            n = int(st.get("n", 0))
            mark = "" if n >= min_n else " (소표본)"
            up_map = st.get("up_probs") or st.get("up") or {}
            dn_map = st.get("down_probs") or st.get("down") or {}
            p_u20 = float(up_map.get("+20%", 0.0)) * 100
            p_d20 = float(dn_map.get("-20%", 0.0)) * 100
            rr = float(st.get("rr_ratio", 0.0))
            rr_list.append(rr)
            avg_mfe = float(st.get("avg_mfe_pct", st.get("avg_mfe", 0.0)))
            avg_mae = float(st.get("avg_mae_pct", st.get("avg_mae", 0.0)))
            sig_ko = SIGNAL_KO_MAP.get(sig, "기타 공시 유형")
            c_color, c_text = _signal_conclusion(rr, p_u20, p_d20, n, min_n)
            sig_rows.append(
                f"<tr>"
                f"<td {td}><b>{html.escape(sig)}</b><br><span style='font-size:11px;color:#57606a;'>{html.escape(sig_ko)}</span></td>"
                f"<td {td_nw}>{n:,}{mark}</td>"
                f"<td {td_nw} style='color:{COLOR_BLUE};font-weight:bold;'>{p_u20:.0f}%</td>"
                f"<td {td_nw} style='color:{COLOR_RED};font-weight:bold;'>{p_d20:.0f}%</td>"
                f"<td {td_nw}>{_fmt_pct(avg_mfe)} / {_fmt_pct(avg_mae)}</td>"
                f"<td {td_nw} style='color:{c_color};font-weight:bold;'>{rr:.2f}</td>"
                f"<td {td} style='color:{c_color};font-weight:bold;font-size:11px;'>{html.escape(c_text)}</td>"
                f"</tr>"
            )
        sig_table_body = "\n".join(sig_rows)
        sig_conclusion = (
            f"최고 손익비 {max(rr_list):.2f} ~ 최저 {min(rr_list):.2f}. 1.20 이상 주주환원·자사주 계열 위주로 관찰하고, "
            f"빨강·보라 계열은 신규 진입보다 원문·희석·지배구조 리스크를 우선 점검하세요."
        )
    else:
        sig_table_body = f"<tr><td colspan='7' {td}>CLOSED 표본 없음 (백필 후 자동 생성)</td></tr>"
        sig_conclusion = "완료(CLOSED) 표본 축적 전이므로 백필·주간 집계 완료 후 지표 해석을 적용하세요."

    def _target_rows(items: list, mode_kind: str) -> str:
        if not items:
            days = cfg.get("max_signal_age_days", 14)
            return f"<tr><td colspan='9' {td}>최근 {days}일 내 해당 조건(신뢰표본 {min_n}건 이상) 종목 없음</td></tr>"
        out = []
        for x in items:
            u = x.get("up_probs") or {}
            d = x.get("down_probs") or {}
            n = int(x.get("sample_n", 0) or 0)
            n_mark = "" if x.get("reliable", n >= min_n) else " (소표본)"
            sig_label = html.escape(str(x.get("signal_type", "")))
            if mode_kind == "downside" and x.get("reason"):
                sig_label = f"[{html.escape(str(x.get('reason', '')))}] {sig_label}"
            corp = html.escape(str(x.get("corp_name", "")))
            code = html.escape(str(x.get("stock_code", "")))
            ev_dt = html.escape(str(x.get("event_date", "")))
            reg = html.escape(str(x.get("regime", "")))
            up_str = f"{float(u.get('+20%', 0) or 0)*100:.0f}% / {float(u.get('+30%', 0) or 0)*100:.0f}%"
            dn_str = f"{float(d.get('-20%', 0) or 0)*100:.0f}% / {float(d.get('-30%', 0) or 0)*100:.0f}%"
            ret_str = f"{_fmt_pct(x.get('cur_ret_pct'))} / {_fmt_pct(x.get('t0_daily_gain_pct'))}"
            c_color, c_text = _target_conclusion(x, mode_kind=mode_kind, min_n=min_n)

            naver_url = _naver_finance_url(code)
            dart_url, dart_label = _dart_link(x)
            links_html = (
                f"<a href='{naver_url}' style='color:{COLOR_BLUE};text-decoration:none;font-weight:bold;'>네이버금융</a>"
                f" | <a href='{dart_url}' style='color:{COLOR_BLACK};text-decoration:none;'>{dart_label}</a>"
            )
            out.append(
                f"<tr>"
                f"<td {td_nw}>{ev_dt}</td>"
                f"<td {td}><b>{corp}</b> ({code})<br><span style='font-size:11px;'>{links_html}</span></td>"
                f"<td {td}>{sig_label}</td>"
                f"<td {td_nw}>{reg} (n={n}{n_mark})</td>"
                f"<td {td_nw}>{ret_str}</td>"
                f"<td {td_nw} style='color:{COLOR_BLUE};font-weight:bold;'>{up_str}</td>"
                f"<td {td_nw} style='color:{COLOR_RED};font-weight:bold;'>{dn_str}</td>"
                f"<td {td_nw} style='color:{c_color};text-align:center;font-weight:bold;'>{float(x.get('rr_ratio', 0) or 0):.2f}</td>"
                f"<td {td} style='color:{c_color};font-size:11px;font-weight:bold;'>{html.escape(c_text)}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    upside_items = report.get("upside_targets", [])
    watch_items = report.get("watch_targets", [])
    downside_items = report.get("downside_alerts", [])

    upside_body = _target_rows(upside_items, "upside")
    watch_body = _target_rows(watch_items, "watch")
    downside_body = _target_rows(downside_items, "downside")

    if upside_items:
        upside_conclusion = f"신뢰표본 상승 후보 {len(upside_items)}건 포착 — 최신 포착일·손익비 상위 종목 위주로 확인하세요."
    elif watch_items:
        upside_conclusion = f"신뢰표본 상승 후보 0건 — 완화 관찰 후보 {len(watch_items)}건을 아래 표에 분리했습니다."
    else:
        upside_conclusion = "상승 후보 0건 — 기준 미충족 구간이므로 현금 비중 유지 및 다음 거래일 촉매 대기를 권장합니다."

    downside_conclusion = (
        f"하락·악재 경보 {len(downside_items)}건 — 보유 종목 포함 여부를 대조하고, 희석·지배구조 공시는 원문 확인 전까지 보수적으로 대응하세요."
        if downside_items
        else "해당 기간 내 경보 조건 해당 종목이 없습니다."
    )

    header_cols = (
        f"<th {th}>포착일</th><th {th}>종목/링크</th><th {th}>유형</th><th {th}>시황(표본)</th>"
        f"<th {th}>현재/T0</th><th {th}>+20/+30%</th><th {th}>-20/-30%</th><th {th}>손익비</th><th {th}>결론</th>"
    )

    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:1080px;margin:0 auto;padding:16px;color:{COLOR_BLACK};">
  <h2 style="color:{COLOR_BLACK};border-bottom:2px solid {COLOR_BLACK};padding-bottom:6px;margin-bottom:8px;">
    Prob Tracker 리포트 ({html.escape(str(report['generated_at']))} | {html.escape(str(report['mode']))})
  </h2>
  <p style="font-size:13px;color:{COLOR_BLACK};margin-top:0;">
    누적: <b>{report['total_events']:,}건</b> |
    완료(CLOSED): <b>{report['closed_samples']:,}건</b> |
    진행(ACTIVE): <b>{report['active_samples']:,}건</b> |
    포착 기준: <b>{html.escape(str(report['cutoff_date']))} 이후</b>
  </p>

  <div style="background:#f8f9fa;border:1px solid #d0d7de;border-radius:6px;padding:10px 12px;margin-bottom:14px;font-size:12px;line-height:1.5;">
    <b>5색 분류·지표 기준</b> ·
    <span style="color:{COLOR_RED};font-weight:bold;">■ 빨강</span>: 하락·악재 경보/고낙폭 |
    <span style="color:{COLOR_BLUE};font-weight:bold;">■ 파랑</span>: 상승 타겟/상방 확률 |
    <span style="color:{COLOR_GREEN};font-weight:bold;">■ 녹색</span>: 손익비 우위/방어력 |
    <span style="color:{COLOR_PURPLE};font-weight:bold;">■ 보라</span>: 표본 부족·관찰 후보 |
    <span style="color:{COLOR_BLACK};font-weight:bold;">■ 검정</span>: 기준선·관망·팩트<br>
    <b>손익비(P+20/P-20) 정의:</b> 60거래일 만료 표본 기준 +20% 상승 도달 확률과 -20% 하락 도달 확률의 상대 비율(1.00 이상 우위, 1.00 미만 하방 압력). 표2·2-B·3의 n·손익비는 국면 버킷(n&lt;{min_n} 시 유형 전체) 기준입니다.
  </div>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:{COLOR_BLACK};color:#fff;border-radius:4px;font-size:13px;">
    1. 시그널 유형별 누적 성과 요약 (60거래일 만료 표본)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:6px;">
    <tr>
      <th {th}>시그널 유형 (한국어 풀이)</th><th {th}>표본(n)</th><th {th}>P(+20%)</th>
      <th {th}>P(-20%)</th><th {th}>평균 MFE/MAE</th><th {th}>손익비(P+20/P-20)</th><th {th}>분석 결론</th>
    </tr>
    {sig_table_body}
  </table>
  <p style="font-size:12px;color:{COLOR_GREEN};font-weight:bold;margin:0 0 18px;">[표1 의사결정 지표] {html.escape(sig_conclusion)}</p>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:{COLOR_BLUE};color:#fff;border-radius:4px;font-size:13px;">
    2. 최근 상승 확률 타겟 TOP ({len(upside_items)}건 · 신뢰표본 n&ge;{min_n})
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:6px;">
    <tr>{header_cols}</tr>
    {upside_body}
  </table>
  <p style="font-size:12px;color:{COLOR_BLUE};font-weight:bold;margin:0 0 18px;">[표2 의사결정 지표] {html.escape(upside_conclusion)}</p>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:{COLOR_PURPLE};color:#fff;border-radius:4px;font-size:13px;">
    2-B. 완화 관찰 후보 (Watchlist Soft-Pass · {len(watch_items)}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:18px;">
    <tr>{header_cols}</tr>
    {watch_body}
  </table>

  <h3 style="margin:18px 0 6px;padding:6px 10px;background:{COLOR_RED};color:#fff;border-radius:4px;font-size:13px;">
    3. 최근 하락·악재 경보 TOP ({len(downside_items)}건)
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:12px;margin-bottom:6px;">
    <tr>{header_cols}</tr>
    {downside_body}
  </table>
  <p style="font-size:12px;color:{COLOR_RED};font-weight:bold;margin:0 0 14px;">[표3 의사결정 지표] {html.escape(downside_conclusion)}</p>

  <p style="font-size:11px;color:{COLOR_PURPLE};">
    (소표본) 표기는 n &lt; {min_n}을 의미합니다. N/A는 원장 미산출 지표이며, DART 원문은 14자리 접수번호 보유 시 직접 연결됩니다.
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
        f"상승 {len(report.get('upside_targets', []))}건 / 관찰 {len(report.get('watch_targets', []))}건 / "
        f"경보 {len(report.get('downside_alerts', []))}건"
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

    if mode in ("backfill", "daily", "details"):
        api_key = get_dart_api_key()
        if env_start:
            start_dt = env_start
        elif dry_run or mode == "daily":
            start_dt = (datetime.now(KST) - timedelta(days=5)).strftime("%Y-%m-%d")
        else:
            start_dt = cfg["backfill_start_date"]

        if start_dt > end_dt:
            raise ValueError(f"start_date({start_dt})가 end_date({end_dt})보다 늦습니다.")

        if mode != "details":
            print(f"[INFO] 공시·시황 수집 구간: {start_dt} ~ {end_dt}", flush=True)
            disc_df = fetch_disclosures(api_key, start_dt, end_dt, cfg)
            regime_df = fetch_market_regime(start_dt, end_dt, cfg)
            ledger = append_new_events(ledger, disc_df, regime_df, cfg)
            ledger = update_mfe_mae(ledger, fetch_ohlcv, end_dt)
            ledger_updated = True
        else:
            print("[INFO] details 모드: 기존 원장 기준 리포트/링크 보강 실행", flush=True)

    rebuild_matrix = mode in ("backfill", "weekly", "monthly") or not os.path.exists(MATRIX_PATH)
    matrix = build_probability_matrix(ledger, cfg) if rebuild_matrix else load_matrix()

    cutoff_days = int(cfg.get("max_signal_age_days", 14))
    cutoff_date = (datetime.strptime(end_dt, "%Y-%m-%d") - timedelta(days=cutoff_days)).strftime("%Y-%m-%d")
    apply_cutoff = os.environ.get("APPLY_CUTOFF", "true").lower() == "true"

    targets = score_active_targets(
        ledger,
        matrix,
        cfg,
        as_of_date=end_dt,
        min_event_date=cutoff_date if apply_cutoff else None,
    )

    report = {
        "generated_at": end_dt,
        "mode": mode,
        "cutoff_date": cutoff_date,
        "total_events": int(len(ledger)),
        "closed_samples": int((ledger["status"] == "CLOSED").sum()) if not ledger.empty else 0,
        "active_samples": int((ledger["status"] == "ACTIVE").sum()) if not ledger.empty else 0,
        "upside_targets": targets.get("upside_targets", []),
        "watch_targets": targets.get("watch_targets", []),
        "downside_alerts": targets.get("downside_alerts", []),
    }

    elapsed = time.time() - t0
    print(
        f"[SUMMARY] 전체={report['total_events']} | CLOSED={report['closed_samples']} | "
        f"ACTIVE={report['active_samples']} | 상승={len(report['upside_targets'])} | "
        f"관찰={len(report['watch_targets'])} | 경보={len(report['downside_alerts'])} | 소요={elapsed:.1f}초",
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

    send_mail_env = os.environ.get("SEND_MAIL", "").strip().lower()
    if mode == "details" and send_mail_env == "false":
        print("[INFO] details 모드 SEND_MAIL=false 설정으로 메일 발송을 생략합니다.", flush=True)
        return

    send_naver_email(report, html_body)


if __name__ == "__main__":
    main()
