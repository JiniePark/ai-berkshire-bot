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
    fetch_financials_map,
)
from prob_engine.tracker import (
    load_ledger,
    load_history_state,
    save_ledger_and_state,
    append_new_events,
    update_mfe_mae,
    refresh_candidates_live,
)
from prob_engine.scorer import (
    SCHEMA_VERSION,
    build_probability_matrix,
    save_matrix,
    load_matrix,
    select_candidate_rows,
    finalize_targets,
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


def _fmt_pct(val, signed: bool = True) -> str:
    if val is None:
        return "-"
    return f"{val:+.1f}%" if signed else f"{val:.1f}%"


def _fmt_price(val) -> str:
    if val is None:
        return "-"
    return f"{int(round(val)):,}원"


def _badge(text: str, bg: str, color: str) -> str:
    return (
        f"<span style='display:inline-block;padding:1px 6px;border-radius:3px;"
        f"font-size:10px;font-weight:bold;background:{bg};color:{color};'>{html.escape(text)}</span>"
    )


def _fin_badge(grade: str) -> str:
    if grade == "우량":
        return _badge(grade, "#e6f4ea", "#137333")
    if grade.startswith("주의"):
        return _badge(grade, "#fce8e6", "#c5221f")
    if grade.startswith("금융업"):
        return _badge(grade, "#e8f0fe", "#1967d2")
    if grade == "보통":
        return _badge(grade, "#f1f3f4", "#3c4043")
    return _badge(grade or "미확인", "#fef7e0", "#b06000")


def _conf_badge(conf: str, n: int) -> str:
    if conf == "높음":
        return _badge(f"n={n} 높음", "#e6f4ea", "#137333")
    if conf == "보통":
        return _badge(f"n={n} 보통", "#fef7e0", "#b06000")
    return _badge(f"n={n} 표본부족⚠", "#fce8e6", "#c5221f")


def render_html(report: dict) -> str:
    mkt = report.get("market_snapshot") or {}
    meta = report.get("matrix_meta") or {}

    def _rows(items: list, is_upside: bool) -> str:
        if not items:
            return (
                "<tr><td colspan='6' style='border:1px solid #dadce0;padding:12px;"
                "text-align:center;color:#666;'>조건에 해당하는 최신 종목이 없습니다.</td></tr>"
            )
        out = []
        for x in items:
            code = html.escape(x["stock_code"])
            corp = html.escape(x["corp_name"])
            ev_dt = html.escape(x["event_date"])
            sig = html.escape(x["signal_type"])
            reg = html.escape(x["regime"])
            rep_nm = html.escape(x["report_nm"])
            links = x.get("links", {})
            n_main = html.escape(links.get("naver_main", ""))
            n_sise = html.escape(links.get("naver_sise", ""))
            n_frgn = html.escape(links.get("naver_frgn", ""))
            dart_u = html.escape(links.get("dart", ""))

            link_html = (
                f"<a href='{n_main}' target='_blank' style='color:#0b57d0;text-decoration:none;font-weight:bold;'>"
                f"{corp} ({code})</a>"
                f"<div style='margin-top:4px;font-size:10px;line-height:1.4;'>"
                f"<a href='{n_sise}' target='_blank' style='color:#555;text-decoration:underline;'>[시세]</a> · "
                f"<a href='{n_frgn}' target='_blank' style='color:#555;text-decoration:underline;'>[외인·기관]</a>"
                + (f" · <a href='{dart_u}' target='_blank' style='color:#137333;text-decoration:underline;'>[DART원문]</a>" if dart_u else "")
                + "</div>"
            )

            ev_html = (
                f"<div style='white-space:nowrap;'><b>{ev_dt}</b> "
                f"<span style='color:#666;'>({x['elapsed_days']}/{x['window_days']}일)</span></div>"
                f"<div style='margin:2px 0;'>{_badge(sig, '#edf2f7', '#1a365d')} "
                f"<span style='font-size:10px;color:#666;'>{reg}</span></div>"
                f"<div style='font-size:11px;color:#333;line-height:1.35;'>{rep_nm}</div>"
            )

            price_html = (
                f"<div style='white-space:nowrap;'>포착 {_fmt_price(x.get('t0_close'))}</div>"
                f"<div style='white-space:nowrap;'>현재 <b>{_fmt_price(x.get('curr_close'))}</b> "
                f"({_fmt_pct(x.get('curr_ret_pct'))})</div>"
                f"<div style='font-size:10px;color:#555;margin-top:3px;line-height:1.4;'>"
                f"당일 {_fmt_pct(x.get('t0_daily_gain_pct'))}<br>"
                f"직전20일 {_fmt_pct(x.get('pre_20d_ret_pct'))}<br>"
                f"거래량 {f'{x[\"vol_ratio_5d\"]:.1f}배' if x.get('vol_ratio_5d') is not None else '-'}"
                f"</div>"
            )

            fin = x.get("financials") or {}
            roe_lbl = "ROE(연환산)" if fin.get("roe_annualized") else "ROE"
            fin_html = (
                f"<div>{_fin_badge(fin.get('fin_grade','미확인'))}</div>"
                f"<div style='font-size:10px;color:#555;margin-top:3px;'>{html.escape(str(fin.get('basis','미확인')))}</div>"
                f"<div style='font-size:10px;color:#222;margin-top:2px;line-height:1.45;'>"
                f"매출 {f'{fin[\"revenue_eok\"]:,.0f}억' if fin.get('revenue_eok') is not None else '-'} "
                f"({html.escape(str(fin.get('rev_yoy_label','')) or '-')})<br>"
                f"OPM {_fmt_pct(fin.get('opm_pct'), False)} / YoY {html.escape(str(fin.get('op_yoy_label','')) or '-')}<br>"
                f"부채 {_fmt_pct(fin.get('debt_ratio_pct'), False)} / {roe_lbl} {_fmt_pct(fin.get('roe_pct'), False)}"
                f"</div>"
            )

            bu = x.get("base_up_probs") or {}
            bd = x.get("base_down_probs") or {}
            ft = x.get("first_touch_20") or {}
            er = x.get("end_ret") or {}
            if ft.get("n", 0) > 0 and ft.get("up_pct") is not None:
                ft_line = (
                    f"선도달(±20%): <b style='color:#0b57d0;'>상승 {ft['up_pct']*100:.0f}%</b> / "
                    f"<b style='color:#c5221f;'>하락 {ft['down_pct']*100:.0f}%</b> / "
                    f"미도달 {ft['none_pct']*100:.0f}%"
                )
            else:
                ft_line = "선도달(±20%): <span style='color:#888;'>미집계(retrack 필요)</span>"

            if er.get("n", 0) > 0 and er.get("mean_pct") is not None:
                er_line = (
                    f"만료종가: 평균 {_fmt_pct(er['mean_pct'])} / 중앙 {_fmt_pct(er['median_pct'])} "
                    f"/ 승률 {er['win_rate_pct']:.0f}%"
                    + (f" / 실현손익비 {er['realized_rr']}" if er.get("realized_rr") is not None else "")
                )
            else:
                er_line = "만료종가: <span style='color:#888;'>미집계(retrack 필요)</span>"

            prob_html = (
                f"<div style='margin-bottom:3px;'>{_conf_badge(x.get('confidence',''), x.get('sample_n',0))}</div>"
                f"<div style='font-size:12px;line-height:1.4;'>"
                f"<b>보정</b> "
                f"<span style='color:#0b57d0;white-space:nowrap;'>+20%:<b>{x['adj_up20']*100:.0f}%</b>({x['delta_up20_pp']:+.0f}p)</span> / "
                f"<span style='color:#c5221f;white-space:nowrap;'>-20%:<b>{x['adj_dn20']*100:.0f}%</b>({x['delta_dn20_pp']:+.0f}p)</span>"
                f"</div>"
                f"<div style='font-size:10px;color:#555;margin-top:2px;line-height:1.4;'>"
                f"기본확률(MFE): +20%:{bu.get('+20%',0)*100:.0f}% / +30%:{bu.get('+30%',0)*100:.0f}% / +50%:{bu.get('+50%',0)*100:.0f}%<br>"
                f"기본확률(MAE): -20%:{bd.get('-20%',0)*100:.0f}% / -30%:{bd.get('-30%',0)*100:.0f}% / -50%:{bd.get('-50%',0)*100:.0f}%<br>"
                f"{ft_line}<br>{er_line}<br>"
                f"확률비(보정+20%/-20%): <b>{x.get('adj_prob_rr',0)}</b>"
                f"</div>"
            )

            reasons_html = "<br>".join(
                f"• {html.escape(r)}" for r in (x.get("prob_reasons") or ["보정 항목 없음"])
            )
            reasons_html = f"<div style='font-size:10px;color:#333;line-height:1.45;'>{reasons_html}</div>"

            out.append(
                f"<tr style='vertical-align:top;'>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{link_html}</td>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{ev_html}</td>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{price_html}</td>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{fin_html}</td>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{prob_html}</td>"
                f"<td style='border:1px solid #dadce0;padding:8px;'>{reasons_html}</td>"
                f"</tr>"
            )
        return "\n".join(out)

    # 대표 과거 사례 테이블 (각 버킷별 최근 마감 사례 3건)
    case_rows = []
    for bk, info in sorted((report.get("bucket_evidence") or {}).items()):
        for c in info.get("sample_cases") or []:
            c_url = f"https://finance.naver.com/item/main.naver?code={html.escape(c['stock_code'])}"
            d_url = f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={html.escape(c['rcept_no'])}"
            ft_txt = c.get("first_touch_20") or "미집계"
            case_rows.append(
                f"<tr>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;white-space:nowrap;'>{html.escape(bk)} (n={info['n']})</td>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;white-space:nowrap;'>{html.escape(c['event_date'])}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;white-space:nowrap;'>"
                f"<a href='{c_url}' target='_blank' style='color:#0b57d0;text-decoration:none;'>{html.escape(c['corp_name'])}</a></td>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;'>"
                f"<a href='{d_url}' target='_blank' style='color:#333;text-decoration:underline;'>{html.escape(c['report_nm'])}</a></td>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;white-space:nowrap;'>"
                f"MFE {_fmt_pct(c.get('mfe_pct'))} / MAE {_fmt_pct(c.get('mae_pct'))}</td>"
                f"<td style='border:1px solid #e0e0e0;padding:5px;white-space:nowrap;'>"
                f"만료 {_fmt_pct(c.get('end_ret_pct'))} ({html.escape(ft_txt)})</td>"
                f"</tr>"
            )
    case_table_html = ""
    if case_rows:
        case_table_html = (
            "<h3 style='margin:22px 0 8px;padding:6px 10px;background:#455a64;color:#fff;border-radius:4px;font-size:13px;'>"
            "확률 산출 근거: 주요 버킷별 실제 과거 마감(CLOSED) 대표 사례</h3>"
            "<table style='border-collapse:collapse;width:100%;font-size:11px;'>"
            "<tr style='background:#f4f6f8;'>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>버킷</th>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>포착일</th>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>종목(네이버)</th>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>공시제목(DART)</th>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>장중 최고/최저</th>"
            "<th style='border:1px solid #e0e0e0;padding:5px;text-align:left;'>만료수익(선도달)</th></tr>"
            + "\n".join(case_rows)
            + "</table>"
        )

    th = "style='border:1px solid #dadce0;padding:7px;background:#f4f6f8;text-align:left;font-size:11px;'"
    mkt_line = (
        f"국면 <b>{html.escape(str(mkt.get('regime','NEUTRAL')))}</b> "
        f"(기준일 {html.escape(str(mkt.get('date','-')))} | KOSPI {mkt.get('kospi_close','-')} | "
        f"MA20 {mkt.get('ma20','-')} / MA60 {mkt.get('ma60','-')} | 이격도 {_fmt_pct(mkt.get('gap_pct'))}, 기준 ±1.5%)"
        if mkt else "KOSPI 시황 데이터 미수집 (NEUTRAL 기본값)"
    )
    stale_warn = (
        "<div style='margin:8px 0;padding:8px 10px;background:#fef7e0;border:1px solid #fbbc04;border-radius:4px;font-size:12px;color:#7a4f01;'>"
        "<b>주의:</b> 최근 신선도 기준(20거래일) 내 신규 공시가 없어 최신 포착일 순으로 대체 노출했습니다. "
        "일간(daily) 또는 백필(backfill) 실행 여부를 확인하세요.</div>"
        if report.get("used_stale_fallback") else ""
    )

    return f"""<!DOCTYPE html>
<html lang="ko"><head><meta charset="utf-8"><title>Prob Tracker v2 Report</title></head>
<body style="font-family:'Malgun Gothic',Arial,sans-serif;max-width:1160px;margin:0 auto;padding:16px;color:#222;">
  <h2 style="color:#0f2747;border-bottom:2px solid #0f2747;padding-bottom:8px;margin-bottom:10px;">
    AI Berkshire Prob Tracker v2 리포트 ({report['generated_at']} / 모드: {report['mode']})
  </h2>
  <div style="background:#f8fafc;border:1px solid #cbd5e1;border-radius:4px;padding:10px 12px;font-size:12px;line-height:1.6;margin-bottom:12px;">
    <div><b>① 시황 판단 근거:</b> {mkt_line}</div>
    <div><b>② 원장 정화 내역:</b>
      전체 <b>{report['total_events']:,}건</b> |
      원본 CLOSED <b>{meta.get('raw_closed',0):,}건</b> →
      <b>정화 학습 CLOSED {meta.get('clean_closed',0):,}건</b>
      (제외: 정정 {meta.get('dropped_correction',0):,} / 키워드불일치 {meta.get('dropped_keyword',0):,} /
      당일중복 {meta.get('dropped_dedup',0):,} / 가격누락 {meta.get('dropped_invalid_price',0):,}) |
      선도달 집계완료 <b>{meta.get('ft_covered_closed',0):,}건</b>
    </div>
    <div><b>③ 활성 중복정리:</b>
      정화 ACTIVE(종목당 최신 1건) <b>{report.get('active_clean_count',0):,}종목</b>
      (동일종목 구형 중복 {report.get('dedup_dropped_count',0):,}건 제외)
    </div>
  </div>
  {stale_warn}

  <h3 style="margin:18px 0 8px;padding:7px 12px;background:#1a73e8;color:#fff;border-radius:4px;font-size:14px;">
    상승 확률 타겟 TOP ({len(report['upside_targets'])}종목) — 종목명 클릭 시 네이버 금융 종합정보 연결
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:11px;margin-bottom:20px;">
    <tr>
      <th {th}>종목 / 바로가기</th>
      <th {th}>포착일(경과) / 공시 근거</th>
      <th {th}>가격·수급 위치</th>
      <th {th}>OpenDART 재무 건전성</th>
      <th {th}>보정·기본 확률 / 선도달·만료</th>
      <th {th}>항목별 보정 근거</th>
    </tr>
    {_rows(report['upside_targets'], True)}
  </table>

  <h3 style="margin:18px 0 8px;padding:7px 12px;background:#c5221f;color:#fff;border-radius:4px;font-size:14px;">
    하락·리스크 경보 TOP ({len(report['downside_alerts'])}종목) — 종목명 클릭 시 네이버 금융 종합정보 연결
  </h3>
  <table style="border-collapse:collapse;width:100%;font-size:11px;margin-bottom:16px;">
    <tr>
      <th {th}>종목 / 바로가기</th>
      <th {th}>포착일(경과) / 공시 근거</th>
      <th {th}>가격·수급 위치</th>
      <th {th}>OpenDART 재무 건전성</th>
      <th {th}>보정·기본 확률 / 선도달·만료</th>
      <th {th}>항목별 보정 근거</th>
    </tr>
    {_rows(report['downside_alerts'], False)}
  </table>

  {case_table_html}

  <div style="margin-top:20px;padding:10px 12px;background:#f8f9fa;border:1px solid #e0e0e0;border-radius:4px;font-size:11px;color:#555;line-height:1.55;">
    <b>방법론 및 한계 고지</b><br>
    • <b>기본확률(MFE/MAE):</b> 과거 정화 CLOSED 표본의 60거래일 장중 최고·최저 도달률(베이지안 스무딩 m=10 적용). 방향성은 <b>선도달(±20%)</b>과 <b>만료종가 수익률</b>을 함께 확인하세요.<br>
    • <b>보정확률:</b> 기본확률에 config.json의 규칙 기반(Rule-based Heuristic) 가중치(재무등급·YoY·직전20일·당일급등·거래량·악재이력, 합산 -18%p~+15%p 캡)를 가감한 참고치이며 통계 회귀 예측치가 아닙니다.<br>
    • <b>미반영 영역:</b> 공시 본문 수치(배당수익률·희석률·계약 비중), 경쟁사·산업 멀티플, 외국인·기관 일별 수급, 금리·환율은 자동 반영되지 않으므로 링크된 네이버 금융 및 DART 원문에서 최종 확인 후 판단하세요.
  </div>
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
        f"[Prob Tracker v2 | {report['mode']}] {report['generated_at']} ({now_kst} KST) "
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
    retrack_closed = os.environ.get("RETRACK_CLOSED", "false").lower() == "true"
    reset_ledger = os.environ.get("RESET_LEDGER", "false").lower() == "true"
    today = datetime.now(KST).strftime("%Y-%m-%d")
    env_start = os.environ.get("START_DATE", "").strip()
    env_end = os.environ.get("END_DATE", "").strip()
    end_dt = env_end or today

    print(
        f"[INFO] Prob Engine v2 실행 | mode={mode} | dry_run={dry_run} | "
        f"retrack_closed={retrack_closed} | reset_ledger={reset_ledger} | end_date={end_dt}",
        flush=True,
    )

    if reset_ledger:
        import pandas as pd
        from prob_engine.tracker import LEDGER_COLUMNS
        print("[INFO] RESET_LEDGER=true: 기존 원장 및 상태 캐시를 초기화합니다.", flush=True)
        ledger = pd.DataFrame(columns=LEDGER_COLUMNS)
        state = {}
    else:
        ledger = load_ledger()
        state = load_history_state()

    # 시황 근거 스냅샷 (모든 모드에서 최신 KOSPI/MA20/MA60/이격도 조회)
    if mode in ("backfill", "daily"):
        api_key = get_dart_api_key(required=True)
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
        ledger = update_mfe_mae(
            ledger, fetch_ohlcv, end_dt,
            include_closed=retrack_closed,
            only_missing_ft=retrack_closed,
        )
    else:
        api_key = get_dart_api_key(required=False)
        mkt_start = (datetime.now(KST) - timedelta(days=10)).strftime("%Y-%m-%d")
        regime_df = fetch_market_regime(mkt_start, end_dt, cfg)
        if retrack_closed:
            ledger = update_mfe_mae(
                ledger, fetch_ohlcv, end_dt,
                include_closed=True,
                only_missing_ft=True,
            )

    market_snapshot = regime_df.iloc[-1].to_dict() if not regime_df.empty else {}

    # 확률표 갱신 (스키마 버전이 구버전이어도 자동 재빌드)
    need_rebuild = (
        mode in ("backfill", "weekly", "monthly")
        or not os.path.exists("data/prob_ledger/probability_matrix.json")
        or retrack_closed
    )
    if not need_rebuild:
        matrix = load_matrix()
        if matrix.get("meta", {}).get("schema_version", 0) < SCHEMA_VERSION:
            need_rebuild = True
    if need_rebuild:
        matrix = build_probability_matrix(ledger, cfg)
    else:
        matrix = load_matrix()

    # 1차 후보 선정 (정화·중복제거·최신순)
    pools = select_candidate_rows(ledger, matrix, cfg, end_dt)
    all_candidates = pools["upside_pool"] + pools["downside_pool"]

    # 최종 후보에 대해서만 실시간 시세·거래량 + OpenDART 재무제표 보강
    live_map = refresh_candidates_live(all_candidates, fetch_ohlcv, end_dt) if all_candidates else {}
    code_name_pairs = [(c["stock_code"], c["corp_name"]) for c in all_candidates]
    fin_map = fetch_financials_map(api_key, code_name_pairs, end_dt, cfg) if all_candidates else {}

    targets = finalize_targets(pools, matrix, live_map, fin_map, cfg)

    # 리포트에 등장한 버킷들의 대표 과거 사례만 정리
    used_buckets = {
        x["bucket_key"]
        for x in (targets["upside_targets"] + targets["downside_alerts"])
        if x.get("bucket_key")
    }
    bucket_evidence = {}
    for bk in sorted(used_buckets):
        entry = matrix.get("by_bucket", {}).get(bk) or matrix.get("by_signal", {}).get(bk.split("|")[0])
        if entry:
            bucket_evidence[bk] = {
                "n": entry.get("n", 0),
                "sample_cases": entry.get("sample_cases", []),
            }

    report = {
        "schema_version": SCHEMA_VERSION,
        "generated_at": end_dt,
        "mode": mode,
        "market_snapshot": market_snapshot,
        "matrix_meta": matrix.get("meta", {}),
        "total_events": int(len(ledger)),
        "closed_samples": int((ledger["status"] == "CLOSED").sum()) if not ledger.empty else 0,
        "active_samples": int((ledger["status"] == "ACTIVE").sum()) if not ledger.empty else 0,
        "active_clean_count": targets["active_clean_count"],
        "dedup_dropped_count": targets["dedup_dropped_count"],
        "used_stale_fallback": targets["used_stale_fallback"],
        "upside_targets": targets["upside_targets"],
        "downside_alerts": targets["downside_alerts"],
        "bucket_evidence": bucket_evidence,
    }

    elapsed = time.time() - t0
    print(
        f"[SUMMARY] 전체={report['total_events']} | 정화CLOSED={report['matrix_meta'].get('clean_closed',0)} | "
        f"상승타겟={len(report['upside_targets'])} | 하락경보={len(report['downside_alerts'])} | "
        f"소요={elapsed:.1f}초",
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
    print("[DONE] 원장 및 근거 보강 타겟팅 리포트 저장 완료.", flush=True)

    send_naver_email(report, html_body)


if __name__ == "__main__":
    main()
