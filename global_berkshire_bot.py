import csv
import html
import io
import json
import math
import os
import re
import smtplib
import time
import zipfile
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText

import requests
import yfinance as yf
from google import genai
from google.genai import types
from googleapiclient.discovery import build

# ==============================================================================
# 1. 환경변수 및 기본 설정
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()

DART_API_BASE  = "https://opendart.fss.or.kr/api"
NAVER_M_BASE   = "https://m.stock.naver.com/api/stock"
REPORT_DIR     = "reports"

SEC_HEADERS = {
    "User-Agent": "AIBerkshireAudit pakjuny@naver.com",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/atom+xml,application/json,text/xml;q=0.9,*/*;q=0.8",
}

KST        = timezone(timedelta(hours=9))
NOW_DT     = datetime.now(KST)
NOW_KST    = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR  = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR     = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR    = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR    = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

session = requests.Session()

# ==============================================================================
# 2. 유니버스 및 거시지표·ETF·8개국 30업종 정의
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "group": "코어 보유", "weight_band": "28.8% (목표 25~29%)", "track": "자산가치+자사주소각잠재", "yf_ticker": "016590.KS"},
    "111710": {"name": "남화산업",   "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "무차입순현금+고배당",   "yf_ticker": "111710.KQ"},
    "028100": {"name": "동아지질",   "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "수주잔고+주주환원",     "yf_ticker": "028100.KS"},
    "007700": {"name": "F&F홀딩스",  "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "극저PBR+자회사소각",    "yf_ticker": "007700.KS"},
    "078000": {"name": "텔코웨어",   "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "고ROE+배당성장",        "yf_ticker": "078000.KS"},
    "036560": {"name": "KZ정밀",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "자산안전마진+고배당",   "yf_ticker": "036560.KQ"},
    "015360": {"name": "INVENI",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "지주밸류업+고배당",     "yf_ticker": "015360.KS"},
    "036530": {"name": "SNT홀딩스",  "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "자사주신탁해지+고배당", "yf_ticker": "036530.KS"},
}

FRED_MACRO_SERIES = [
    {"id": "BAMLH0A0HYM2",   "name": "미국 하이일드 채권 스프레드 (OAS)", "unit": "%p"},
    {"id": "BAMLH0A0HYM2EY", "name": "미국 하이일드 채권 실효수익률",     "unit": "%"},
    {"id": "VIXCLS",         "name": "CBOE VIX 변동성(공포) 지수",       "unit": "pt"},
    {"id": "T10Y2Y",         "name": "미국 장단기 금리차 (10Y-2Y)",       "unit": "%p"},
    {"id": "DGS10",          "name": "미국 국채 10년물 명목금리",         "unit": "%"},
    {"id": "DFII10",         "name": "미국 10년물 실질금리 (TIPS)",      "unit": "%"},
    {"id": "NFCI",           "name": "시카고연준 금융상황 / 채권변동성(MOVE)", "unit": "pt"},
]


def _fetch_fred_csv_series(series_id):
    """FRED 공식 CSV 시도 (차단 시 빈 리스트 반환)"""
    url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        "Accept": "text/csv,text/plain,*/*",
        "Referer": f"https://fred.stlouisfed.org/series/{series_id}",
    }
    pts = []
    try:
        resp = session.get(url, headers=headers, timeout=10)
        if resp.status_code == 200 and "DATE" in resp.text[:40].upper():
            reader = csv.reader(io.StringIO(resp.text))
            next(reader, None)
            for row in reader:
                if len(row) >= 2 and row[1].strip() not in ("", "."):
                    try:
                        dt = datetime.strptime(row[0].strip(), "%Y-%m-%d")
                        pts.append((dt, float(row[1].strip())))
                    except ValueError:
                        continue
    except Exception:
        pass
    return sorted(pts, key=lambda x: x[0])


def _fetch_treasury_curve_series(real_yield=False):
    """미국 재무부(home.treasury.gov) 공식 일별 명목/실질 수익률 곡선 CSV 수집"""
    curve_type = "daily_treasury_real_yield_curve" if real_yield else "daily_treasury_yield_curve"
    years = sorted({NOW_DT.year - 1, NOW_DT.year})
    rows_out = []
    for yr in years:
        url = (
            f"https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
            f"daily-treasury-rates.csv/all/{yr}?type={curve_type}&field_tdr_date_value={yr}&page&_format=csv"
        )
        try:
            resp = session.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=12)
            if resp.status_code != 200 or "Date" not in resp.text[:60]:
                continue
            reader = csv.DictReader(io.StringIO(resp.text))
            for r in reader:
                d_str = (r.get("Date") or "").strip()
                if not d_str:
                    continue
                try:
                    dt = datetime.strptime(d_str, "%m/%d/%Y")
                except ValueError:
                    continue
                if real_yield:
                    y10 = parse_num(r.get("10 YR") or r.get("10 Yr"))
                    if y10 is not None:
                        rows_out.append((dt, {"real10": y10}))
                else:
                    y10 = parse_num(r.get("10 Yr"))
                    y2 = parse_num(r.get("2 Yr"))
                    if y10 is not None:
                        rows_out.append((dt, {"y10": y10, "y2": y2}))
        except Exception:
            continue
    return sorted(rows_out, key=lambda x: x[0])


def _fetch_yf_close_series(ticker):
    """Yahoo Finance 일별 종가 시계열 [(datetime, float), ...] 반환"""
    pts = []
    try:
        hist = yf.Ticker(ticker).history(period="8mo", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            for idx, val in hist["Close"].dropna().items():
                pts.append((idx.to_pydatetime().replace(tzinfo=None), float(val)))
    except Exception:
        pass
    return sorted(pts, key=lambda x: x[0])


def _calc_series_changes(points):
    """시계열 [(dt, val)]에서 최신값과 1D/1W/1M/6M 변화량 계산"""
    if not points:
        return "N/A", None, None, None, None, None
    points = sorted(points, key=lambda x: x[0])
    latest_dt, latest_val = points[-1]

    def _past(days_back):
        if days_back == 1:
            return points[-2][1] if len(points) >= 2 else None
        target_dt = latest_dt - timedelta(days=days_back)
        cand = [v for d, v in points if d <= target_dt]
        return cand[-1] if cand else (points[0][1] if len(points) > 1 else None)

    def _diff(pv):
        return round(latest_val - pv, 2) if pv is not None else None

    return (
        latest_dt.strftime("%Y-%m-%d"),
        round(latest_val, 2),
        _diff(_past(1)),
        _diff(_past(7)),
        _diff(_past(30)),
        _diff(_past(180)),
    )


def collect_fred_macro():
    """FRED + 미국 재무부 공식 CSV + Yahoo Finance 크레딧·금리·변동성 3중 통합 수집기"""
    # 1. 공통 비-FRED 벤치마크 시계열 선행 확보
    tnx_pts = _fetch_yf_close_series("^TNX")       # 미국 10년물 명목금리 (%)
    vix_pts = _fetch_yf_close_series("^VIX")       # CBOE VIX 지수
    move_pts = _fetch_yf_close_series("^MOVE")     # ICE BofA 채권 변동성 지수
    hyg_pts = _fetch_yf_close_series("HYG")        # 하이일드 채권 ETF 가격
    ust_nom = _fetch_treasury_curve_series(real_yield=False)
    ust_real = _fetch_treasury_curve_series(real_yield=True)

    # 2. HYG 기반 하이일드 실효수익률 & 스프레드 대체 시계열 구축 (수정듀레이션 ~3.1년 역산)
    hy_yield_pts = []
    hy_spread_pts = []
    try:
        hyg_inf = yf.Ticker("HYG").info or {}
        hyg_now_p = hyg_pts[-1][1] if hyg_pts else None
        div_rate = hyg_inf.get("dividendRate")
        raw_y = hyg_inf.get("yield") or hyg_inf.get("trailingAnnualDividendYield")
        if hyg_now_p and div_rate:
            cur_hy_y = (float(div_rate) / float(hyg_now_p)) * 100.0
        elif raw_y:
            cur_hy_y = float(raw_y) * 100.0 if float(raw_y) < 0.3 else float(raw_y)
        else:
            cur_hy_y = 7.45

        tnx_map = {d.strftime("%Y-%m-%d"): v for d, v in tnx_pts}
        last_tnx = tnx_pts[-1][1] if tnx_pts else 4.25
        if hyg_pts and hyg_now_p:
            for d, p in hyg_pts:
                # 채권가격 상승 시 수익률 하락 (ΔY ≈ -(ΔP/P)/3.1 * 100)
                est_y = cur_hy_y - ((p / hyg_now_p - 1.0) / 3.1) * 100.0
                hy_yield_pts.append((d, est_y))
                ref_10y = tnx_map.get(d.strftime("%Y-%m-%d"), last_tnx)
                hy_spread_pts.append((d, max(1.5, est_y - ref_10y)))
    except Exception:
        pass

    # 3. 재무부 공식 CSV 기반 10Y, 10Y-2Y, TIPS 10Y 시계열
    ust_10y_pts = [(d, v["y10"]) for d, v in ust_nom if v.get("y10") is not None]
    ust_2s10s_pts = [(d, v["y10"] - v["y2"]) for d, v in ust_nom if v.get("y10") is not None and v.get("y2") is not None]
    ust_tips_pts = [(d, v["real10"]) for d, v in ust_real if v.get("real10") is not None]

    # 2YY=F 선물 폴백 (재무부 CSV마저 지연될 경우)
    if not ust_2s10s_pts and tnx_pts:
        y2_fut = _fetch_yf_close_series("2YY=F")
        y2_map = {d.strftime("%Y-%m-%d"): v for d, v in y2_fut}
        for d, y10 in tnx_pts:
            y2 = y2_map.get(d.strftime("%Y-%m-%d"))
            if y2 is not None:
                ust_2s10s_pts.append((d, y10 - y2))

    # 4. 지표별 1순위(FRED) -> 2순위(재무부/Yahoo Finance) 매칭
    source_map = {
        "BAMLH0A0HYM2":   (_fetch_fred_csv_series("BAMLH0A0HYM2"),   hy_spread_pts, "FRED", "HYG-10Y 스프레드"),
        "BAMLH0A0HYM2EY": (_fetch_fred_csv_series("BAMLH0A0HYM2EY"), hy_yield_pts,  "FRED", "HYG 내재수익률"),
        "VIXCLS":         (vix_pts,                                   [],            "CBOE(^VIX)", "FRED"),
        "T10Y2Y":         (_fetch_fred_csv_series("T10Y2Y"),         ust_2s10s_pts,  "FRED", "미 재무부 공식곡선"),
        "DGS10":          (_fetch_fred_csv_series("DGS10"),          ust_10y_pts or tnx_pts, "FRED", "미 재무부/^TNX"),
        "DFII10":         (_fetch_fred_csv_series("DFII10"),         ust_tips_pts,  "FRED", "미 재무부 TIPS"),
        "NFCI":           (_fetch_fred_csv_series("NFCI"),           move_pts,      "FRED(NFCI)", "ICE BofA ^MOVE"),
    }

    results = []
    for meta in FRED_MACRO_SERIES:
        sid = meta["id"]
        pri_pts, fb_pts, pri_lbl, fb_lbl = source_map[sid]
        used_pts = pri_pts if pri_pts else fb_pts
        used_src = pri_lbl if pri_pts else fb_lbl

        dt_str, latest_val, d_1d, d_1w, d_1m, d_6m = _calc_series_changes(used_pts)
        if latest_val is None:
            results.append({
                "id": f"{sid}", "name": meta["name"], "unit": meta["unit"],
                "latest_date": "N/A", "latest": None,
                "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None,
                "regime": "데이터 미수신(N/A)",
            })
            continue

        regime = "중립·관망"
        if sid == "BAMLH0A0HYM2":
            if latest_val >= 4.5 or (d_1w is not None and d_1w >= 0.35):
                regime = "신용경색·위험회피 경고"
            elif latest_val <= 3.4 and (d_1m is None or d_1m <= 0.1):
                regime = "신용안정·위험선호(Risk-On)"
        elif sid == "BAMLH0A0HYM2EY":
            regime = "조달비용 상승 경고" if (latest_val >= 8.0 or (d_1m is not None and d_1m >= 0.4)) else "크레딧 수익률 안정"
        elif sid == "VIXCLS":
            if latest_val >= 25.0 or (d_1w is not None and d_1w >= 4.0):
                regime = "변동성 급등·위험회피 경고"
            elif latest_val <= 16.5:
                regime = "저변동성·위험선호(Risk-On)"
            else:
                regime = "경계 구간(변동성 확대 주시)"
        elif sid == "T10Y2Y":
            if latest_val < 0:
                regime = "장단기 역전(경기둔화 경계)"
            elif d_1m is not None and d_1m > 0.15:
                regime = "커브 스티프닝(변곡점 주시)"
            else:
                regime = "정상 우상향·안정"
        elif sid == "DGS10":
            regime = "할인율 상단 압박" if latest_val >= 4.6 else "벤치마크 금리 안정"
        elif sid == "DFII10":
            regime = "고실질금리 압박" if latest_val >= 2.1 else "실질금리 안정"
        elif sid == "NFCI":
            if used_src == "ICE BofA ^MOVE":
                regime = "채권변동성 급등 경고" if latest_val >= 115.0 else "채권시장 변동성 안정"
            else:
                regime = "금융긴축 경고(>0)" if latest_val > 0 else "유동성 완화·안정(<0)"

        results.append({
            "id": f"{sid} / {used_src}",
            "name": meta["name"],
            "unit": meta["unit"],
            "latest_date": dt_str,
            "latest": latest_val,
            "chg_1d": d_1d,
            "chg_1w": d_1w,
            "chg_1m": d_1m,
            "chg_6m": d_6m,
            "regime": regime,
        })

    return results


def get_corp_map():
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    return {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list")
        if len((x.findtext("stock_code") or "").strip()) == 6
    }


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    headers = {"User-Agent": "Mozilla/5.0"}
    try:
        basic = session.get(f"{NAVER_M_BASE}/{code}/basic", headers=headers, timeout=8).json()
        out["price"] = parse_num(basic.get("closePrice"))
        out["chg_pct"] = parse_num(basic.get("fluctuationsRatio"))
    except Exception:
        pass

    dps_fallback = None
    try:
        integ = session.get(f"{NAVER_M_BASE}/{code}/integration", headers=headers, timeout=8).json()
        for item in (integ.get("totalInfos") or []):
            key = item.get("code") or item.get("key") or ""
            val = parse_num(item.get("value"))
            if key == "per" and val and 0 < val < 300:
                out["per"] = safe_round(val, 2)
            elif key == "pbr" and val and 0 < val < 50:
                out["pbr"] = safe_round(val, 2)
            elif key in ("dividendYieldRatio", "dvr") and val is not None and 0 <= val <= 25:
                out["div_yield"] = safe_round(val, 2)
            elif key == "dividend" and val is not None and val > 0:
                dps_fallback = val
    except Exception:
        pass

    if out["div_yield"] is None and dps_fallback and out["price"] and out["price"] > 0:
        calc_dy = safe_round((dps_fallback / out["price"]) * 100, 2)
        if calc_dy is not None and 0 <= calc_dy <= 25:
            out["div_yield"] = calc_dy
    return out


def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
        "ma20_above": None, "ma60_above": None, "dd_from_high_pct": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="7mo", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                p_now = float(closes.iloc[-1])
                out["price"] = safe_round(p_now, 2)
                p_max = float(closes.max())
                if p_max > 0:
                    out["dd_from_high_pct"] = safe_round((p_now / p_max - 1) * 100, 1)
            if len(closes) >= 2 and closes.iloc[-2] > 0:
                out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2)
            if len(closes) >= 6 and closes.iloc[-6] > 0:
                out["ret_1w_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-6] - 1) * 100, 2)
            if len(closes) >= 20:
                out["ma20_above"] = bool(closes.iloc[-1] >= closes.iloc[-20:].mean())
            if len(closes) >= 22 and closes.iloc[-22] > 0:
                out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2)
            if len(closes) >= 60:
                out["ma60_above"] = bool(closes.iloc[-1] >= closes.iloc[-60:].mean())
            if len(closes) >= 126 and closes.iloc[-126] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2)
            elif len(closes) >= 100 and closes.iloc[0] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2)

        inf = tk.info or {}
        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

        pe = safe_round(inf.get("trailingPE"), 2)
        if pe and 0 < pe < 150:
            out["per"] = pe

        if not is_etf:
            pb = safe_round(inf.get("priceToBook"), 2)
            if pb and 0.05 <= pb < 80:
                out["pbr"] = pb
            roe = inf.get("returnOnEquity")
            if roe is not None:
                roe_val = safe_round(float(roe) * 100, 1)
                if roe_val is not None and -100 <= roe_val <= 150:
                    out["roe_pct"] = roe_val

        cand_dy = None
        div_rate = inf.get("dividendRate")
        t_dy = inf.get("trailingAnnualDividendYield")
        raw_dy = inf.get("dividendYield")

        if div_rate is not None and out["price"] and out["price"] > 0:
            cand_dy = safe_round((float(div_rate) / float(out["price"])) * 100, 2)
        elif t_dy is not None:
            f_tdy = float(t_dy)
            cand_dy = safe_round(f_tdy * 100, 2) if f_tdy <= 0.25 else safe_round(f_tdy, 2)
        elif raw_dy is not None:
            f_rdy = float(raw_dy)
            cand_dy = safe_round(f_rdy * 100, 2) if f_rdy <= 0.25 else safe_round(f_rdy, 2)

        if cand_dy is not None and 0 <= cand_dy <= 15.0:
            out["div_yield_pct"] = cand_dy
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    if not corp_code:
        return []
    items = []
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY,
            "corp_code": corp_code,
            "bgn_de": bgn_de,
            "end_de": TODAY_STR,
            "page_count": page_count,
        }, timeout=12).json()
        if isinstance(dl, dict) and dl.get("status") == "000":
            for d in (dl.get("list") or []):
                rdt = (d.get("rcept_dt") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                items.append({
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 5. 코어/관찰 + 글로벌 10 ETF + 8개국 30업종 + 배당성장 Top 30 + 한·미 레이더
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "per": rt["per"] or yf_m["per"],
            "pbr": rt["pbr"] or yf_m["pbr"],
            "roe_pct": yf_m["roe_pct"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "has_red_flag": len(red_flags) > 0,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosures": disc[:3],
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))


def collect_region_etfs():
    """글로벌 10개 권역 대표 ETF (1D / 1W / 1M / 6M 수익률 및 추세 판정)"""
    def _fetch_region_etf(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        r1m = m["ret_1m_pct"]
        r6m = m["ret_6m_pct"]
        if r1m is not None and r6m is not None and r1m > 0 and r6m > 0:
            trend = "중기 상승·정배열"
        elif r1m is not None and r6m is not None and r1m < -10 and r6m < -15:
            trend = "구조적 하락추세"
        elif r6m is not None and r6m > 5 and (r1m is None or r1m > -3):
            trend = "중기 상승·단기 숨고르기"
        else:
            trend = "약세·박스권 조정"

        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
            "trend": trend,
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))


def collect_country_sector_leaders():
    """8개국 x 30개 업종 시총 대표 1종목(240종목) 수집 및 보유 의사결정 산출"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    unique_tickers = list({t[2] for t in tasks})
    hist_cache = {}
    try:
        dl = yf.download(
            tickers=unique_tickers,
            period="7mo",
            interval="1d",
            group_by="ticker",
            auto_adjust=True,
            progress=False,
            threads=True,
        )
        if dl is not None and not dl.empty:
            lvl0 = set(dl.columns.get_level_values(0))
            for tkr in unique_tickers:
                try:
                    sub = dl[tkr] if tkr in lvl0 else None
                    if sub is not None and "Close" in sub:
                        closes = sub["Close"].dropna()
                        if len(closes) >= 1:
                            p_now = safe_round(closes.iloc[-1], 2)
                            p_max = float(closes.max())
                            dd_pct = safe_round((float(closes.iloc[-1]) / p_max - 1) * 100, 1) if p_max > 0 else None
                            r_1d = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2) if len(closes) >= 2 and closes.iloc[-2] > 0 else None
                            r_1m = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2) if len(closes) >= 22 and closes.iloc[-22] > 0 else None
                            r_6m = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2) if len(closes) >= 126 and closes.iloc[-126] > 0 else (
                                safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2) if len(closes) >= 90 and closes.iloc[0] > 0 else None
                            )
                            ma20_ok = bool(closes.iloc[-1] >= closes.iloc[-20:].mean()) if len(closes) >= 20 else None
                            ma60_ok = bool(closes.iloc[-1] >= closes.iloc[-60:].mean()) if len(closes) >= 60 else None
                            hist_cache[tkr] = {
                                "price": p_now, "chg_1d_pct": r_1d, "ret_1m_pct": r_1m, "ret_6m_pct": r_6m,
                                "ma20_above": ma20_ok, "ma60_above": ma60_ok, "dd_from_high_pct": dd_pct,
                            }
                except Exception:
                    pass
    except Exception:
        pass

    missing_tickers = [t for t in unique_tickers if t not in hist_cache or hist_cache[t].get("price") is None]
    if missing_tickers:
        def _fb_one(tkr):
            m = fetch_yf_metrics(tkr, is_etf=True)
            return tkr, {
                "price": m["price"], "chg_1d_pct": m["chg_1d_pct"],
                "ret_1m_pct": m["ret_1m_pct"], "ret_6m_pct": m["ret_6m_pct"],
                "ma20_above": m["ma20_above"], "ma60_above": m["ma60_above"],
                "dd_from_high_pct": m["dd_from_high_pct"],
            }
        with ThreadPoolExecutor(max_workers=10) as ex:
            for tkr, res in ex.map(_fb_one, missing_tickers):
                hist_cache[tkr] = res

    by_country = {c: [] for c in COUNTRY_SECTOR_LEADERS}
    by_sector = {}
    for country, sector, yf_tkr, name in tasks:
        m = hist_cache.get(yf_tkr, {})
        r1m = m.get("ret_1m_pct")
        r6m = m.get("ret_6m_pct")
        ma20_ok = m.get("ma20_above")
        ma60_ok = m.get("ma60_above")
        dd_pct = m.get("dd_from_high_pct")

        if r1m is None:
            decision = "DATA_NA"
            rationale = "시세 데이터 미수신"
        elif ma20_ok and ma60_ok and r1m > 0 and (r6m is None or r6m > 0):
            decision = "적극보유(STRONG_HOLD)"
            rationale = f"20·60일선 정배열 상회 + 1M({r1m:+.1f}%) 우상향"
        elif r1m <= -13.0 and (r6m is not None and r6m <= -15.0):
            decision = "매도·제외(AVOID)"
            rationale = f"1M({r1m:+.1f}%)·6M({r6m:+.1f}%) 동반 급락 및 이평선 훼손"
        elif (ma20_ok or ma60_ok) and r1m > -2.0:
            decision = "보유유지(HOLD)"
            rationale = f"주요 이평선 지지 및 1M({r1m:+.1f}%) 추세 방어"
        else:
            decision = "비중축소·관망(TRIM_OR_WATCH)"
            rationale = f"단기 이평선 하회(1M {r1m:+.1f}%, 고점대비 {dd_pct or 0:.1f}%)"

        rec = {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m.get("price"),
            "chg_1d_pct": m.get("chg_1d_pct"),
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "decision": decision,
            "rationale": rationale,
        }
        by_country[country].append(rec)
        by_sector.setdefault(sector, []).append(rec)

    country_summaries = []
    for country, rows in by_country.items():
        valid_1m = [r["ret_1m_pct"] for r in rows if r["ret_1m_pct"] is not None]
        valid_6m = [r["ret_6m_pct"] for r in rows if r["ret_6m_pct"] is not None]
        sorted_1m = sorted([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries.append({
            "country": country,
            "strong_hold_cnt": sum(1 for r in rows if "STRONG_HOLD" in r["decision"]),
            "hold_cnt": sum(1 for r in rows if r["decision"] == "보유유지(HOLD)"),
            "trim_cnt": sum(1 for r in rows if "TRIM_OR_WATCH" in r["decision"]),
            "avoid_cnt": sum(1 for r in rows if "AVOID" in r["decision"]),
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3": [f"{r['name']} ({r['ret_1m_pct']:+.2f}% / {r['decision']})" for r in sorted_1m[:3]],
            "bottom3": [f"{r['name']} ({r['ret_1m_pct']:+.2f}% / {r['decision']})" for r in sorted_1m[-3:]],
        })

    sector_matrix = []
    for sector, rows in by_sector.items():
        by_c = {
            r["country"]: f"{r['name']} ({r['ret_1m_pct']:+.1f}% / {r['decision'].split('(')[0]})"
            if r["ret_1m_pct"] is not None else f"{r['name']} (N/A)"
            for r in rows
        }
        sector_matrix.append({"sector": sector, "leaders": by_c})

    return {
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix,
        "full_leaders_by_country": by_country,
    }


def build_grouped_dividend_top30(watchlist, code_to_corp):
    """배당성장 유니버스 100+10점 연속 채점 및 우선주 스프레드 가산 Top 30 추출"""
    def _fetch_item(it):
        tkr = it["ticker"]
        mkt = it["market"]
        if mkt == "KR":
            rt = fetch_kr_realtime(tkr)
            yfm = fetch_yf_metrics(f"{tkr}.KS")
            if yfm["price"] is None:
                yfm = fetch_yf_metrics(f"{tkr}.KQ")
            disc = fetch_dart_disclosures(code_to_corp.get(tkr, ""), bgn_de=D30_STR, page_count=8)
            return {
                **it,
                "price": rt["price"] or yfm["price"],
                "per": rt["per"] or yfm["per"],
                "pbr": rt["pbr"] or yfm["pbr"],
                "roe_pct": yfm["roe_pct"],
                "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yfm["div_yield_pct"],
                "recent_disclosures": [d for d in disc if d["is_trigger"]][:2],
                "has_red_flag": any(d["is_red_flag"] for d in disc),
            }
        else:
            yfm = fetch_yf_metrics(tkr)
            return {
                **it,
                "price": yfm["price"],
                "per": yfm["per"],
                "pbr": yfm["pbr"],
                "roe_pct": yfm["roe_pct"],
                "div_yield_pct": yfm["div_yield_pct"],
                "recent_disclosures": [],
                "has_red_flag": False,
            }

    with ThreadPoolExecutor(max_workers=10) as ex:
        raw_items = list(ex.map(_fetch_item, watchlist))

    groups = {}
    for item in raw_items:
        pkey = item.get("parent_ticker") or item["ticker"]
        grp = groups.setdefault(pkey, {"common": None, "preferred": []})
        if item.get("is_preferred"):
            grp["preferred"].append(item)
        else:
            grp["common"] = item

    scored = []
    for pkey, grp in groups.items():
        base = grp["common"] or (grp["preferred"][0] if grp["preferred"] else None)
        if not base or base.get("has_red_flag"):
            continue

        dy = base.get("div_yield_pct") or 0.0
        pbr = base.get("pbr")
        per = base.get("per")
        roe = base.get("roe_pct")

        # 1. 배당수익률 (40점 만점: 9.5% 이상 만점)
        s_div = min(40.0, round((dy / 9.5) * 40.0, 1))
        # 2. PBR 안전마진 (20점 만점: 0.35 이하 만점, 자본잠식 등 음수/결측은 중립 10점)
        if pbr is None or pbr <= 0:
            s_pbr = 10.0
        elif pbr <= 0.35:
            s_pbr = 20.0
        else:
            s_pbr = max(0.0, round(20.0 - (pbr - 0.35) * 8.0, 1))
        # 3. PER 이익수익률 (15점 만점: 6배 이하 만점)
        if per is None or per <= 0:
            s_per = 7.5
        elif per <= 6.0:
            s_per = 15.0
        else:
            s_per = max(0.0, round(15.0 - (per - 6.0) * 0.6, 1))
        # 4. ROE 자본효율 (25점 만점: 20% 이상 만점, 음수/결측 중립 10점 보정)
        if roe is None or roe < 0:
            s_roe = 10.0
        else:
            s_roe = min(25.0, round((roe / 20.0) * 25.0, 1))

        base_score = round(s_div + s_pbr + s_per + s_roe, 1)

        # 5. 우선주 스프레드 가산 (최대 +10점)
        pref_bonus = 0.0
        pref_note = "N/A"
        if grp["preferred"] and base.get("price"):
            best_p = max(grp["preferred"], key=lambda x: x.get("div_yield_pct") or 0)
            p_dy = best_p.get("div_yield_pct") or 0
            p_pr = best_p.get("price") or 0
            spread = round(p_dy - dy, 2)
            disc_pct = round((1 - p_pr / base["price"]) * 100, 1) if p_pr > 0 else 0
            if spread > 0.5:
                pref_bonus = min(10.0, round(spread * 3.2, 1))
                pref_note = f"+{spread:.2f}%p ({best_p['name']} {best_p['ticker']}, 할인율 {disc_pct:.1f}%)"

        total_score = round(base_score + pref_bonus, 1)
        disc_refs = [f"{d['title']}({d['doc_id']})" for d in base.get("recent_disclosures", [])]
        scored.append({
            "ticker": base["ticker"],
            "name": base["name"],
            "market": base["market"],
            "sector": base["sector"],
            "price": base["price"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "pref_spread": pref_note,
            "pref_bonus": pref_bonus,
            "total_score": total_score,
            "score_breakdown": f"배당 {s_div} + 자산안전 {s_pbr} + 이익 {s_per} + 자본효율 {s_roe}" + (f" + 우선주가산 {pref_bonus}" if pref_bonus > 0 else ""),
            "disclosure_refs": disc_refs,
        })

    scored.sort(key=lambda x: x["total_score"], reverse=True)
    for idx, item in enumerate(scored[:30], 1):
        item["rank"] = idx
    return scored[:30], len(watchlist), len(groups)


def scan_kr_new_radar(excluded_codes):
    """한국 DART 일간·주간·월간 비중복 각 Top 5 스캔"""
    radar_map = {}
    for page in range(1, 7):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY,
                "bgn_de": D30_STR,
                "end_de": TODAY_STR,
                "page_no": page,
                "page_count": 100,
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc, "name": cname, "events": [],
                        "is_daily": False, "is_weekly": False, "score": 0,
                    })
                    entry["events"].append({"date": rdt, "title": rnm, "doc_id": rno})
                    w_pts = 6 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (4 if "대량보유" in rnm else 2)
                    if rdt >= (NOW_DT - timedelta(days=1)).strftime("%Y%m%d"):
                        entry["is_daily"] = True
                        entry["score"] += w_pts * 3
                    elif rdt >= D7_STR:
                        entry["is_weekly"] = True
                        entry["score"] += w_pts * 2
                    else:
                        entry["score"] += w_pts
        except Exception:
            break

    all_hits = list(radar_map.values())
    daily_top = sorted([x for x in all_hits if x["is_daily"]], key=lambda x: x["score"], reverse=True)[:5]
    daily_set = {x["ticker"] for x in daily_top}

    weekly_top = sorted([x for x in all_hits if x["is_weekly"] and x["ticker"] not in daily_set], key=lambda x: x["score"], reverse=True)[:5]
    used_set = daily_set | {x["ticker"] for x in weekly_top}

    monthly_top = sorted([x for x in all_hits if x["ticker"] not in used_set], key=lambda x: x["score"], reverse=True)[:5]

    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            it["metrics"] = fetch_kr_realtime(it["ticker"])
            it["events"] = it["events"][:3]

    return {"daily_top5": daily_top, "weekly_top5": weekly_top, "monthly_top5": monthly_top}

def load_sec_cik_ticker_map():
    """SEC 공식 전체 상장사 CIK -> (티커, 기업명) 매핑 로드"""
    cik_map = {}
    try:
        resp = session.get("https://www.sec.gov/files/company_tickers.json", headers=SEC_HEADERS, timeout=15)
        if resp.status_code == 200:
            data = resp.json()
            for item in data.values():
                cik_str = str(item.get("cik_str", "")).zfill(10)
                tkr = str(item.get("ticker", "")).strip().upper()
                title = str(item.get("title", "")).strip()
                if cik_str and tkr:
                    cik_map[cik_str] = (tkr, title)
    except Exception:
        pass
    return cik_map


def scan_us_new_radar(excluded_tickers=None):
    """
    하드코딩 종목 0개 — 미국 전 상장사 대상 100% 동적 공시·촉매 레이더:
    1) SEC 공식 실시간 Atom 피드 (SC 13D, SC TO-T, SC 13E-3, DEFC14A)
    2) SEC 공식 일일 마스터 인덱스 (최근 14영업일 역추적 -> 주말/휴장일에도 실제 공시 확보)
    3) GlobeNewswire 기업행동(자사주·특별배당·공개매수) 공식 RSS 동적 티커 추출
    """
    excluded_tickers = {t.upper() for t in (excluded_tickers or set())}
    cik_map = load_sec_cik_ticker_map()
    radar_map = {}

    target_forms = {
        "SC 13D":    ("행동주의·5% 이상 지분매집 공시", 10.0),
        "SC 13D/A":  ("행동주의 지분변동·경영참여 공시", 9.0),
        "SC TO-T":   ("제3자 공개매수(Tender Offer) 공시", 10.0),
        "SC 13E-3":  ("상장폐지·지배구조 개편 특수공시", 9.5),
        "DEFC14A":   ("주주총회 위임장 대결(Proxy Fight)", 9.0),
    }

    # [1단계] SEC 실시간 Atom 피드 조회
    for form_type, (desc, base_pts) in target_forms.items():
        try:
            url = (
                f"https://www.sec.gov/cgi-bin/browse-edgar"
                f"?action=getcurrent&type={form_type.replace(' ', '%20')}"
                f"&company=&dateb=&owner=include&start=0&count=30&output=atom"
            )
            resp = session.get(url, headers=SEC_HEADERS, timeout=12)
            if resp.status_code != 200:
                continue
            root = ET.fromstring(resp.content)
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for entry in root.findall("atom:entry", ns):
                title = entry.findtext("atom:title", default="", namespaces=ns)
                updated = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
                link_el = entry.find("atom:link", ns)
                href = link_el.attrib.get("href", "") if link_el is not None else ""
                acc_num = href.split("/")[-1].replace("-index.htm", "") if href else "SEC-ATOM"

                cik_match = re.search(r"\((\d{10})\)", title)
                cik_pad = cik_match.group(1) if cik_match else ""
                tkr, mapped_name = cik_map.get(cik_pad, ("", ""))
                if not tkr or tkr in excluded_tickers or "-" in tkr:
                    continue

                comp_name = mapped_name or (title.split(" - ", 1)[-1].split(" (")[0].strip())
                is_daily = (updated >= (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d"))
                pts = base_pts * (1.5 if is_daily else 1.0)

                ent = radar_map.setdefault(tkr, {
                    "ticker": tkr, "name": f"{comp_name} ({tkr})",
                    "form": form_type, "date": updated, "doc_id": acc_num,
                    "is_daily": is_daily, "score": 0.0, "events": [],
                })
                ent["score"] += pts
                ent["events"].append(f"{form_type} ({updated}, {acc_num})")
        except Exception:
            continue

    # [2단계] SEC 공식 일일 마스터 인덱스 (최근 14일 내 영업일 역순 스캔 — 휴장일 공백 원천 차단)
    if len(radar_map) < 10:
        for days_ago in range(0, 15):
            dt_chk = NOW_DT - timedelta(days=days_ago)
            if dt_chk.weekday() >= 5:  # 주말 건너뜀
                continue
            qtr = (dt_chk.month - 1) // 3 + 1
            ymd = dt_chk.strftime("%Y%m%d")
            y_dash = dt_chk.strftime("%Y-%m-%d")
            idx_url = f"https://www.sec.gov/Archives/edgar/daily-index/{dt_chk.year}/QTR{qtr}/master.{ymd}.idx"
            try:
                r = session.get(idx_url, headers=SEC_HEADERS, timeout=12)
                if r.status_code != 200:
                    continue
                for line in r.text.splitlines():
                    parts = line.split("|")
                    if len(parts) < 5:
                        continue
                    cik_raw, comp, form, fdate, fname = parts[0].strip(), parts[1].strip(), parts[2].strip(), parts[3].strip(), parts[4].strip()
                    if form not in target_forms:
                        continue
                    tkr, mapped_name = cik_map.get(cik_raw.zfill(10), ("", ""))
                    if not tkr or tkr in excluded_tickers or "-" in tkr:
                        continue
                    acc_num = fname.split("/")[-1].replace(".txt", "")
                    desc, base_pts = target_forms[form]
                    is_daily = (days_ago <= 2)
                    pts = base_pts * (1.4 if is_daily else (1.1 if days_ago <= 7 else 0.8))

                    ent = radar_map.setdefault(tkr, {
                        "ticker": tkr, "name": f"{mapped_name or comp} ({tkr})",
                        "form": form, "date": fdate or y_dash, "doc_id": acc_num,
                        "is_daily": is_daily, "score": 0.0, "events": [],
                    })
                    ent["score"] += pts
                    ent["events"].append(f"{form} ({fdate}, {acc_num})")
                if len(radar_map) >= 15:
                    break
            except Exception:
                continue

    # [3단계] GlobeNewswire 자사주 매입·특별배당·공개매수 공식 RSS에서 실시간 티커 추출
    if len(radar_map) < 8:
        rss_urls = [
            "https://www.globenewswire.com/RssFeed/subjectcode/13-Mergers%20And%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20And%20Acquisitions",
            "https://www.globenewswire.com/RssFeed/subjectcode/14-Dividends/feedTitle/GlobeNewswire%20-%20Dividends",
        ]
        kw_pattern = re.compile(r"(repurchase|buyback|tender offer|special dividend|spin-off)", re.I)
        tkr_pattern = re.compile(r"\((?:NYSE|NASDAQ|Nasdaq|NYSE American):\s*([A-Z]{1,5})\)")
        for r_url in rss_urls:
            try:
                rr = session.get(r_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=10)
                if rr.status_code != 200:
                    continue
                root = ET.fromstring(rr.content)
                for item in root.findall(".//item")[:40]:
                    title = item.findtext("title", default="")
                    pub = item.findtext("pubDate", default="")[:16]
                    if not kw_pattern.search(title):
                        continue
                    m = tkr_pattern.search(title)
                    if not m:
                        continue
                    tkr = m.group(1).upper()
                    if tkr in excluded_tickers:
                        continue
                    ent = radar_map.setdefault(tkr, {
                        "ticker": tkr, "name": tkr,
                        "form": "NEWS-CATALYST", "date": TODAY_DASH, "doc_id": f"GNW-{tkr}-{TODAY_STR}",
                        "is_daily": True, "score": 0.0, "events": [],
                    })
                    ent["score"] += 7.5
                    ent["events"].append(f"보도자료: {title[:55]} ({pub})")
            except Exception:
                continue

    # 포착된 동적 후보군에 대해 yfinance 실시간 시세·밸류에이션 교차 검증 (시총 $300M 미만 초소형 잡주 필터링)
    candidates = sorted(radar_map.values(), key=lambda x: x["score"], reverse=True)[:15]
    verified = []
    for cand in candidates:
        tkr = cand["ticker"]
        try:
            inf = yf.Ticker(tkr).info or {}
            price = inf.get("currentPrice") or inf.get("regularMarketPrice")
            mcap = inf.get("marketCap") or 0
            if not price or price < 3.0 or mcap < 300_000_000:
                continue

            per = inf.get("trailingPE")
            pbr = inf.get("priceToBook")
            roe = inf.get("returnOnEquity")
            dy = inf.get("dividendYield")
            sector = inf.get("sector") or "N/A"
            short_name = inf.get("shortName") or cand["name"]

            # 저PER·저PBR 가치주 가산점
            val_bonus = 0.0
            if per and 0 < per < 15:
                val_bonus += 1.5
            if pbr and 0 < pbr < 1.5:
                val_bonus += 1.5

            final_score = round(cand["score"] + val_bonus, 1)
            verified.append({
                "name": f"{short_name} ({tkr})",
                "ticker": tkr,
                "sector": sector,
                "mcap_m": round(mcap / 1e6, 1),
                "price": round(float(price), 2),
                "per": round(float(per), 2) if per else "N/A",
                "pbr": round(float(pbr), 2) if pbr else "N/A",
                "roe": f"{round(float(roe) * 100, 1)}%" if roe else "N/A",
                "dy": f"{round(float(dy) * 100, 2)}%" if (dy and dy < 0.3) else (f"{round(float(dy), 2)}%" if dy else "N/A"),
                "form": cand["form"],
                "date": cand["date"],
                "doc_id": cand["doc_id"],
                "reason": f"실시간 {cand['form']} 포착 ({'; '.join(cand['events'][:2])})",
                "checkpoint": f"시총 ${round(mcap/1e9, 1)}B · 실시간 공시/촉매 이벤트 발생 검증 완료",
                "score": final_score,
            })
            if len(verified) >= 5:
                break
        except Exception:
            continue

    verified.sort(key=lambda x: x["score"], reverse=True)
    return {
        "scan_mode": "SEC_EDGAR_DYNAMIC_MULTI_SOURCE",
        "integrated_top5": verified[:5],
    }



# ==============================================================================
# 6. AI 리포트 생성기 (Gemini 모델 자동 폴백 지원)
# ==============================================================================
def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인의 거장으로 구성된 'AI 버크셔 투자감사위원회'이자 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 실시간 통합 원장(JSON)을 바탕으로 투자 의사결정용 종합 감사 리포트를 한국어 마크다운으로 작성하라.

[엄격 준수 규칙]:
1. 원장에 없는 숫자나 공시번호(`doc_id`)를 절대 지어내지 말고, 결측치는 반드시 `N/A`로 표기하라.
2. 중요한 투자 의사결정 키워드 및 유의미한 지표·종목은 오직 다음 4가지 색상 태그 중 하나만 사용하여 강조하라:
   - `[BLUE:텍스트]` : 코어·관찰 핵심 종목, 저PER·저PBR 가치 안전마진, 벤치마크·거시 안정 신호
   - `[GREEN:텍스트]` : 적극보유(STRONG_HOLD), 보유유지(HOLD), 위험선호(Risk-On), 플러스(+) 강세 추세
   - `[RED:텍스트]` : 매도·제외(AVOID), 위험회피(Risk-Off), 신용경색·변동성 급등 경고, 구조적 하락추세
   - `[PURPLE:텍스트]` : 특수상황 촉매(주식소각·자사주·공개매수·우선주 스프레드·SC 13D·NEWS-CATALYST), 비중축소·관망(TRIM_OR_WATCH), 금리차 변곡
3. 아래 6개 섹션 구조를 빠짐없이 완성하라:

# 0. [FRED 글로벌 거시환경 & 신용·변동성 레이더 (1D · 1W · 1M · 6M)]
- `fred_macro` 7대 지표(하이일드 스프레드, 하이일드 실효수익률, VIX 변동성 지수, 장단기 금리차, 10년물 명목금리, 10년물 실질금리, 시카고연준 금융상황지수)를 마크다운 표로 정리하라.
- 컬럼: `지표명 (시리즈ID) | 기준일 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 | 기관 국면 판정`
- 표 하단에 하이일드 스프레드와 VIX 변화 양상이 현재 글로벌 주식·신흥국·가치주 비중 조절에 주는 시사점을 3줄로 요약하라.

# 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표]
- `core_and_watch_8` 8종목의 티커, 종목명, 구분, 현재 비중(목표 밴드), 현재가, PER, PBR, ROE, 배당률, 최신 DART 공시(`접수일자/doc_id`)를 표로 작성하고 [리밸런싱 핵심 3줄 요약]을 제시하라.

# 2. [배당성장주 Top 30 선별 결과 및 종목별 선정 증명]
- `dividend_top30` 30개 종목 전체를 표(순위, 종목명(티커), 시장/업종, 주가, PER/PBR, 배당수익률(우선주 스프레드), 최종점수, 선정 증명 근거)로 작성하고, 상위 1~10위 및 우선주 스프레드 우위 종목의 구체적 감사 증명을 정리하라.

# 3. [한·미 공시·특수상황 레이더 - 일간·주간·월간 Top 5]
- (3-1) 대한민국 DART: `new_radar.kr`의 일간 Top 5, 주간 Top 5, 월간 Top 5를 각각 출력하되 종목명·현재가·PER/PBR/배당·핵심공시명·`doc_id`·선별 근거를 명확히 기재하라.
- (3-2) 미국 SEC EDGAR & 실시간 촉매 레이더: `new_radar.us`의 `integrated_top5`를 출력하라(`Form`, `doc_id`, 도출 근거, 버크셔 1줄 체크포인트 포함).

# 4. [글로벌 10개 권역 ETF 추세 분석 & 8개국 30업종 대표주 보유 의사결정]
- (4-1) 글로벌 10개 권역 대표 ETF 추세 비교표: 반드시 **`1D / 1W / 1M / 6M 수익률`** 4개 구간이 모두 포함된 표로 작성하고 자금 흐름 총평을 덧붙여라.
- (4-2) 8개국 30개 업종 대표주 추세 요약표 (`country_summaries` 기반).
- (4-3) 30개 글로벌 업종별 시총 대표주 보유 의사결정 매트릭스 (`sector_matrix_30` 30개 업종 전체).

# 5. [AI 버크셔 4인 구루 종합 투자 의견]
- 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인 거장이 앞선 거시지표·코어주·배당상위주·한미레이더·글로벌업종 결과를 종합 비평하고 [최우선 실행 액션 3가지]로 마무리하라.

[실시간 통합 원장 JSON]:
{json.dumps(payload, ensure_ascii=False)}
"""
    candidate_models = [
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.5-pro",
        "gemini-3.0-flash",
    ]
    tried = set()
    last_err = None

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.add(clean_name)
            try:
                resp = client.models.generate_content(
                    model=clean_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.15),
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name})")
                    return resp.text
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백: {e}")
                time.sleep(1.5)
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and "generateContent" in (
                getattr(m, "supported_actions", None)
                or getattr(m, "supported_generation_methods", None)
                or []
            )
        ]
        res_text = _try_models(discovered[:5])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


# ==============================================================================
# 7. 4색 전용(파랑·빨강·초록·보라) HTML 이메일 포맷터 & 저장/발송 모듈
# ==============================================================================
def apply_four_color_highlights(escaped_html):
    BLUE   = "#1d4ed8"
    GREEN  = "#15803d"
    RED    = "#dc2626"
    PURPLE = "#7e22ce"

    # 1) 명시적 [BLUE:...], [RED:...], [GREEN:...], [PURPLE:...] 태그 변환
    tag_map = {"BLUE": BLUE, "RED": RED, "GREEN": GREEN, "PURPLE": PURPLE}
    for tag_name, color in tag_map.items():
        escaped_html = re.sub(
            rf"\[{tag_name}:(.+?)\]",
            rf'<span style="color:{color};font-weight:700;">\1</span>',
            escaped_html,
        )

    # 2) 태그가 누락된 핵심 키워드 자동 4색 보완 (태그 내부 중복 방지)
    auto_rules = [
        (r"(?<![:>])(매도·제외|매도/제외|AVOID|구조적 하락추세|위험회피\(Risk-Off\)|신용경색·위험회피 경고|변동성 급등·위험회피 경고|금융긴축 경고\(&gt;0\)|고실질금리 압박|조달비용 상승 경고|가치 함정)", RED),
        (r"(?<![:>])(적극보유|STRONG_HOLD|보유유지|HOLD|위험선호\(Risk-On\)|신용안정·위험선호\(Risk-On\)|저변동성·위험선호\(Risk-On\)|유동성 완화·안정\(&lt;0\)|중기 상승·정배열)", GREEN),
        (r"(?<![:>])(비중축소·관망|비중축소/관망|TRIM_OR_WATCH|주식소각결정|주식소각|자사주 신탁|자기주식취득|공개매수|기업가치제고|우선주 스프레드|SC 13D|YF-CATALYST-SCAN|커브 스티프닝|장단기 역전)", PURPLE),
        (r"(?<![:>])(신대양제지|남화산업|동아지질|F&amp;F홀딩스|텔코웨어|KZ정밀|INVENI|SNT홀딩스|코리아에프티|토비스|더네이쳐홀딩스|AJ네트웍스|한국컴퓨터|아이스크림미디어|코오롱인더우|현대차우|미국 하이일드 채권 스프레드|CBOE VIX 변동성\(공포\) 지수|미국 장단기 금리차)", BLUE),
    ]
    for pattern, color in auto_rules:
        escaped_html = re.sub(
            pattern,
            rf'<span style="color:{color};font-weight:700;">\1</span>',
            escaped_html,
        )
    return escaped_html


def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; color: #1f2937; line-height: 1.6; max-width: 1040px; margin: 0 auto; padding: 16px;">',
        '<div style="border:1px solid #cbd5e1; padding:8px 12px; margin-bottom:14px; font-size:12px;">'
        '<strong>[4색 시맨틱 표기 기준]</strong> '
        '<span style="color:#1d4ed8;font-weight:700;">■ 파랑: 코어·가치 안전마진</span> | '
        '<span style="color:#15803d;font-weight:700;">■ 초록: 적극보유·상승추세·완화</span> | '
        '<span style="color:#dc2626;font-weight:700;">■ 빨강: 매도제외·하락추세·신용/변동성 경고</span> | '
        '<span style="color:#7e22ce;font-weight:700;">■ 보라: 특수상황 촉매(소각/우선주/13D)·변곡관망</span>'
        '</div>',
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        esc = html.escape(s)
        esc = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", esc)
        esc = re.sub(r"`(.+?)`", r'<code style="background:#f3f4f6;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>', esc)
        return apply_four_color_highlights(esc)

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 12px;">')
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(re.match(r"^:?-{2,}:?$", c) for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f1f5f9" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f8fafc")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                c_html = _inline_fmt(c).replace("&lt;br&gt;", "<br>")
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 6px 8px; text-align: left;">{c_html}</{tag}>')
            html_parts.append("</tr>")
        html_parts.append("</table>")
        in_table = False
        table_rows = []

    for line in lines:
        stripped = line.strip()
        if stripped.startswith("|") and stripped.endswith("|"):
            in_table = True
            table_rows.append(stripped)
            continue
        if in_table:
            _flush_table()

        if stripped == "---":
            html_parts.append('<hr style="border:none;border-top:1px solid #cbd5e1;margin:16px 0;">')
        elif stripped.startswith("# "):
            html_parts.append(f'<h2 style="color:#111827;border-bottom:2px solid #111827;padding-bottom:6px;margin-top:18px;">{_inline_fmt(stripped[2:])}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1d4ed8;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[3:])}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h3 style="color:#1d4ed8;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[4:])}</h3>')
        elif stripped.startswith("#### "):
            html_parts.append(f'<h4 style="color:#7e22ce;margin-top:14px;margin-bottom:6px;">{_inline_fmt(stripped[5:])}</h4>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<div style="margin:4px 0 4px 12px;">• {_inline_fmt(stripped[2:])}</div>')
        elif stripped == "":
            html_parts.append('<div style="height:6px;"></div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;">{_inline_fmt(stripped)}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)


def save_local_artifacts(report_text, payload):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    print(f"✅ [아티팩트 백업 저장 완료] {md_path}, {json_path}")


def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON:
        return
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON),
            scopes=["https://www.googleapis.com/auth/documents"],
        )
        docs_service = build("docs", "v1", credentials=creds)
        doc = docs_service.documents().get(documentId=doc_id).execute()
        content_list = doc.get("body", {}).get("content") or []
        end_idx = content_list[-1].get("endIndex", 1) if content_list else 1
        reqs = []
        if end_idx > 2:
            reqs.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}})
        reqs.append({"insertText": {"location": {"index": 1}, "text": text}})
        docs_service.documents().batchUpdate(documentId=doc_id, body={"requests": reqs}).execute()
        print("✅ [Google Docs 동기화 완료]")
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}")


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 시크릿이 등록되지 않았습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    plain_clean = re.sub(r"\[(BLUE|RED|GREEN|PURPLE):(.+?)\]", r"\2", body_text)
    msg.attach(MIMEText(plain_clean, "plain", "utf-8"))
    msg.attach(MIMEText(markdown_to_email_html(body_text), "html", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


# ==============================================================================
# 8. 메인 실행 파이프라인
# ==============================================================================
def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/5] FRED 7대 거시지표(1D/1W/1M/6M) 및 코어·관찰 8종목 수집 중 ({NOW_KST})...")
    fred_macro = collect_fred_macro()
    code_to_corp = get_corp_map()
    core_watch = collect_core_and_watch(code_to_corp)

    print("⏳ [2/5] 글로벌 10개 권역 ETF(1D/1W/1M/6M) 및 8개국 30업종 대표주(240종목) 분석 중...")
    region_etfs = collect_region_etfs()
    sector_leaders = collect_country_sector_leaders()

    print("⏳ [3/5] 배당성장주 유니버스 스코어링 (Top 30 추출) 중...")
    watchlist = load_dividend_watchlist()
    div_top30, total_tickers, total_groups = build_grouped_dividend_top30(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시 레이더 (SEC EDGAR + YF-CATALYST-SCAN) 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it["market"] == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"
    }
    excluded_us = {it["ticker"].upper() for it in watchlist if it["market"] != "KR"} | {
        etf["ticker"].upper() for etf in REGION_ETFS
    }
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    payload = {
        "meta": {"generated_at": NOW_KST, "base_date": TODAY_STR},
        "fred_macro": fred_macro,
        "core_and_watch_8": core_watch,
        "dividend_universe_meta": {"total_tickers": total_tickers, "total_groups": total_groups},
        "dividend_top30": div_top30,
        "new_radar": {"kr": kr_radar, "us": us_radar},
        "region_etfs_10": region_etfs,
        "country_sector_leaders": {
            "country_summaries": sector_leaders["country_summaries"],
            "sector_matrix_30": sector_leaders["sector_matrix_30"],
        },
    }

    print("🧠 [5/5] AI 버크셔 4인 구루 & 깐깐한 김이사 종합 감사 리포트 생성 및 발송 중...")
    report_body = generate_ai_report(payload)
    final_report = (
        f"# ■■ [AI 버크셔 종합 투자 감사 리포트 v5.1]\n"
        f"- **갱신 시각:** {NOW_KST} (기준 영업일: {TODAY_STR})\n"
        f"- **구성 범위:** FRED 7대 거시지표(1D·1W·1M·6M) | 코어·관찰 8종 | 배당성장 Top 30 | 한·미 공시·촉매 레이더 | 글로벌 10 ETF(1D·1W·1M·6M) & 8개국 30업종 | 4인 구루 총평\n\n"
        + report_body
    )

    full_backup_payload = {**payload, "full_leaders_by_country": sector_leaders["full_leaders_by_country"]}
    save_local_artifacts(final_report, full_backup_payload)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(
        f"☆ [AI 버크셔 종합감사 v5.1] {NOW_DT.strftime('%m/%d %H:%M')} FRED거시·배당Top30·한미레이더·글로벌30업종",
        final_report,
    )
    print("\n" + "=" * 60 + "\n" + final_report)


if __name__ == "__main__":
    main()
