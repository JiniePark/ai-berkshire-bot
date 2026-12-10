import os
import io
import re
import json
import time
import math
import zipfile
import smtplib
import logging
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from concurrent.futures import ThreadPoolExecutor, as_completed
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# ==============================================================================
# 1. 환경 변수 및 API 설정 (GitHub Secrets & 캐시 디렉터리 연동)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE  = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/4.0 (pakjuny@naver.com)"}
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
SESSION_SLOT = "AM" if NOW_DT.hour < 14 else "PM"

CACHE_DIR = "cache"
REPORT_DIR = "reports"
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(REPORT_DIR, exist_ok=True)

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
]

logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 2. 유니버스 정의: [축 1] 코어·관찰 8종목 & [축 2] 6개국 주요 5선(30종목)
# ==============================================================================
CORE_AND_WATCHLIST = {
    "016590": {
        "name": "신대양제지", "market": "KR", "sector": "제지/포장",
        "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "cur_weight": 28.8, "band": [25.0, 29.0],
        "track": "공개매수/소각잠재", "target_price": None, "sc_est_pct": 86.5
    },
    "111710": {
        "name": "남화산업", "market": "KR", "sector": "레저/자산주",
        "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "cur_weight": 29.7, "band": [24.0, 30.0],
        "track": "고배당+소액상폐", "target_price": None, "sc_est_pct": 85.5
    },
    "028100": {
        "name": "동아지질", "market": "KR", "sector": "건설/인프라",
        "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "cur_weight": 23.7, "band": [21.0, 24.0],
        "track": "PEF회수+소각실행", "target_price": None, "sc_est_pct": 68.0
    },
    "007700": {
        "name": "F&F홀딩스", "market": "KR", "sector": "지주/소비재",
        "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "cur_weight": 17.8, "band": [18.0, 20.0],
        "track": "매도청구+배당성장", "target_price": 17290, "sc_est_pct": 91.8
    },
    "078000": {
        "name": "텔코웨어", "market": "KR", "sector": "통신SW",
        "role": "지정 관찰 (목표 밴드 0~5%)", "cur_weight": 0.0, "band": [0.0, 5.0],
        "track": "배당성장+자사주상폐", "target_price": None, "sc_est_pct": 74.0
    },
    "051370": {
        "name": "KZ정밀", "market": "KR", "sector": "정밀기계/자산",
        "role": "지정 관찰 (목표 밴드 0~5%)", "cur_weight": 0.0, "band": [0.0, 5.0],
        "track": "자산가치+배당성장", "target_price": None, "sc_est_pct": 72.0
    },
    "015360": {
        "name": "INVENI", "market": "KR", "sector": "지주/에너지",
        "role": "지정 관찰 (목표 밴드 0~5%)", "cur_weight": 0.0, "band": [0.0, 5.0],
        "track": "지주밸류업+배당성장", "target_price": None, "sc_est_pct": 76.0
    },
    "036530": {
        "name": "SNT홀딩스", "market": "KR", "sector": "지주/방산·전력",
        "role": "지정 관찰 (목표 밴드 0~5%)", "cur_weight": 0.0, "band": [0.0, 5.0],
        "track": "고배당성장+자사주소각", "target_price": None, "sc_est_pct": 78.0
    },
}

GLOBAL_BENCHMARKS_30 = [
    # 한국 (5)
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자", "sector_group": "반도체/AI", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스", "sector_group": "반도체/AI", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차", "sector_group": "자동차/로봇", "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업", "sector_group": "조선/방산", "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector_group": "전력기기", "sector": "전력기기"},
    # 미국 (5)
    {"country": "US", "ticker": "AAPL",  "code": "AAPL",  "name": "애플", "sector_group": "반도체/AI", "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA",  "code": "NVDA",  "name": "엔비디아", "sector_group": "반도체/AI", "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA",  "code": "TSLA",  "name": "테슬라", "sector_group": "자동차/로봇", "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳", "sector_group": "반도체/AI", "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT",   "code": "CAT",   "name": "캐터필러", "sector_group": "전력기기", "sector": "인프라/중공업"},
    # 일본 (5)
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론", "sector_group": "반도체/AI", "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트", "sector_group": "반도체/AI", "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타", "sector_group": "자동차/로봇", "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector_group": "조선/방산", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치", "sector_group": "전력기기", "sector": "전력인프라/IT"},
    # 중국 본토 (5)
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC", "sector_group": "반도체/AI", "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA", "sector_group": "반도체/AI", "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD", "sector_group": "자동차/로봇", "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector_group": "조선/방산", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA", "sector_group": "전력기기", "sector": "전력기기"},
    # 대만 (5)
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC", "sector_group": "반도체/AI", "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍", "sector_group": "반도체/AI", "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)", "sector_group": "반도체/AI", "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector_group": "조선/방산", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭", "sector_group": "전력기기", "sector": "변압기/전력"},
    # 홍콩 (5)
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트", "sector_group": "반도체/AI", "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체", "sector_group": "반도체/AI", "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미", "sector_group": "자동차/로봇", "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector_group": "조선/방산", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기", "sector_group": "전력기기", "sector": "전력/중공업"},
]

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식취득", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
HARD_RED_FLAG_WORDS = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임")
SOFT_REVIEW_WORDS = ("자기주식처분", "주식담보", "정정")

session = requests.Session()


def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None


def classify_metric_label(val, kind="multiple"):
    """[개선 #3] N/A 세분화: 적자/무배당/미제공 명확 구분"""
    if val is None:
        if kind == "div":
            return "N/A(미공시/미수집)"
        return "N/A(미제공)"
    f = float(val)
    if kind == "per":
        if f < 0:
            return f"적자({f:.2f}배)"
        if f > 120:
            return f"{f:.2f}배(이상치점검)"
        return f"{f:.2f}배"
    if kind == "pbr":
        return f"{f:.2f}배"
    if kind == "div":
        if f == 0:
            return "0.00%(무배당)"
        return f"{f:.2f}%"
    return str(val)


def load_dividend_watchlist():
    path = "dividend_growth_watchlist.json"
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f).get("stocks", [])
    return []


# ==============================================================================
# 3. 고속 데이터 수집 + 일간 캐시 + DART 공시 원문/처분목적 정밀 검증
# ==============================================================================
def get_corp_map():
    """[개선 #4] corpCode.xml 당일 캐시 적용 (매 실행 시 25초 다운로드 제거)"""
    cache_path = os.path.join(CACHE_DIR, f"corp_code_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                cached = json.load(f)
            return cached["code_to_corp"], cached["corp_to_code"], cached["corp_to_name"]
        except Exception:
            pass

    code_to_corp, corp_to_code, corp_to_name = {}, {}, {}
    if not DART_API_KEY:
        return code_to_corp, corp_to_code, corp_to_name
    try:
        res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        res.raise_for_status()
        with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
            root = ET.fromstring(zf.read("CORPCODE.xml"))
        for x in root.findall("list"):
            sc = (x.findtext("stock_code") or "").strip()
            cc = (x.findtext("corp_code") or "").strip()
            nm = (x.findtext("corp_name") or "").strip()
            if len(sc) == 6 and cc:
                code_to_corp[sc] = cc
                corp_to_code[cc] = sc
                corp_to_name[sc] = nm
        with open(cache_path, "w", encoding="utf-8") as f:
            json.dump({"code_to_corp": code_to_corp, "corp_to_code": corp_to_code, "corp_to_name": corp_to_name}, f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ [OpenDART 기업코드 로드 실패]: {e}")
    return code_to_corp, corp_to_code, corp_to_name


def inspect_dart_document_purpose(rcept_no: str, report_nm: str) -> dict:
    """
    [개선 #1] 핵심 이벤트 공시(자기주식처분·소각·유증·CB/EB 등) 원문 XML을 조회해
    '임직원 성과급 보상용 처분(기계적 경보)'과 '실질 희석/EB발행/장내매도(진짜 Red Flag)'를 정밀 분리
    """
    result = {
        "verified_via_xml": False,
        "is_amended": ("[기재정정]" in report_nm or "정정" in report_nm),
        "classification": "일반공시",
        "is_true_red_flag": False,
        "summary_snippet": ""
    }
    if not DART_API_KEY or not rcept_no:
        return result

    cache_file = os.path.join(CACHE_DIR, f"doc_{rcept_no}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    try:
        res = session.get(f"{DART_API_BASE}/document.xml", params={"crtfc_key": DART_API_KEY, "rcept_no": rcept_no}, timeout=12)
        if res.status_code == 200 and res.content[:2] == b"PK":
            with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
                xml_names = [n for n in zf.namelist() if n.lower().endswith((".xml", ".html", ".htm"))]
                raw_text = ""
                for xn in xml_names[:2]:
                    raw_text += zf.read(xn).decode("utf-8", errors="ignore")
                clean_txt = re.sub(r"<[^>]+>", " ", raw_text)
                clean_txt = re.sub(r"\s+", " ", clean_txt).strip()
                result["verified_via_xml"] = True

                if "자기주식처분" in report_nm:
                    if any(k in clean_txt for k in ("임직원", "성과급", "상여", "주식매수선택권", "우리사주", "RSU", "양도제한조건부")):
                        result["classification"] = "기계적경보(임직원보상용_자사주처분)"
                        result["is_true_red_flag"] = False
                        result["summary_snippet"] = "임직원 성과급/보상 목적 자사주 처분 확인 (실질 지배구조 훼손 아님)"
                    elif any(k in clean_txt for k in ("교환사채", "장내매도", "시간외대량매매", "운영자금")):
                        result["classification"] = "실질RedFlag(자사주_시장매각/EB)"
                        result["is_true_red_flag"] = True
                        result["summary_snippet"] = "시장 매각 또는 EB 연계 자사주 처분 감지 (오버행 경계)"
                    else:
                        result["classification"] = "검토필요(자사주처분_목적확인)"
                        result["is_true_red_flag"] = True
                elif any(w in report_nm for w in ("유상증자", "전환사채", "교환사채", "신주인수권부사채")):
                    if "종속회사" in report_nm or "자회사" in report_nm:
                        result["classification"] = "주의(자회사_자금조달_모회사희석제한)"
                        result["is_true_red_flag"] = False
                        result["summary_snippet"] = "종속회사 단위 증자/사채 공시 (모회사 직접 지분희석 여부 구분 필요)"
                    else:
                        result["classification"] = "실질RedFlag(직접지분희석)"
                        result["is_true_red_flag"] = True
                        result["summary_snippet"] = "모회사 직접 유증/메자닌 발행 감지 (즉시 경보)"
                elif "소각" in report_nm:
                    result["classification"] = "확정주주환원(주식소각)"
                    result["is_true_red_flag"] = False
                    result["summary_snippet"] = "자사주 소각 공시 원문 확인"
    except Exception:
        pass

    try:
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(result, f, ensure_ascii=False)
    except Exception:
        pass
    return result


def fetch_kr_realtime(code):
    out = {
        "price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None,
        "per_label": "N/A(미제공)", "pbr_label": "N/A(미제공)", "div_label": "N/A(미공시/미수집)",
        "mcap_eok": None
    }
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=7).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "")
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass
    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=7).json()
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value", "")).replace(",", "").replace("배", "").replace("%", "").replace("원", "").replace("억", "").strip()
            if k == "per":
                out["per"] = safe_round(v, 2)
            elif k == "pbr":
                out["pbr"] = safe_round(v, 2)
            elif k == "dividendYieldRatio":
                out["div_yield"] = safe_round(v, 2)
            elif k == "marketValue":
                out["mcap_eok"] = v
    except Exception:
        pass

    out["per_label"] = classify_metric_label(out["per"], "per")
    out["pbr_label"] = classify_metric_label(out["pbr"], "pbr")
    out["div_label"] = classify_metric_label(out["div_yield"], "div")
    return out


def batch_download_yf_history(tickers: list[str]) -> dict:
    """[개선 #4] 다수 해외/글로벌 티커의 6개월 일봉을 1회 배치 호출로 고속 수집"""
    hist_stats = {}
    clean_tickers = sorted(set(t for t in tickers if t))
    if not clean_tickers:
        return hist_stats
    try:
        df = yf.download(clean_tickers, period="6mo", auto_adjust=True, group_by="ticker", threads=True, progress=False)
        if df is None or df.empty:
            return hist_stats
        for tkr in clean_tickers:
            try:
                sub = df[tkr]["Close"].dropna() if len(clean_tickers) > 1 else df["Close"].dropna()
                if len(sub) >= 1:
                    p = safe_round(sub.iloc[-1], 2)
                    r6 = safe_round((sub.iloc[-1] / sub.iloc[0] - 1) * 100, 2)
                    c1 = safe_round((sub.iloc[-1] / sub.iloc[-2] - 1) * 100, 2) if len(sub) >= 2 else None
                    r1 = safe_round((sub.iloc[-1] / sub.iloc[-21] - 1) * 100, 2) if len(sub) >= 21 else None
                    hist_stats[tkr] = {"price": p, "chg_1d_pct": c1, "ret_1m_pct": r1, "ret_6m_pct": r6}
            except Exception:
                continue
    except Exception:
        pass
    return hist_stats


def fetch_yf_metrics(yf_ticker: str, market: str = "", preloaded_hist: dict | None = None):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None,
        "div_yield_pct": None, "payout_pct": None,
        "per_label": "N/A(미제공)", "fwd_per_label": "N/A(미제공)", "div_label": "N/A(미공시/미수집)",
        "resolved_ticker": yf_ticker
    }
    raw = str(yf_ticker).strip()
    cands = [f"{raw}.KS", f"{raw}.KQ"] if (market == "KR" and raw.isdigit() and len(raw) == 6) else [raw]

    for cand in cands:
        try:
            if preloaded_hist and cand in preloaded_hist:
                out.update(preloaded_hist[cand])
            tk = yf.Ticker(cand)
            inf = {}
            try:
                inf = tk.info or {}
            except Exception:
                inf = {}

            if out["price"] is None:
                hist = tk.history(period="6mo", auto_adjust=True)
                if hist is not None and not hist.empty:
                    c = hist["Close"].dropna()
                    if len(c) >= 1:
                        out["price"] = safe_round(c.iloc[-1], 2)
                        out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)
                    if len(c) >= 2:
                        out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
                    if len(c) >= 21:
                        out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
                if out["price"] is None:
                    out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

            if out["price"] is not None:
                out["resolved_ticker"] = cand
                out["per"] = safe_round(inf.get("trailingPE"), 2)
                out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)
                out["pbr"] = safe_round(inf.get("priceToBook"), 2)
                if inf.get("returnOnEquity") is not None:
                    out["roe_pct"] = safe_round(float(inf["returnOnEquity"]) * 100, 1)
                if inf.get("payoutRatio") is not None:
                    out["payout_pct"] = safe_round(float(inf["payoutRatio"]) * 100, 1)

                div_rate = inf.get("dividendRate")
                raw_dy = inf.get("dividendYield")
                if out["price"] and div_rate:
                    out["div_yield_pct"] = safe_round((float(div_rate) / float(out["price"])) * 100, 2)
                elif raw_dy is not None:
                    f_dy = float(raw_dy)
                    out["div_yield_pct"] = safe_round(f_dy * 100, 2) if f_dy < 0.3 else safe_round(f_dy, 2)

                out["per_label"] = classify_metric_label(out["per"], "per")
                out["fwd_per_label"] = classify_metric_label(out["fwd_per"], "per")
                out["div_label"] = classify_metric_label(out["div_yield_pct"], "div")
                return out
        except Exception:
            continue
    return out


def fetch_dart_disclosures(corp_code, stock_code="", corp_name="", bgn_de=D90_STR, page_count=20, verify_xml=True):
    """[개선 #1 & #2] 종목코드/기업명 엄격 바인딩 + 핵심 공시 XML 처분목적 정밀 검증"""
    items = []
    if not corp_code or not DART_API_KEY:
        return items
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code, "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
        }, timeout=12).json()
        if isinstance(dl, dict) and dl.get("status") == "000":
            for d in (dl.get("list") or []):
                rdt = (d.get("rcept_dt") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                is_pos = any(w in rnm for w in POSITIVE_TRIGGERS)
                is_hard_red = any(w in rnm for w in HARD_RED_FLAG_WORDS)
                is_soft = any(w in rnm for w in SOFT_REVIEW_WORDS)

                xml_audit = {"is_true_red_flag": is_hard_red, "classification": "일반공시", "summary_snippet": ""}
                if verify_xml and (is_hard_red or is_soft or "소각" in rnm):
                    xml_audit = inspect_dart_document_purpose(rno, rnm)

                items.append({
                    "ticker": stock_code,
                    "corp_name": corp_name or (d.get("corp_name") or "").strip(),
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_7d": (rdt >= D7_STR),
                    "is_positive": is_pos,
                    "is_red_flag": bool(xml_audit.get("is_true_red_flag", is_hard_red)),
                    "audit_tag": xml_audit.get("classification", "일반공시"),
                    "audit_note": xml_audit.get("summary_snippet", ""),
                    "url": f"{DART_VIEW_BASE}{rno}"
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 4. 한·미 전 시장 미보유 신규 레이더 (베이지안 기저×트리거 점수 결합)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
    if not DART_API_KEY:
        return {"daily": [], "weekly": [], "monthly": []}
    for page in range(1, 7):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR, "page_no": page, "page_count": 100
            }, timeout=15).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                if len(sc) != 6 or sc in excluded_codes:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in HARD_RED_FLAG_WORDS):
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc, "name": d.get("corp_name", ""), "market": "KR",
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "event_score": 0
                    })
                    entry["events"].append({"ticker": sc, "date": rdt, "title": rnm, "doc_id": rno})
                    entry["monthly_cnt"] += 1
                    w_score = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (2 if "대량보유" in rnm else 1)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["event_score"] += w_score * 3
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["event_score"] += w_score * 2
                    else:
                        entry["event_score"] += w_score
        except Exception:
            break

    all_hits = list(radar_map.values())
    cand_pool = sorted(all_hits, key=lambda x: x["event_score"], reverse=True)[:25]
    for item in cand_pool:
        rt = fetch_kr_realtime(item["ticker"])
        item["metrics"] = rt
        val_bonus = 0
        if rt.get("pbr") is not None and rt["pbr"] <= 0.55:
            val_bonus += 6
        elif rt.get("pbr") is not None and rt["pbr"] <= 0.85:
            val_bonus += 3
        if rt.get("per") is not None and 0 < rt["per"] <= 10.0:
            val_bonus += 5
        elif rt.get("per") is None or rt["per"] < 0:
            val_bonus -= 5
        if rt.get("div_yield") is not None and rt["div_yield"] >= 3.0:
            val_bonus += 4
        item["bayesian_total_score"] = item["event_score"] + val_bonus
        item["events"] = item["events"][:4]

    daily_top = sorted([x for x in cand_pool if x["daily_cnt"] > 0], key=lambda x: x["bayesian_total_score"], reverse=True)[:5]
    weekly_top = sorted([x for x in cand_pool if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["bayesian_total_score"], reverse=True)[:5]
    monthly_top = sorted(cand_pool, key=lambda x: x["bayesian_total_score"], reverse=True)[:5]
    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def scan_us_new_radar(excluded_tickers):
    us_hits = {}
    queries = [
        ('"share repurchase" OR "tender offer"', "8-K,SC TO-T"),
        ('"activist" OR "beneficial ownership"', "SC 13D")
    ]
    bgn_dash = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
    d7_dash = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")

    for q_str, forms in queries:
        try:
            r = session.get(SEC_SEARCH_URL, params={
                "q": q_str, "forms": forms, "dateRange": "custom", "startdt": bgn_dash, "enddt": TODAY_DASH
            }, headers=SEC_HEADERS, timeout=15).json()
            for h in (r.get("hits", {}).get("hits") or [])[:35]:
                src = h.get("_source", {})
                tickers = src.get("tickers") or []
                if not tickers:
                    continue
                tkr = str(tickers[0]).upper().strip()
                if not tkr or tkr in excluded_tickers or "." in tkr:
                    continue
                fdt = str(src.get("file_date") or "")[:10]
                fm = src.get("form", "")
                disp_name = (src.get("display_names") or [tkr])[0]
                entry = us_hits.setdefault(tkr, {
                    "ticker": tkr, "name": disp_name, "market": "US",
                    "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "score": 0
                })
                entry["events"].append({"ticker": tkr, "date": fdt, "title": f"SEC {fm} ({q_str[:18]})", "doc_id": h.get("_id", "")})
                entry["monthly_cnt"] += 1
                if fdt >= (NOW_DT - timedelta(days=1)).strftime("%Y-%m-%d"):
                    entry["daily_cnt"] += 1
                    entry["score"] += 6
                elif fdt >= d7_dash:
                    entry["weekly_cnt"] += 1
                    entry["score"] += 3
                else:
                    entry["score"] += 1
        except Exception:
            pass

    all_us = list(us_hits.values())
    daily_us = sorted([x for x in all_us if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:4]
    weekly_us = sorted([x for x in all_us if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:4]
    monthly_us = sorted(all_us, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:4]

    us_tkrs = list({it["ticker"] for grp in (daily_us, weekly_us, monthly_us) for it in grp})
    pre_hist = batch_download_yf_history(us_tkrs)
    enriched = {}
    for tkr in us_tkrs:
        enriched[tkr] = fetch_yf_metrics(tkr, market="US", preloaded_hist=pre_hist)
    for grp in (daily_us, weekly_us, monthly_us):
        for item in grp:
            item["metrics"] = enriched.get(item["ticker"], {})
            item["events"] = item["events"][:3]
    return {"daily": daily_us, "weekly": weekly_us, "monthly": monthly_us}


# ==============================================================================
# 5. 배당성장주 통합 분류 + 우선주 스프레드 히스토리 추적 + 섹터 괴리 태깅
# ==============================================================================
def load_pref_spread_history():
    p = os.path.join(CACHE_DIR, "pref_spread_history.json")
    if os.path.exists(p):
        try:
            with open(p, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {}


def save_pref_spread_history(hist_data: dict):
    p = os.path.join(CACHE_DIR, "pref_spread_history.json")
    try:
        with open(p, "w", encoding="utf-8") as f:
            json.dump(hist_data, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def build_grouped_dividend_universe(watchlist, code_to_corp, sector_medians: dict):
    parent_kr_codes = set()
    for item in watchlist:
        if item.get("market") == "KR":
            parent_kr_codes.add(item.get("parent_ticker", item["ticker"]))

    kr_metrics_cache = {}

    def _fetch_kr_bundle(sc):
        rt = fetch_kr_realtime(sc)
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), stock_code=sc, bgn_de=D30_STR, page_count=10, verify_xml=True)
        return sc, rt, disc

    all_kr_codes = set(item["ticker"] for item in watchlist if item.get("market") == "KR") | parent_kr_codes
    with ThreadPoolExecutor(max_workers=10) as ex:
        for sc, rt, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "disc": disc}

    us_cn_items = [item for item in watchlist if item.get("market") != "KR"]
    pre_hist = batch_download_yf_history([it["ticker"] for it in us_cn_items])
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = {
            ex.submit(fetch_yf_metrics, it["ticker"], it.get("market", ""), pre_hist): it["ticker"]
            for it in us_cn_items
        }
        for fut in as_completed(futs):
            tkr = futs[fut]
            global_metrics_cache[tkr] = fut.result()

    prev_spread_hist = load_pref_spread_history()
    new_spread_hist = dict(prev_spread_hist)

    grouped = {}
    for item in watchlist:
        mkt = item.get("market", "")
        tkr = item["ticker"]
        p_tkr = item.get("parent_ticker", tkr)
        p_name = item.get("parent_name", item["name"])
        is_pref = bool(item.get("is_preferred", False))

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": item.get("sector", ""),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "unusual_flags": []
        })

        if mkt == "KR":
            bundle = kr_metrics_cache.get(tkr, {})
            rt = bundle.get("rt", {})
            price = rt.get("price")
            dy = rt.get("div_yield")
            chg_1d = rt.get("chg_pct")

            if not grp["common_metrics"]:
                p_bundle = kr_metrics_cache.get(p_tkr, {})
                p_rt = p_bundle.get("rt", {})
                grp["common_metrics"] = {
                    "price": p_rt.get("price"),
                    "chg_1d_pct": p_rt.get("chg_pct"),
                    "per": p_rt.get("per"),
                    "pbr": p_rt.get("pbr"),
                    "div_yield_pct": p_rt.get("div_yield"),
                    "per_label": p_rt.get("per_label", "N/A(미제공)"),
                    "pbr_label": p_rt.get("pbr_label", "N/A(미제공)"),
                    "div_label": p_rt.get("div_label", "N/A(미공시/미수집)"),
                }
                grp["disclosures_30d"] = p_bundle.get("disc", [])[:4]

            if is_pref:
                c_price = grp["common_metrics"].get("price")
                c_dy = grp["common_metrics"].get("div_yield_pct")
                discount_pct = safe_round((1 - price / c_price) * 100, 1) if (price and c_price) else None
                dy_spread = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None

                prev_entry = prev_spread_hist.get(tkr, {})
                prev_disc = prev_entry.get("discount_pct")
                trend_note = "신규측정"
                if discount_pct is not None and prev_disc is not None:
                    diff = round(discount_pct - prev_disc, 1)
                    trend_note = f"할인확대({diff:+.1f}%p)" if diff >= 0.5 else (f"할인축소({diff:+.1f}%p)" if diff <= -0.5 else "보합유지")
                if discount_pct is not None:
                    new_spread_hist[tkr] = {"date": TODAY_DASH, "discount_pct": discount_pct, "dy_spread": dy_spread}

                bonus_pts = 0.0
                if dy_spread and dy_spread > 0:
                    bonus_pts += dy_spread * 3.0
                if discount_pct and discount_pct > 0:
                    bonus_pts += discount_pct * 0.1
                bonus_pts = min(10.0, round(bonus_pts, 1))

                grp["preferred_variants"].append({
                    "ticker": tkr, "name": item["name"], "price": price, "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy, "common_discount_pct": discount_pct,
                    "div_yield_spread_pct": dy_spread, "spread_trend": trend_note,
                    "pref_bonus_score": bonus_pts
                })
        else:
            grp["common_metrics"] = global_metrics_cache.get(tkr, {})

        cm = grp["common_metrics"]
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            grp["unusual_flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in grp["disclosures_30d"]:
            if d.get("is_today"):
                grp["unusual_flags"].append(f"금일공시:{d['title']}({d['doc_id']})")
            if d.get("is_red_flag"):
                grp["unusual_flags"].append(f"실질RedFlag:{d['title']}({d['doc_id']})")
            elif "기계적경보" in d.get("audit_tag", ""):
                grp["unusual_flags"].append(f"기계적경보분리:{d['audit_tag']}({d['doc_id']})")

    save_pref_spread_history(new_spread_hist)

    scored_groups = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr = cm.get("pbr")
        per = cm.get("per")
        dy = cm.get("div_yield_pct")
        roe = cm.get("roe_pct")

        s_val = 30 if (pbr and pbr <= 0.8) else (22 if (pbr and pbr <= 1.2) else (15 if (per and 0 < per <= 12) else 10))
        s_div = 35 if (dy and dy >= 5.0) else (28 if (dy and dy >= 3.5) else (20 if (dy and dy >= 2.0) else 10))
        s_roe = 25 if (roe and roe >= 12.0) else (18 if (roe and roe >= 8.0) else 12)
        base_score = s_val + s_div + s_roe

        sec = g.get("sector", "")
        for s_grp, med in sector_medians.items():
            if any(k in sec for k in s_grp.split("/")):
                med_pbr = med.get("median_pbr")
                if pbr and med_pbr and pbr <= med_pbr * 0.45:
                    g["unusual_flags"].append(f"글로벌[{s_grp}]대비저PBR괴리(PBR {pbr} vs 글로벌중앙 {med_pbr})")

        max_pref_bonus = max([pv["pref_bonus_score"] for pv in g["preferred_variants"]], default=0.0)
        if max_pref_bonus > 0:
            g["unusual_flags"].append(f"우선주배당우위(+{max_pref_bonus}점)")

        g["base_score"] = base_score
        g["pref_bonus"] = max_pref_bonus
        g["final_score"] = round(base_score + max_pref_bonus, 1)
        g["unusual_flags"] = list(dict.fromkeys(g["unusual_flags"]))
        scored_groups.append(g)

    scored_groups.sort(key=lambda x: x["final_score"], reverse=True)
    return scored_groups


# ==============================================================================
# 6. 6개국 주요 5선 (개별 30종목) 전수 수집 + 섹터별 중앙값 산출
# ==============================================================================
def collect_benchmarks_30(code_to_corp):
    all_yf_tickers = [b["ticker"] for b in GLOBAL_BENCHMARKS_30]
    pre_hist = batch_download_yf_history(all_yf_tickers)

    def _worker(b):
        ym = fetch_yf_metrics(b["ticker"], market=b["country"], preloaded_hist=pre_hist)
        disc = []
        if b["country"] == "KR":
            rt = fetch_kr_realtime(b["code"])
            if rt.get("price"):
                ym["price"] = rt["price"]
            if rt.get("chg_pct") is not None:
                ym["chg_1d_pct"] = rt["chg_pct"]
            if rt.get("per"):
                ym["per"] = rt["per"]
                ym["per_label"] = rt["per_label"]
            if rt.get("pbr"):
                ym["pbr"] = rt["pbr"]
            if rt.get("div_yield"):
                ym["div_yield_pct"] = rt["div_yield"]
                ym["div_label"] = rt["div_label"]
            disc = fetch_dart_disclosures(
                code_to_corp.get(b["code"], ""), stock_code=b["code"], corp_name=b["name"],
                bgn_de=D30_STR, page_count=5, verify_xml=True
            )[:3]
        return {**b, "metrics": ym, "recent_disclosures": disc}

    with ThreadPoolExecutor(max_workers=10) as ex:
        items = list(ex.map(_worker, GLOBAL_BENCHMARKS_30))

    sector_buckets = {}
    for it in items:
        sg = it["sector_group"]
        m = it["metrics"]
        bkt = sector_buckets.setdefault(sg, {"pers": [], "pbrs": [], "roes": [], "ret1m": []})
        if m.get("per") and 0 < m["per"] < 150:
            bkt["pers"].append(m["per"])
        if m.get("pbr") and m["pbr"] > 0:
            bkt["pbrs"].append(m["pbr"])
        if m.get("roe_pct") is not None:
            bkt["roes"].append(m["roe_pct"])
        if m.get("ret_1m_pct") is not None:
            bkt["ret1m"].append(m["ret_1m_pct"])

    def _median(lst):
        if not lst:
            return None
        s = sorted(lst)
        n = len(s)
        return round(s[n // 2] if n % 2 == 1 else (s[n // 2 - 1] + s[n // 2]) / 2, 2)

    sector_medians = {
        sg: {
            "median_per": _median(v["pers"]),
            "median_pbr": _median(v["pbrs"]),
            "median_roe": _median(v["roes"]),
            "median_ret_1m": _median(v["ret1m"]),
        }
        for sg, v in sector_buckets.items()
    }
    return items, sector_medians


# ==============================================================================
# 7. 리포트 후처리 품질 검증기(오탈자 교정 & 환각 doc_id 차단) · 메일 · Docs
# ==============================================================================
def sanitize_and_validate_report(report_text: str, valid_doc_ids: set[str]) -> str:
    """[개선 #2 & #6] 오탈자 교정 + 원장에 없는 허위/오매칭 doc_id 자동 경고 태깅"""
    cleaned = report_text.replace("(Clen)", "(Clean)").replace("Clen", "Clean")
    found_ids = set(re.findall(r"\b202[4-9]\d{10}\b", cleaned))
    unverified_ids = sorted(found_ids - valid_doc_ids)
    if unverified_ids:
        warn_box = (
            "\n\n> **[자동 감사 검증 경고]** 본문 중 수집 원장(`payload`) 외 접수번호가 감지되었습니다: "
            + ", ".join(f"`{x}`" for x in unverified_ids)
            + " — 해당 번호는 DART 원문 직접 확인이 필요합니다.\n"
        )
        cleaned += warn_box
    return cleaned


def update_google_doc(doc_id, text):
    if not doc_id:
        return
    try:
        if GCP_SA_JSON:
            from google.oauth2 import service_account
            creds = service_account.Credentials.from_service_account_info(
                json.loads(GCP_SA_JSON), scopes=["https://www.googleapis.com/auth/documents"]
            )
            docs_service = build("docs", "v1", credentials=creds)
        else:
            from google.colab import auth
            auth.authenticate_user()
            docs_service = build("docs", "v1")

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
        print(f"⚠️ [Google Docs 오류]: {e}")


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
        print("ℹ️ NAVER_APP_PASS 미입력 — 메일 발송 생략")
        return
    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = NAVER_EMAIL
        msg["To"] = RECEIVER_EMAIL
        msg.attach(MIMEText(body_text, "plain", "utf-8"))
        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
            server.login(NAVER_EMAIL, NAVER_APP_PASS)
            server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
        print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}")
    except Exception as e:
        print(f"❌ [네이버 메일 실패]: {e}")


def generate_ai_report(prompt: str, fallback_summary: str, api_key: str | None = None) -> str:
    resolved_key = (api_key or GEMINI_API_KEY or os.environ.get("GEMINI_API_KEY", "")).strip()
    if not resolved_key:
        return f"[경고] GEMINI_API_KEY 미설정 — 정량 원장 요약만 발송합니다.\n\n{fallback_summary}"

    client = genai.Client(api_key=resolved_key)
    last_err = None

    for model_name in GEMINI_MODEL_CANDIDATES:
        for attempt in range(1, 3):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.15),
                )
                text = getattr(resp, "text", None)
                if text and text.strip():
                    print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                    return text.strip()
            except Exception as e:
                last_err = e
                err_msg = str(e)
                print(f"⚠️ [{model_name}] 시도 {attempt} 실패: {err_msg}")
                if "404" in err_msg:
                    break
                if any(code in err_msg for code in ("429", "500", "503", "RESOURCE_EXHAUSTED", "UNAVAILABLE")):
                    time.sleep(1.5 * attempt)
                    continue
                time.sleep(1.0)

    return (
        "[주의] 모든 Gemini 모델 호출이 일시 실패하여 수집된 정량 원장 요약본을 자동 발송합니다.\n"
        f"- 마지막 오류: {last_err}\n\n{fallback_summary}"
    )


# ==============================================================================
# 8. 통합 무인 파이프라인 메인 실행부 (이중 트랙 판정 & 순환매 시뮬레이션 포함)
# ==============================================================================
def main():
    t0 = time.time()
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("DART_API_KEY 및 GEMINI_API_KEY 환경변수가 필요합니다.")

    print(f"🚀 [1/5] OpenDART 기업코드(일일캐시) 및 배당성장주 워치리스트 로드 ({NOW_KST})...")
    code_to_corp, _, _ = get_corp_map()
    watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·XML공시검증·목표가/비중이탈 점검 중...")
    core_records = []
    valid_doc_ids = set()

    for code, meta in CORE_AND_WATCHLIST.items():
        rt = fetch_kr_realtime(code)
        disc = fetch_dart_disclosures(
            code_to_corp.get(code, ""), stock_code=code, corp_name=meta["name"],
            bgn_de=D90_STR, page_count=15, verify_xml=True
        )
        for d in disc:
            if d.get("doc_id"):
                valid_doc_ids.add(d["doc_id"])

        tp = meta.get("target_price")
        gap_pct = safe_round((tp / rt["price"] - 1) * 100, 1) if (tp and rt.get("price")) else None
        lo_b, hi_b = meta["band"]
        cw = meta["cur_weight"]
        drift_status = "정상밴드내"
        if cw > hi_b:
            drift_status = f"상단이탈(+{cw - hi_b:.1f}%p_비중축소검토)"
        elif cw < lo_b and cw > 0:
            drift_status = f"하단이탈({cw - lo_b:.1f}%p_추가편입검토)"
        if tp and rt.get("price") and rt["price"] >= tp:
            drift_status += " | 목표가도달(차익실현·순환매검토)"

        true_red_flags = [d for d in disc if d.get("is_red_flag")]
        soft_alerts = [d for d in disc if "기계적경보" in d.get("audit_tag", "")]

        core_records.append({
            "ticker": code, "name": meta["name"], "sector": meta["sector"],
            "role": meta["role"], "cur_weight_pct": cw, "target_band_pct": meta["band"],
            "drift_status": drift_status, "track": meta["track"], "sc_est_pct": meta["sc_est_pct"],
            "metrics": rt,
            "target_price": tp,
            "upside_to_target_pct": gap_pct,
            "target_gap_label": f"{gap_pct:+.1f}%" if gap_pct is not None else "미설정",
            "true_red_flag_cnt": len(true_red_flags),
            "mechanical_alert_cnt": len(soft_alerts),
            "today_disclosures": [d for d in disc if d["is_today"]],
            "recent_disclosures": disc[:5]
        })

    print("🌍 [3/5] 6개국 주요 5선(개별 30종목) 배치 수집 및 섹터 중앙값 산출 중...")
    benchmarks_30, sector_medians = collect_benchmarks_30(code_to_corp)
    for b in benchmarks_30:
        for d in b.get("recent_disclosures", []):
            if d.get("doc_id"):
                valid_doc_ids.add(d["doc_id"])

    print("💰 [4/5] 배당성장주(우선주 스프레드 추세 + 글로벌 괴리) & 한·미 베이지안 신규 레이더 스캔 중...")
    div_groups = build_grouped_dividend_universe(watchlist, code_to_corp, sector_medians)
    for g in div_groups:
        for d in g.get("disclosures_30d", []):
            if d.get("doc_id"):
                valid_doc_ids.add(d["doc_id"])

    div_top15 = div_groups[:15]
    div_unusual = [g for g in div_groups if g["unusual_flags"]][:20]

    excluded_kr = set(CORE_AND_WATCHLIST.keys()) | {b["code"] for b in GLOBAL_BENCHMARKS_30 if b["country"] == "KR"}
    for w in watchlist:
        if w.get("market") == "KR":
            excluded_kr.add(w["ticker"])
            excluded_kr.add(w.get("parent_ticker", w["ticker"]))
    excluded_us = {b["ticker"].upper() for b in GLOBAL_BENCHMARKS_30 if b["country"] == "US"} | {
        w["ticker"].upper() for w in watchlist if w.get("market") == "US"
    }

    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)
    for r_grp in (kr_radar, us_radar):
        for bucket in ("daily", "weekly", "monthly"):
            for it in r_grp.get(bucket, []):
                for ev in it.get("events", []):
                    if ev.get("doc_id"):
                        valid_doc_ids.add(ev["doc_id"])

    payload = {
        "timestamp_kst": NOW_KST,
        "section1_core_and_watchlist_8": core_records,
        "section2_dividend_top15_grouped": div_top15,
        "section2_dividend_unusual_alerts": div_unusual,
        "section3_sector_medians": sector_medians,
        "section3_global_benchmarks_30_individual": benchmarks_30,
        "section4_new_radar_kr": kr_radar,
        "section4_new_radar_us": us_radar,
    }

    ledger_file = os.path.join(REPORT_DIR, f"evidence_ledger_{TODAY_STR}_{SESSION_SLOT}.json")
    with open(ledger_file, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)

    fallback_lines = [
        f"### 정량 수집 원장 요약 ({NOW_KST})",
        "- 코어·관찰 8종목: " + ", ".join(f"{c['name']}({c['metrics'].get('price')}원, {c['drift_status']})" for c in core_records),
        "- 배당성장 Top 5: " + ", ".join(f"{g['parent_name']}({g['final_score']}점)" for g in div_top15[:5]),
    ]
    fallback_summary = "\n".join(fallback_lines)

    print("🧠 [5/5] AI 버크셔 4인 거장(이중 트랙 판정) + 증거기반 감사관 통합 브리핑 생성 중...")
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자 증거기반 자산감사관이다.
절대 투자금액(원/달러 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 사용하라.

[엄격한 증거주의 규칙]:
1. 반드시 아래 JSON 원장 내 확정 수치와 해당 종목 객체 내부의 `doc_id`만 인용하라. 다른 종목의 `doc_id`를 교차 인용하거나 추측하지 마라.
2. 데이터 라벨(`per_label`, `div_label`, `target_gap_label`)에 표기된 대로 '적자', '무배당', '미설정', 'N/A(미제공)'를 명확히 구분하라.
3. 공시 검증 태그(`audit_tag`)가 '기계적경보(임직원보상용_자사주처분)'인 경우는 실질 Red Flag로 오인하지 말고 '정상(기계적경보 분리)'으로 표기하라.
4. 모든 핵심 분석 종목에는 **Track A (정통 거버넌스 등급: `COMPOUNDER_PASS` / `CONDITIONAL_PASS` / `GOVERNANCE_DISCOUNT`)**와 **Track B (특수상황·실전 액션: `STRONG_BUY` / `ACCUMULATE_DIP` / `HOLD_TRACK` / `TRIM_AT_TARGET` / `INVALIDATED_SELL`)**를 병기하라.

[기준 시각]: {NOW_KST}
[통합 수집 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 4개 섹션을 체계적으로 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑 (이중 트랙 & 순환매 점검)]
- 각 8종목의 현재가, 일간 등락률, PER/PBR/배당률, 목표가 괴리율(`target_gap_label`), 비중 이탈 상태(`drift_status`), 최근 공시(`doc_id`), Red Flag 여부(`정상 (Clean)` 등), 그리고 **Track A / Track B 판정**을 표로 제시하라.
- 목표가 도달 또는 밴드 상단 접근 코어 종목이 있다면, 관찰 4종목 및 배당성장 상위군 중 어디로 순환매(비중 이전)하는 것이 유리한지 비교 코멘트를 작성하라.

## 2. [배당성장주 유니버스 (보통주 기준 통합 분류 & 우선주 스프레드 추세 분석)]
- 우선주는 모회사 보통주 기준으로 통합하되, 보통주 대비 할인율, 초과 배당 스프레드, 그리고 **`spread_trend`(할인 확대/축소 추세)**가 돋보이는 종목을 강조하라.
- 통합 스코어 Top 12 종목표와 함께 `section2_dividend_unusual_alerts`의 특이점(실질 Red Flag vs 기계적 경보 분리, 글로벌 섹터 대비 저PBR 괴리 종목)을 정리하라.

## 3. [글로벌 6개국 주요 5선 — 섹터 중앙값 및 개별 30종목 전수 투자 분석]
- 먼저 `section3_sector_medians`를 요약한 뒤, **한국(5)·미국(5)·일본(5)·중국(5)·대만(5)·홍콩(5) 총 30개 개별 종목 전수**의 현재가, 1D/1M/6M 수익률, PER, Fwd PER, PBR, ROE, 배당률을 국가별 표로 제시하고 **30개 종목 각각의 핵심 코멘트(1~2줄)**를 작성하라.

## 4. [한·미 전 시장 미보유 신규 레이더 (베이지안 기저×트리거 일간·주간·월간 포착)]
- `section4_new_radar_kr`, `section4_new_radar_us`를 **일간(24h) / 주간(7d) / 월간(30d)** 단위로 구분하여 공시 근거(`doc_id`), 밸류에이션, 베이지안 결합 점수 및 **Track A / Track B 매수 적격성 등급**을 제시하라.
"""
    raw_report = generate_ai_report(prompt, fallback_summary)
    report_body = sanitize_and_validate_report(raw_report, valid_doc_ids)

    session_tag = "오전(10:00) 미장마감·국장장중" if SESSION_SLOT == "AM" else "저녁(22:00) 국장·아시아마감"
    elapsed = round(time.time() - t0, 1)
    full_report = (
        f"# 📊 [AI 버크셔 12시간 통합 감사 리포트 v4.0] {session_tag}\n"
        f"- **발송 시각:** {NOW_KST} (파이프라인 소요: {elapsed}초)\n\n"
        f"{report_body}"
    )

    report_file = os.path.join(REPORT_DIR, f"audit_report_{TODAY_STR}_{SESSION_SLOT}.md")
    with open(report_file, "w", encoding="utf-8") as f:
        f.write(full_report)

    update_google_doc(GOOGLE_DOC_ID, full_report)
    send_naver_email(f"[AI 버크셔 통합브리핑 v4.0] {NOW_DT.strftime('%m/%d %H:%M')} ({session_tag})", full_report)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {elapsed}초)")


if __name__ == "__main__":
    main()
