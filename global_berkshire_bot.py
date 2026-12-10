import os
import io
import re
import sys
import json
import time
import math
import zipfile
import smtplib
import logging
import argparse
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from concurrent.futures import ThreadPoolExecutor, as_completed
from google import genai
from google.genai import types

# yfinance 불필요한 404/delisted 콘솔 경고 억제
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 1. 환경 변수, API 엔드포인트 및 유효 모델 설정
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip() or "pakjuny@naver.com"
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip() or NAVER_EMAIL
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

# Google API 안내 기준 유효 모델 우선순위 (단종된 2.5-pro / 2.5-flash / 2.0-flash 완전 제거)
GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
    "gemini-3.8-pro",
]

DART_API_BASE = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://" + "m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"

SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit/4.2 (contact: pakjuny@naver.com)",
    "Accept": "application/json, text/plain, */*",
}
NAVER_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
    "Accept": "application/json",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D14_STR = (NOW_DT - timedelta(days=14)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

CACHE_DIR = "cache"
REPORTS_DIR = "reports"
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(REPORTS_DIR, exist_ok=True)

YF_SUFFIX_CACHE_PATH = os.path.join(CACHE_DIR, "kr_yf_suffix_cache.json")
PREF_HISTORY_PATH = os.path.join(CACHE_DIR, "pref_spread_history.json")

# ==============================================================================
# 2. 유니버스 정의: [축 1] 코어·관찰 8종목 & [축 2] 6개국 주요 5선(30종목)
# ==============================================================================
CORE_AND_WATCHLIST = {
    "016590": {"name": "신대양제지", "market": "KR", "exchange": "KOSPI", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업", "market": "KR", "exchange": "KOSDAQ", "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐", "target_price": None},
    "028100": {"name": "동아지질", "market": "KR", "exchange": "KOSPI", "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스", "market": "KR", "exchange": "KOSPI", "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어", "market": "KR", "exchange": "KOSPI", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "배당성장+자사주상폐", "target_price": None},
    "051370": {"name": "KZ정밀", "market": "KR", "exchange": "KOSDAQ", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI", "market": "KR", "exchange": "KOSPI", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스", "market": "KR", "exchange": "KOSPI", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "고배당성장+자사주소각", "target_price": None},
}

GLOBAL_BENCHMARKS_30 = [
    # 한국 (5)
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차", "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업", "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector": "전력기기"},
    # 미국 (5)
    {"country": "US", "ticker": "AAPL", "code": "AAPL", "name": "애플", "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA", "code": "NVDA", "name": "엔비디아", "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA", "code": "TSLA", "name": "테슬라", "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳", "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT", "code": "CAT", "name": "캐터필러", "sector": "인프라/중공업"},
    # 일본 (5)
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론", "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트", "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타", "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치", "sector": "전력인프라/IT"},
    # 중국 본토 (5)
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC", "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA", "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD", "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA", "sector": "전력기기"},
    # 대만 (5)
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC", "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍", "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)", "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭", "sector": "변압기/전력"},
    # 홍콩 (5)
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트", "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체", "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미", "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기", "sector": "전력/중공업"},
]

# 코스닥(KOSDAQ) 확인된 배당성장주 티커 집합 (.KS 404 오류 원천 차단용)
KNOWN_KOSDAQ_CODES = {
    "072870", "143160", "054040", "052330", "043370", "065710", "017480", "042500",
    "045100", "054800", "136540", "001540", "049520", "461300", "008370", "069510",
    "111710", "051370",
}

DEFAULT_DIVIDEND_WATCHLIST = [
    # 중국 홍콩상장 (6)
    {"ticker": "0762.HK", "yf_ticker": "0762.HK", "name": "China Unicom", "market": "CN", "exchange": "HKEX", "sector": "통신"},
    {"ticker": "1044.HK", "yf_ticker": "1044.HK", "name": "HengAn", "market": "CN", "exchange": "HKEX", "sector": "위생용품"},
    {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "exchange": "HKEX", "sector": "해운"},
    {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "exchange": "HKEX", "sector": "석유·가스"},
    {"ticker": "0135.HK", "yf_ticker": "0135.HK", "name": "Kunlun Energy", "market": "CN", "exchange": "HKEX", "sector": "LNG유틸리티"},
    {"ticker": "3988.HK", "yf_ticker": "3988.HK", "name": "Bank of China", "market": "CN", "exchange": "HKEX", "sector": "은행"},
    # 미국 (18)
    {"ticker": "GIS", "yf_ticker": "GIS", "name": "General Mills", "market": "US", "exchange": "NYSE", "sector": "식품"},
    {"ticker": "KHC", "yf_ticker": "KHC", "name": "Kraft Heinz", "market": "US", "exchange": "NASDAQ", "sector": "식품"},
    {"ticker": "VZ", "yf_ticker": "VZ", "name": "Verizon", "market": "US", "exchange": "NYSE", "sector": "통신"},
    {"ticker": "UPS", "yf_ticker": "UPS", "name": "UPS", "market": "US", "exchange": "NYSE", "sector": "물류"},
    {"ticker": "EIX", "yf_ticker": "EIX", "name": "Edison International", "market": "US", "exchange": "NYSE", "sector": "전력"},
    {"ticker": "PFE", "yf_ticker": "PFE", "name": "Pfizer", "market": "US", "exchange": "NYSE", "sector": "제약"},
    {"ticker": "MO", "yf_ticker": "MO", "name": "Altria", "market": "US", "exchange": "NYSE", "sector": "필수소비재"},
    {"ticker": "AMCR", "yf_ticker": "AMCR", "name": "Amcor", "market": "US", "exchange": "NYSE", "sector": "포장"},
    {"ticker": "CLX", "yf_ticker": "CLX", "name": "Clorox", "market": "US", "exchange": "NYSE", "sector": "생활용품"},
    {"ticker": "KMB", "yf_ticker": "KMB", "name": "Kimberly-Clark", "market": "US", "exchange": "NYSE", "sector": "생활용품"},
    {"ticker": "PRU", "yf_ticker": "PRU", "name": "Prudential Financial", "market": "US", "exchange": "NYSE", "sector": "보험"},
    {"ticker": "PEP", "yf_ticker": "PEP", "name": "PepsiCo", "market": "US", "exchange": "NASDAQ", "sector": "음료·스낵"},
    {"ticker": "HON", "yf_ticker": "HON", "name": "Honeywell", "market": "US", "exchange": "NASDAQ", "sector": "산업자동화"},
    {"ticker": "NKE", "yf_ticker": "NKE", "name": "Nike", "market": "US", "exchange": "NYSE", "sector": "소비재"},
    {"ticker": "HPQ", "yf_ticker": "HPQ", "name": "HP Inc.", "market": "US", "exchange": "NYSE", "sector": "IT하드웨어"},
    {"ticker": "PAYX", "yf_ticker": "PAYX", "name": "Paychex", "market": "US", "exchange": "NASDAQ", "sector": "소프트웨어"},
    {"ticker": "BMY", "yf_ticker": "BMY", "name": "Bristol Myers Squibb", "market": "US", "exchange": "NYSE", "sector": "제약"},
    {"ticker": "BBY", "yf_ticker": "BBY", "name": "Best Buy", "market": "US", "exchange": "NYSE", "sector": "유통"},
]

POSITIVE_TRIGGERS = (
    "공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주",
    "기업가치제고", "단일판매", "공급계약", "무상증자", "분할"
)
RED_FLAG_WORDS = (
    "유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자",
    "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분"
)
EMP_COMP_KEYWORDS = ("임직원", "성과급", "보상", "우리사주", "주식매수선택권", "상여")

session = requests.Session()


# ==============================================================================
# 3. 공통 유틸리티 및 캐시 헬퍼
# ==============================================================================
def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None


def load_json_file(path, default_val):
    try:
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return default_val


def save_json_file(path, data):
    try:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def load_dividend_watchlist():
    data = load_json_file("dividend_growth_watchlist.json", None)
    if isinstance(data, dict) and data.get("stocks"):
        return data["stocks"]
    if isinstance(data, list) and data:
        return data
    return DEFAULT_DIVIDEND_WATCHLIST


def resolve_kr_yf_symbol(code, exchange="", explicit_yf="", suffix_cache=None):
    """한국 6자리 종목코드의 정확한 Yahoo Finance 티커(.KS / .KQ) 결정"""
    if explicit_yf and (explicit_yf.endswith(".KS") or explicit_yf.endswith(".KQ")):
        return explicit_yf
    if suffix_cache and code in suffix_cache:
        return suffix_cache[code]
    ex_upper = (exchange or "").upper()
    if ex_upper == "KOSDAQ" or code in KNOWN_KOSDAQ_CODES:
        return f"{code}.KQ"
    return f"{code}.KS"


# ==============================================================================
# 4. 데이터 수집 모듈 (OpenDART + 네이버 금융 + yfinance + SEC EDGAR)
# ==============================================================================
def get_corp_map():
    """OpenDART 고유번호 매핑 (당일 로컬 캐시 우선 사용으로 속도 단축 및 오류 방어)"""
    cache_zip = os.path.join(CACHE_DIR, f"corpCode_{TODAY_STR}.zip")
    raw_bytes = None

    if os.path.exists(cache_zip) and os.path.getsize(cache_zip) > 10000:
        try:
            with open(cache_zip, "rb") as f:
                raw_bytes = f.read()
        except Exception:
            raw_bytes = None

    if raw_bytes is None and DART_API_KEY:
        try:
            res = session.get(
                f"{DART_API_BASE}/corpCode.xml",
                params={"crtfc_key": DART_API_KEY},
                timeout=25,
            )
            if res.status_code == 200 and len(res.content) > 10000:
                raw_bytes = res.content
                with open(cache_zip, "wb") as f:
                    f.write(raw_bytes)
        except Exception as e:
            print(f"⚠️ OpenDART corpCode 다운로드 경고: {e}")

    code_to_corp, corp_to_code, corp_to_name = {}, {}, {}
    if not raw_bytes:
        return code_to_corp, corp_to_code, corp_to_name

    try:
        with zipfile.ZipFile(io.BytesIO(raw_bytes)) as zf:
            root = ET.fromstring(zf.read("CORPCODE.xml"))
            for x in root.findall("list"):
                sc = (x.findtext("stock_code") or "").strip()
                cc = (x.findtext("corp_code") or "").strip()
                nm = (x.findtext("corp_name") or "").strip()
                if len(sc) == 6 and cc:
                    code_to_corp[sc] = cc
                    corp_to_code[cc] = sc
                    corp_to_name[sc] = nm
    except Exception as e:
        print(f"⚠️ OpenDART CORPCODE 파싱 경고: {e}")

    return code_to_corp, corp_to_code, corp_to_name


def fetch_kr_realtime(code):
    """네이버 금융 모바일 API 기반 실시간 현재가, 등락률, PER, PBR, 배당수익률 확보"""
    out = {
        "price": None,
        "chg_pct": None,
        "per": None,
        "pbr": None,
        "div_yield": None,
        "mcap_eok": None,
    }
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers=NAVER_HEADERS, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "")
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass

    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers=NAVER_HEADERS, timeout=8).json()
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = (
                str(item.get("value", ""))
                .replace(",", "")
                .replace("배", "")
                .replace("%", "")
                .replace("원", "")
                .replace("억", "")
                .strip()
            )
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
    return out


def fetch_yf_metrics(yf_ticker, allow_kr_fallback=False):
    """글로벌(US/JP/CN/TW/HK) 및 국내 보조 시세·수익률(1D/1M/6M)·밸류에이션 안전 확보"""
    out = {
        "resolved_ticker": yf_ticker,
        "price": None,
        "chg_1d_pct": None,
        "ret_1m_pct": None,
        "ret_6m_pct": None,
        "per": None,
        "fwd_per": None,
        "pbr": None,
        "roe_pct": None,
        "div_yield_pct": None,
        "payout_pct": None,
    }

    candidates = [yf_ticker]
    if allow_kr_fallback:
        if yf_ticker.endswith(".KS"):
            candidates.append(yf_ticker[:-3] + ".KQ")
        elif yf_ticker.endswith(".KQ"):
            candidates.append(yf_ticker[:-3] + ".KS")

    for cand in candidates:
        try:
            tk = yf.Ticker(cand)
            hist = tk.history(period="6mo", auto_adjust=True)
            if hist is None or hist.empty:
                continue

            out["resolved_ticker"] = cand
            c = hist["Close"].dropna()
            if len(c) >= 1:
                out["price"] = safe_round(c.iloc[-1], 2)
            if len(c) >= 2:
                out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
            if len(c) >= 21:
                out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
            if len(c) >= 2:
                out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)

            inf = {}
            try:
                inf = tk.info or {}
            except Exception:
                inf = {}

            if out["price"] is None:
                out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice"), 2)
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
            break
        except Exception:
            continue

    return out


def check_treasury_emp_comp(rcept_no):
    """자기주식처분 공시 원문 XML을 확인해 임직원 보상용 기계적 경보인지 판별"""
    if not DART_API_KEY or not rcept_no:
        return False
    cache_txt = os.path.join(CACHE_DIR, f"doc_{rcept_no}.txt")
    if os.path.exists(cache_txt):
        try:
            with open(cache_txt, "r", encoding="utf-8") as f:
                snippet = f.read()
            return any(k in snippet for k in EMP_COMP_KEYWORDS)
        except Exception:
            return False

    try:
        res = session.get(
            f"{DART_API_BASE}/document.xml",
            params={"crtfc_key": DART_API_KEY, "rcept_no": rcept_no},
            timeout=12,
        )
        if res.status_code == 200 and len(res.content) > 200:
            with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
                combined = []
                for name in zf.namelist()[:3]:
                    raw = zf.read(name).decode("utf-8", errors="ignore")
                    clean = re.sub(r"<[^>]+>", " ", raw)
                    combined.append(clean[:6000])
                text_out = " ".join(combined)[:12000]
                with open(cache_txt, "w", encoding="utf-8") as f:
                    f.write(text_out)
                return any(k in text_out for k in EMP_COMP_KEYWORDS)
    except Exception:
        pass
    return False


def fetch_dart_disclosures(corp_code, ticker="", corp_name="", bgn_de=D90_STR, page_count=20):
    items = []
    if not corp_code or not DART_API_KEY:
        return items
    try:
        dl = session.get(
            f"{DART_API_BASE}/list.json",
            params={
                "crtfc_key": DART_API_KEY,
                "corp_code": corp_code,
                "bgn_de": bgn_de,
                "end_de": TODAY_STR,
                "page_count": page_count,
            },
            timeout=12,
        ).json()
        if isinstance(dl, dict) and dl.get("status") == "000":
            for d in (dl.get("list") or []):
                rdt = (d.get("rcept_dt") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                is_pos = any(w in rnm for w in POSITIVE_TRIGGERS)
                raw_red = any(w in rnm for w in RED_FLAG_WORDS)
                mech_sep = False
                if raw_red and "자기주식처분" in rnm:
                    if check_treasury_emp_comp(rno):
                        raw_red = False
                        mech_sep = True

                items.append({
                    "ticker": ticker,
                    "corp_name": corp_name or d.get("corp_name", ""),
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_7d": (rdt >= D7_STR),
                    "is_positive": is_pos,
                    "is_red_flag": raw_red,
                    "is_mechanical_alert": mech_sep,
                    "url": f"{DART_VIEW_BASE}{rno}",
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 5. 한·미 전 시장 미보유 신규 레이더 (일간 / 주간 / 월간 포착)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    """OpenDART 최근 30일 전 상장사 공시 스캔 -> 보유·관찰·배당성장·벤치마크 제외 순수 신규 발굴"""
    radar_map = {}
    if not DART_API_KEY:
        return {"daily": [], "weekly": [], "monthly": []}

    for page in range(1, 7):
        try:
            res = session.get(
                f"{DART_API_BASE}/list.json",
                params={
                    "crtfc_key": DART_API_KEY,
                    "bgn_de": D30_STR,
                    "end_de": TODAY_STR,
                    "page_no": page,
                    "page_count": 100,
                },
                timeout=15,
            ).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                if len(sc) != 6 or sc in excluded_codes:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                    entry = radar_map.setdefault(
                        sc,
                        {
                            "ticker": sc,
                            "name": d.get("corp_name", ""),
                            "market": "KR",
                            "events": [],
                            "daily_cnt": 0,
                            "weekly_cnt": 0,
                            "monthly_cnt": 0,
                            "score": 0,
                        },
                    )
                    entry["events"].append({
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                    })
                    entry["monthly_cnt"] += 1
                    w_score = 3 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고", "대량보유")) else 1
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["score"] += w_score * 3
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["score"] += w_score * 2
                    else:
                        entry["score"] += w_score
        except Exception:
            break

    all_hits = list(radar_map.values())
    daily_top = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted(
        [x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0],
        key=lambda x: x["score"],
        reverse=True,
    )[:5]
    monthly_top = sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    seen_enrich = {}
    for group in (daily_top, weekly_top, monthly_top):
        for item in group:
            sc = item["ticker"]
            if sc not in seen_enrich:
                seen_enrich[sc] = fetch_kr_realtime(sc)
            m = seen_enrich[sc]
            bonus = 0
            if m.get("pbr") and m["pbr"] <= 0.6:
                bonus += 4
            if m.get("per") and 0 < m["per"] <= 10.0:
                bonus += 3
            if m.get("div_yield") and m["div_yield"] >= 4.0:
                bonus += 3
            item["bayesian_score"] = item["score"] + bonus
            item["metrics"] = m
            item["events"] = item["events"][:4]

    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def scan_us_new_radar(excluded_tickers):
    """SEC EDGAR 최근 30일 주요 이벤트 공시(SC 13D 행동주의, SC TO-T 공개매수, 8-K 자사주/증배) 스캔"""
    us_hits = {}
    queries = [
        ('"share repurchase" OR "tender offer"', "8-K,SC TO-T"),
        ('"activist" OR "beneficial ownership"', "SC 13D"),
    ]
    bgn_dash = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
    d7_dash = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")

    for q_str, forms in queries:
        try:
            r = session.get(
                SEC_SEARCH_URL,
                params={
                    "q": q_str,
                    "forms": forms,
                    "dateRange": "custom",
                    "startdt": bgn_dash,
                    "enddt": TODAY_DASH,
                },
                headers=SEC_HEADERS,
                timeout=15,
            )
            if r.status_code != 200 or not r.text.strip():
                time.sleep(0.3)
                continue
            data = r.json()
            for h in (data.get("hits", {}).get("hits") or [])[:35]:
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
                entry = us_hits.setdefault(
                    tkr,
                    {
                        "ticker": tkr,
                        "name": disp_name,
                        "market": "US",
                        "events": [],
                        "daily_cnt": 0,
                        "weekly_cnt": 0,
                        "monthly_cnt": 0,
                        "score": 0,
                    },
                )
                entry["events"].append({"date": fdt, "title": f"SEC {fm}", "doc_id": h.get("_id", "")})
                entry["monthly_cnt"] += 1
                if fdt >= (NOW_DT - timedelta(days=1)).strftime("%Y-%m-%d"):
                    entry["daily_cnt"] += 1
                    entry["score"] += 6
                elif fdt >= d7_dash:
                    entry["weekly_cnt"] += 1
                    entry["score"] += 3
                else:
                    entry["score"] += 1
            time.sleep(0.25)
        except Exception:
            time.sleep(0.3)

    all_us = list(us_hits.values())
    daily_us = sorted([x for x in all_us if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:4]
    weekly_us = sorted(
        [x for x in all_us if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0],
        key=lambda x: x["score"],
        reverse=True,
    )[:4]
    monthly_us = sorted(all_us, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:4]

    enriched = {}
    for grp in (daily_us, weekly_us, monthly_us):
        for item in grp:
            tkr = item["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_metrics(tkr, allow_kr_fallback=False)
            item["metrics"] = enriched[tkr]
            item["events"] = item["events"][:3]

    return {"daily": daily_us, "weekly": weekly_us, "monthly": monthly_us}


# ==============================================================================
# 6. 배당성장주 우선주 -> 보통주 통합 분류 및 배당 우위 가산점 산출 엔진
# ==============================================================================
def build_grouped_dividend_universe(watchlist, code_to_corp, corp_to_name):
    suffix_cache = load_json_file(YF_SUFFIX_CACHE_PATH, {})
    prev_pref_history = load_json_file(PREF_HISTORY_PATH, {})
    new_pref_history = dict(prev_pref_history)

    kr_meta_map = {}
    parent_kr_codes = set()
    for item in watchlist:
        if item.get("market") == "KR":
            sc = item["ticker"]
            p_sc = item.get("parent_ticker", sc)
            parent_kr_codes.add(p_sc)
            kr_meta_map[sc] = item

    all_kr_codes = set(kr_meta_map.keys()) | parent_kr_codes
    kr_metrics_cache = {}

    def _fetch_kr_bundle(sc):
        meta = kr_meta_map.get(sc, {})
        rt = fetch_kr_realtime(sc)
        yf_sym = resolve_kr_yf_symbol(
            sc,
            exchange=meta.get("exchange", ""),
            explicit_yf=meta.get("yf_ticker", ""),
            suffix_cache=suffix_cache,
        )
        need_fallback = (rt.get("price") is None)
        yf_m = fetch_yf_metrics(yf_sym, allow_kr_fallback=need_fallback)
        if yf_m.get("price") is not None and yf_m.get("resolved_ticker"):
            suffix_cache[sc] = yf_m["resolved_ticker"]
        cname = meta.get("name") or corp_to_name.get(sc, "")
        disc = fetch_dart_disclosures(
            code_to_corp.get(sc, ""),
            ticker=sc,
            corp_name=cname,
            bgn_de=D30_STR,
            page_count=10,
        )
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    save_json_file(YF_SUFFIX_CACHE_PATH, suffix_cache)

    us_cn_items = [item for item in watchlist if item.get("market") != "KR"]
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker") or it["ticker"], False): it["ticker"] for it in us_cn_items}
        for fut in as_completed(futs):
            tkr = futs[fut]
            global_metrics_cache[tkr] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item.get("market", "KR")
        tkr = item["ticker"]
        p_tkr = item.get("parent_ticker", tkr)
        p_name = item.get("parent_name", item.get("name", tkr))
        is_pref = bool(item.get("is_preferred", False))

        grp = grouped.setdefault(
            p_tkr,
            {
                "parent_ticker": p_tkr,
                "parent_name": p_name,
                "market": mkt,
                "sector": item.get("sector", ""),
                "common_metrics": {},
                "preferred_variants": [],
                "disclosures_30d": [],
                "unusual_flags": [],
            },
        )

        if mkt == "KR":
            bundle = kr_metrics_cache.get(tkr, {})
            rt, yf_m = bundle.get("rt", {}), bundle.get("yf", {})
            price = rt.get("price") or yf_m.get("price")
            dy = rt.get("div_yield") if rt.get("div_yield") is not None else yf_m.get("div_yield_pct")
            chg_1d = rt.get("chg_pct") if rt.get("chg_pct") is not None else yf_m.get("chg_1d_pct")

            if not grp["common_metrics"]:
                p_bundle = kr_metrics_cache.get(p_tkr, {})
                p_rt, p_yf = p_bundle.get("rt", {}), p_bundle.get("yf", {})
                grp["common_metrics"] = {
                    "price": p_rt.get("price") or p_yf.get("price"),
                    "chg_1d_pct": p_rt.get("chg_pct") if p_rt.get("chg_pct") is not None else p_yf.get("chg_1d_pct"),
                    "ret_1m_pct": p_yf.get("ret_1m_pct"),
                    "ret_6m_pct": p_yf.get("ret_6m_pct"),
                    "per": p_rt.get("per") or p_yf.get("per"),
                    "pbr": p_rt.get("pbr") or p_yf.get("pbr"),
                    "roe_pct": p_yf.get("roe_pct"),
                    "div_yield_pct": p_rt.get("div_yield") if p_rt.get("div_yield") is not None else p_yf.get("div_yield_pct"),
                }
                grp["disclosures_30d"] = p_bundle.get("disc", [])[:4]

            if is_pref:
                c_price = grp["common_metrics"].get("price")
                c_dy = grp["common_metrics"].get("div_yield_pct")
                discount_pct = safe_round((1 - price / c_price) * 100, 1) if (price and c_price) else None
                dy_spread = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None
                bonus_pts = 0.0
                if dy_spread and dy_spread > 0:
                    bonus_pts += dy_spread * 3.0
                if discount_pct and discount_pct > 0:
                    bonus_pts += discount_pct * 0.1
                bonus_pts = min(10.0, round(bonus_pts, 1))

                trend_label = "신규측정"
                if discount_pct is not None:
                    prev_d = prev_pref_history.get(tkr, {}).get("discount_pct")
                    if prev_d is not None:
                        diff = round(discount_pct - prev_d, 1)
                        if diff >= 1.0:
                            trend_label = f"할인확대(+{diff}%p)"
                        elif diff <= -1.0:
                            trend_label = f"할인축소({diff}%p)"
                        else:
                            trend_label = "보합유지"
                    new_pref_history[tkr] = {"discount_pct": discount_pct, "updated_at": TODAY_DASH}

                grp["preferred_variants"].append({
                    "ticker": tkr,
                    "name": item.get("name", tkr),
                    "price": price,
                    "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy,
                    "common_discount_pct": discount_pct,
                    "div_yield_spread_pct": dy_spread,
                    "spread_trend": trend_label,
                    "pref_bonus_score": bonus_pts,
                })
        else:
            gm = global_metrics_cache.get(tkr, {})
            grp["common_metrics"] = gm

        cm = grp["common_metrics"]
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            grp["unusual_flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in grp["disclosures_30d"]:
            if d.get("is_today"):
                grp["unusual_flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                grp["unusual_flags"].append(f"RedFlag:{d['title']}")
            elif d.get("is_mechanical_alert"):
                grp["unusual_flags"].append(f"기계적경보분리:{d['title']}")

    save_json_file(PREF_HISTORY_PATH, new_pref_history)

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
# 7. 6개국 주요 5선 (개별 30종목) 전수 분석 데이터 수집
# ==============================================================================
def collect_benchmarks_30(code_to_corp):
    def _worker(b):
        ym = fetch_yf_metrics(b["ticker"], allow_kr_fallback=False)
        disc = []
        if b["country"] == "KR":
            rt = fetch_kr_realtime(b["code"])
            if rt.get("price"):
                ym["price"] = rt["price"]
            if rt.get("chg_pct") is not None:
                ym["chg_1d_pct"] = rt["chg_pct"]
            if rt.get("per"):
                ym["per"] = rt["per"]
            if rt.get("pbr"):
                ym["pbr"] = rt["pbr"]
            if rt.get("div_yield") is not None:
                ym["div_yield_pct"] = rt["div_yield"]
            disc = fetch_dart_disclosures(
                code_to_corp.get(b["code"], ""),
                ticker=b["code"],
                corp_name=b["name"],
                bgn_de=D30_STR,
                page_count=5,
            )[:3]
        return {**b, "metrics": ym, "recent_disclosures": disc}

    with ThreadPoolExecutor(max_workers=10) as ex:
        return list(ex.map(_worker, GLOBAL_BENCHMARKS_30))


# ==============================================================================
# 8. Gemini AI 브리핑 생성기 (신규 모델 자동 라우팅 + 동적 모델 탐색 + 정량 폴백)
# ==============================================================================
def resolve_active_models(client):
    """고정 우선순위 모델 + API가 현재 제공하는 활성 Gemini 모델 자동 병합"""
    candidates = list(GEMINI_MODEL_CANDIDATES)
    try:
        for m in client.models.list():
            name = getattr(m, "name", "") or ""
            methods = getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or []
            short_name = name.replace("models/", "")
            if "gemini" in short_name and ("generateContent" in methods or not methods):
                if any(skip in short_name for skip in ("embedding", "imagen", "veo", "tts", "audio", "2.0", "2.5", "1.5")):
                    continue
                if short_name not in candidates:
                    candidates.append(short_name)
    except Exception:
        pass
    return candidates


def build_quant_fallback_report(payload, last_err):
    """모든 Gemini 모델 호출이 일시 불가할 때도 메일 발송이 중단되지 않도록 정량 감사 리포트 생성"""
    lines = [
        "> ⚠️ **안내:** Gemini API 일시적 수요 폭주(503) 또는 모델 응답 지연으로 **증거기반 정량 원장 리포트(Quant Fallback)** 모드로 자동 전환되었습니다.",
        f"> - 참고 사유: `{str(last_err)[:180]}`",
        "",
        "## 1. [코어 보유 4종 & 지정 관찰 4종 정량 점검표]",
        "| 종목명 (티커) | 역할 | 현재가 | 등락률(1D) | PER | PBR | 배당률 | 목표가 괴리 | 최근 공시(doc_id) |",
        "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |",
    ]
    for item in payload.get("section1_core_and_watchlist_8", []):
        m = item.get("metrics", {})
        discs = ", ".join([f"{d['title']}({d['doc_id']})" for d in item.get("recent_disclosures", [])[:2]]) or "없음"
        gap = f"{item['upside_to_target_pct']:+.1f}%" if item.get("upside_to_target_pct") is not None else "N/A"
        lines.append(
            f"| **{item['name']}** ({item['ticker']}) | {item['role']} | {m.get('price', 'N/A')} | "
            f"{m.get('chg_pct', 'N/A')}% | {m.get('per', 'N/A')} | {m.get('pbr', 'N/A')} | "
            f"{m.get('div_yield', 'N/A')}% | {gap} | {discs} |"
        )

    lines.extend([
        "",
        "## 2. [배당성장주 통합 스코어 Top 12]",
        "| 순위 | 모회사(티커) | 시장 | 현재가 | PER | PBR | 배당률 | 기본점수 | 우선주가산 | 총점 |",
        "| ---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for idx, g in enumerate(payload.get("section2_dividend_top15_grouped", [])[:12], 1):
        cm = g.get("common_metrics", {})
        lines.append(
            f"| {idx} | **{g['parent_name']}** ({g['parent_ticker']}) | {g['market']} | {cm.get('price', 'N/A')} | "
            f"{cm.get('per', 'N/A')} | {cm.get('pbr', 'N/A')} | {cm.get('div_yield_pct', 'N/A')}% | "
            f"{g.get('base_score')} | +{g.get('pref_bonus')} | **{g.get('final_score')}** |"
        )

    lines.extend([
        "",
        "## 3. [6개국 주요 5선 — 개별 30종목 정량 현황]",
        "| 국가 | 종목명 (티커) | 섹터 | 현재가 | 1D | 1M | 6M | PER | PBR | 배당률 |",
        "| :---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for b in payload.get("section3_global_benchmarks_30_individual", []):
        m = b.get("metrics", {})
        lines.append(
            f"| {b['country']} | **{b['name']}** ({b['ticker']}) | {b['sector']} | {m.get('price', 'N/A')} | "
            f"{m.get('chg_1d_pct', 'N/A')}% | {m.get('ret_1m_pct', 'N/A')}% | {m.get('ret_6m_pct', 'N/A')}% | "
            f"{m.get('per', 'N/A')} | {m.get('pbr', 'N/A')} | {m.get('div_yield_pct', 'N/A')}% |"
        )

    return "\n".join(lines)


def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    model_list = resolve_active_models(client)

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자 증거기반 감사관이다.
절대 투자금액(원/달러 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 사용하라.
데이터가 None인 항목은 추정하지 말고 'N/A'로 표기하라.
특히 한국형 특수상황·고배당 가치주는 [Track A: 정통 거버넌스 등급]과 [Track B: 특수상황·배당 방어 실행 판정]의 이중 트랙(Dual-Track)으로 균형 있게 평가하라.

[실행 모드]: {payload.get("run_mode", "daily")}
[기준 시각]: {NOW_KST}
[통합 수집 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 4개 섹션을 빠짐없이 체계적으로 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑]
- 각 8종목의 현재가, 일간 등락률, 목표가(예: F&F홀딩스 17,290원) 괴리율, 최근 공시(접수번호 `doc_id` 반드시 원장 그대로 명시) 및 Red Flag 점검 결과를 표와 핵심 코멘트(4인 거장 관점)로 제시하라.
- 임직원 보상용 자사주 처분으로 분리된 `is_mechanical_alert: true` 건은 실질 Red Flag와 구분해 정상(기계적경보 분리)으로 판정하라.

## 2. [배당성장주 유니버스 (보통주 기준 통합 분류 & 우선주 배당 우위 분석)]
- 우선주는 모회사 보통주(예: 현대차, LG, LG전자, CJ제일제당, 대상, 금호석유, 코오롱인더) 기준으로 통합 분류하여 중복을 제거하되, 보통주 대비 우선주의 **할인율·스프레드 추세(`spread_trend`)와 초과 배당수익률(배당 우위 가산점)**이 돋보이는 종목을 강조하라.
- 통합 스코어 상위 Top 12 종목표와 함께, 당일 급등락(±4% 이상)·금일 공시·Red Flag가 발생한 **배당성장주 특이점(Unusual Alerts)**을 전수 요약하라.

## 3. [글로벌 6개국 주요 5선 — 개별 30종목 전수 투자 분석]
- 국가별 평균 지표만으로 끝내지 말고, **한국(5)·미국(5)·일본(5)·중국(5)·대만(5)·홍콩(5) 총 30개 개별 종목 전수**에 대해 현재가, 1D/1M/6M 수익률, PER, PBR, ROE, 배당수익률을 국가별 표로 제시하고, **30개 종목 각각의 핵심 밸류에이션·모멘텀 투자 코멘트(1~2줄)**를 반드시 작성하라.

## 4. [한·미 전 시장 미보유 신규 레이더 (일간 · 주간 · 월간 추천 포착)]
- 기존 보유·관찰·배당성장·벤치마크 종목이 모두 제외된 순수 신규 포착 종목(`section4_new_radar_kr`, `section4_new_radar_us`)을 **일간(24h) / 주간(7d) / 월간(30d)** 단위로 구분하여 공시 근거(`doc_id`)와 밸류에이션, AI 버크셔의 매수 검토 의견을 제시하라.
"""

    last_err = None
    for model_name in model_list:
        for attempt in range(1, 3):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.2),
                )
                text = getattr(resp, "text", None)
                if text and text.strip():
                    print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                    return text.strip(), model_name
            except Exception as e:
                last_err = e
                err_str = str(e)
                print(f"⚠️ 모델 {model_name} 호출 실패 (시도 {attempt}): {err_str[:220]}")
                # 404(모델 없음/단종)는 재시도 없이 즉시 다음 모델로 전환
                if "404" in err_str or "NOT_FOUND" in err_str:
                    break
                # 429/503 일시 과부하는 백오프 대기 후 재시도
                time.sleep(2.0 * attempt)

    print("⚠️ 모든 Gemini 모델 호출 불가 -> 정량 감사 폴백(QUANT_FALLBACK) 모드로 전환합니다.")
    return build_quant_fallback_report(payload, last_err), "QUANT_FALLBACK"


# ==============================================================================
# 9. Google Docs 동기화 및 네이버 메일 발송
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id or not GCP_SA_JSON:
        return
    try:
        from google.oauth2 import service_account
        from googleapiclient.discovery import build

        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON),
            scopes=["https://" + "www.googleapis.com/auth/documents"],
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
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise ValueError("❌ NAVER_APP_PASS 시크릿이 등록되지 않아 메일을 발송할 수 없습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=25) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}")


# ==============================================================================
# 10. 통합 실행 파이프라인 (CLI --mode 지원)
# ==============================================================================
def run_audit(requested_mode="daily"):
    t0 = time.time()
    mode = (requested_mode or "daily").strip().lower()
    if mode not in ("daily", "weekly", "monthly"):
        mode = "daily"

    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("❌ DART_API_KEY 및 GEMINI_API_KEY 환경변수가 필요합니다.")

    print(f"⚙️ 실행 모드 확정: 요청='{requested_mode}' -> 적용='{mode}' | 기준시각: {NOW_KST}")
    print("🚀 [1/5] OpenDART 기업코드 및 배당성장주 워치리스트 로드 중...")
    code_to_corp, _, corp_to_name = get_corp_map()
    watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·공시·목표가 괴리율 점검 중...")
    core_records = []
    for code, meta in CORE_AND_WATCHLIST.items():
        rt = fetch_kr_realtime(code)
        disc = fetch_dart_disclosures(
            code_to_corp.get(code, ""),
            ticker=code,
            corp_name=meta["name"],
            bgn_de=D90_STR,
            page_count=15,
        )
        tp = meta.get("target_price")
        gap_pct = safe_round((tp / rt["price"] - 1) * 100, 1) if (tp and rt.get("price")) else None
        core_records.append({
            "ticker": code,
            "name": meta["name"],
            "role": meta["role"],
            "track": meta["track"],
            "metrics": rt,
            "target_price": tp,
            "upside_to_target_pct": gap_pct,
            "today_disclosures": [d for d in disc if d["is_today"]],
            "recent_disclosures": disc[:5],
        })

    print("🌍 [3/5] 6개국 주요 5선(개별 30종목) 전수 데이터 수집 중...")
    benchmarks_30 = collect_benchmarks_30(code_to_corp)

    print("💰 [4/5] 배당성장주 통합 스코어링 & 한·미 전 시장 신규 레이더 스캔 중...")
    div_groups = build_grouped_dividend_universe(watchlist, code_to_corp, corp_to_name)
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

    payload = {
        "run_mode": mode,
        "timestamp_kst": NOW_KST,
        "section1_core_and_watchlist_8": core_records,
        "section2_dividend_top15_grouped": div_top15,
        "section2_dividend_unusual_alerts": div_unusual,
        "section3_global_benchmarks_30_individual": benchmarks_30,
        "section4_new_radar_kr": kr_radar,
        "section4_new_radar_us": us_radar,
    }

    ts_file = NOW_DT.strftime("%Y%m%d_%H%M%S")
    ledger_path = os.path.join(REPORTS_DIR, f"berkshire_audit_{mode}_{ts_file}.json")
    save_json_file(ledger_path, payload)
    print(f"💾 수집 원장 저장 완료: {ledger_path}")

    print("🧠 [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 통합 브리핑 생성 중...")
    report_body, used_model = generate_ai_report(payload)

    session_tag = "아침(08:30) 미장마감·국장개장전" if NOW_DT.hour < 14 else "저녁(20:30) 국장·아시아마감"
    mode_badge = mode.upper()
    full_report = (
        f"# 📊 [AI 버크셔 통합 감사 리포트 | {mode_badge}] {session_tag}\n"
        f"- **발송 시각:** {NOW_KST} | **생성 엔진:** `{used_model}`\n\n"
        f"{report_body}"
    )

    md_path = os.path.join(REPORTS_DIR, f"berkshire_audit_{mode}_{ts_file}.md")
    try:
        with open(md_path, "w", encoding="utf-8") as f:
            f.write(full_report)
        print(f"📝 마크다운 리포트 저장 완료: {md_path}")
    except Exception as e:
        print(f"⚠️ 마크다운 저장 경고: {e}")

    update_google_doc(GOOGLE_DOC_ID, full_report)
    send_naver_email(
        f"[AI 버크셔 통합브리핑|{mode_badge}] {NOW_DT.strftime('%m/%d %H:%M')} ({session_tag})",
        full_report,
    )
    print(f"🎉 전체 파이프라인 정상 완료! (총 소요시간: {time.time() - t0:.1f}초)")


def main():
    parser = argparse.ArgumentParser(description="AI Berkshire Global Audit Bot")
    parser.add_argument(
        "--mode",
        type=str,
        default=os.environ.get("RUN_MODE", "daily"),
        help="실행 모드 (daily / weekly / monthly)",
    )
    args = parser.parse_args()
    run_audit(args.mode)


if __name__ == "__main__":
    main()
