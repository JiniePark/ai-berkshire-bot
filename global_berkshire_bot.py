import os
import io
import re
import html
import json
import time
import math
import zipfile
import smtplib
import logging
import threading
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from googleapiclient.discovery import build
from google import genai
from google.genai import types

logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 1. 환경변수 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = (os.environ.get("NAVER_EMAIL") or os.environ.get("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PASS = (os.environ.get("NAVER_APP_PASS") or os.environ.get("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()
DRY_RUN        = os.environ.get("DRY_RUN", "false").strip().lower() == "true"
GITHUB_RUN_ID  = os.environ.get("GITHUB_RUN_ID", "local").strip()

CACHE_DIR  = "cache"
REPORT_DIR = "reports"

DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"
FRED_CSV_BASE  = "https://" + "fred.stlouisfed.org/graph/fredgraph.csv?id="

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/9.0 (pakjuny@naver.com)"}
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-2.5-flash",
    "gemini-2.5-flash-lite",
    "gemini-2.5-pro",
]

# ==============================================================================
# 2. 마스터 유니버스 정의 (7대 매크로 · 코어/관찰 8 · 10권역 ETF · 8개국 업종대표주)
# ==============================================================================
MACRO_SERIES = [
    {"code": "BAMLH0A0HYM2",   "name": "미 하이일드 스프레드 (OAS)",   "unit": "%p", "digits": 2},
    {"code": "BAMLH0A0HYM2EY", "name": "미 하이일드 실효수익률",       "unit": "%",  "digits": 2},
    {"code": "VIXCLS",         "name": "CBOE VIX 변동성 지수",         "unit": "",   "digits": 2},
    {"code": "T10Y2Y",         "name": "미 장단기 금리차 (10Y-2Y)",    "unit": "%p", "digits": 2},
    {"code": "DGS10",          "name": "미 국채 10년물 명목금리",      "unit": "%",  "digits": 2},
    {"code": "DFII10",         "name": "미 10년물 실질금리 (TIPS)",    "unit": "%",  "digits": 2},
    {"code": "NFCI",           "name": "시카고연준 금융상황지수",      "unit": "",   "digits": 2},
]

CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유",  "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+배당성향40%"},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+지배구조개선"},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주신탁"},
}

REGION_ETFS = [
    {"region": "한국 (KR)",           "ticker": "EWY",  "name": "iShares MSCI South Korea"},
    {"region": "미국 (US)",           "ticker": "SPY",  "name": "SPDR S&P 500"},
    {"region": "일본 (JP)",           "ticker": "EWJ",  "name": "iShares MSCI Japan"},
    {"region": "중국 본토 (CN)",      "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만 (TW)",           "ticker": "EWT",  "name": "iShares MSCI Taiwan"},
    {"region": "홍콩 (HK)",           "ticker": "EWH",  "name": "iShares MSCI Hong Kong"},
    {"region": "신흥-베트남 (VN)",    "ticker": "VNM",  "name": "VanEck Vietnam"},
    {"region": "신흥-인도 (IN)",      "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "신흥-남미 (LATAM)",   "ticker": "ILF",  "name": "iShares Latin America 40"},
    {"region": "신흥-동남아 (ASEAN)", "ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
]

GLOBAL_SECTOR_UNIVERSE = [
    # 한국 (KR)
    {"country": "KR", "sector": "반도체",        "name": "삼성전자",          "ticker": "005930.KS", "curr": "KRW"},
    {"country": "KR", "sector": "전력기기·원전", "name": "HD현대일렉트릭",    "ticker": "267260.KS", "curr": "KRW"},
    {"country": "KR", "sector": "기계·로봇",     "name": "레인보우로보틱스",  "ticker": "277810.KQ", "curr": "KRW"},
    {"country": "KR", "sector": "조선·해양",     "name": "HD한국조선해양",    "ticker": "009540.KS", "curr": "KRW"},
    {"country": "KR", "sector": "방위산업",      "name": "한화에어로스페이스","ticker": "012450.KS", "curr": "KRW"},
    {"country": "KR", "sector": "자동차",        "name": "기아",              "ticker": "000270.KS", "curr": "KRW"},
    # 미국 (US)
    {"country": "US", "sector": "반도체",        "name": "NVIDIA",            "ticker": "NVDA",      "curr": "USD"},
    {"country": "US", "sector": "AI·소프트웨어", "name": "Alphabet",          "ticker": "GOOGL",     "curr": "USD"},
    {"country": "US", "sector": "에너지·정유",   "name": "Exxon Mobil",       "ticker": "XOM",       "curr": "USD"},
    {"country": "US", "sector": "금융·은행",     "name": "JPMorgan Chase",    "ticker": "JPM",       "curr": "USD"},
    {"country": "US", "sector": "헬스케어",      "name": "UnitedHealth",      "ticker": "UNH",       "curr": "USD"},
    {"country": "US", "sector": "방위산업",      "name": "Lockheed Martin",   "ticker": "LMT",       "curr": "USD"},
    # 일본 (JP)
    {"country": "JP", "sector": "건설·인프라",   "name": "Taisei Corp",       "ticker": "1801.T",    "curr": "JPY"},
    {"country": "JP", "sector": "해운·물류",     "name": "Nippon Yusen",      "ticker": "9101.T",    "curr": "JPY"},
    {"country": "JP", "sector": "종합상사",      "name": "Mitsubishi Corp",   "ticker": "8058.T",    "curr": "JPY"},
    {"country": "JP", "sector": "은행·금융지주", "name": "Mitsubishi UFJ",    "ticker": "8306.T",    "curr": "JPY"},
    {"country": "JP", "sector": "기계·로봇",     "name": "FANUC",             "ticker": "6954.T",    "curr": "JPY"},
    # 중국 본토 (CN)
    {"country": "CN", "sector": "2차전지·배터리","name": "CATL",              "ticker": "300750.SZ", "curr": "CNY"},
    {"country": "CN", "sector": "철강·비철금속", "name": "Zijin Mining",      "ticker": "601899.SS", "curr": "CNY"},
    {"country": "CN", "sector": "조선·해양",     "name": "China CSSC",        "ticker": "600150.SS", "curr": "CNY"},
    {"country": "CN", "sector": "음식료·필수소비","name": "Kweichow Moutai",  "ticker": "600519.SS", "curr": "CNY"},
    {"country": "CN", "sector": "자동차",        "name": "BYD",               "ticker": "002594.SZ", "curr": "CNY"},
    # 대만 (TW)
    {"country": "TW", "sector": "건설·인프라",   "name": "Highwealth Const",  "ticker": "2542.TW",   "curr": "TWD"},
    {"country": "TW", "sector": "인프라·리츠",   "name": "Farglory Land",     "ticker": "5522.TW",   "curr": "TWD"},
    {"country": "TW", "sector": "AI·소프트웨어", "name": "Quanta Computer",   "ticker": "2382.TW",   "curr": "TWD"},
    {"country": "TW", "sector": "반도체",        "name": "TSMC",              "ticker": "2330.TW",   "curr": "TWD"},
    {"country": "TW", "sector": "화장품·뷰티",   "name": "Chlitina Holding",  "ticker": "4137.TW",   "curr": "TWD"},
    # 홍콩 (HK)
    {"country": "HK", "sector": "항공·여행",     "name": "Cathay Pacific",    "ticker": "0293.HK",   "curr": "HKD"},
    {"country": "HK", "sector": "화학·정유",     "name": "CNOOC (HK)",        "ticker": "0883.HK",   "curr": "HKD"},
    {"country": "HK", "sector": "음식료·필수소비","name": "China Res Beer",   "ticker": "0291.HK",   "curr": "HKD"},
    {"country": "HK", "sector": "철강·비철금속", "name": "Zijin Mining (HK)", "ticker": "2899.HK",   "curr": "HKD"},
    # 베트남 (VN)
    {"country": "VN", "sector": "인프라·리츠",   "name": "Vinhomes",          "ticker": "VHM.VN",    "curr": "VND"},
    {"country": "VN", "sector": "음식료·필수소비","name": "Vinamilk",         "ticker": "VNM.VN",    "curr": "VND"},
    {"country": "VN", "sector": "조선·해양",     "name": "Hai An Transport",  "ticker": "HAH.VN",    "curr": "VND"},
    {"country": "VN", "sector": "제지·포장",     "name": "Dong Hai Ben Tre",  "ticker": "DHC.VN",    "curr": "VND"},
    {"country": "VN", "sector": "소매·유통",     "name": "Mobile World Inv",  "ticker": "MWG.VN",    "curr": "VND"},
    # 인도 (IN)
    {"country": "IN", "sector": "방위산업",      "name": "Hindustan Aero",    "ticker": "HAL.NS",    "curr": "INR"},
    {"country": "IN", "sector": "은행·금융지주", "name": "HDFC Bank",         "ticker": "HDFCBANK.NS","curr": "INR"},
    {"country": "IN", "sector": "IT·소프트웨어", "name": "Tata Consultancy",  "ticker": "TCS.NS",    "curr": "INR"},
]

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "자기주식처분")

# ==============================================================================
# 3. 스레드 안전 세션, 메모리 캐시 및 공통 유틸리티
# ==============================================================================
_thread_local = threading.local()
_CACHE_LOCK = threading.Lock()
_YF_MEM_CACHE = {}
_KR_RT_MEM_CACHE = {}
_FIN_AUDIT_MEM_CACHE = {}

def get_session():
    sess = getattr(_thread_local, "session", None)
    if sess is None:
        sess = requests.Session()
        retry = Retry(total=2, backoff_factor=0.4, status_forcelist=[429, 500, 502, 503, 504])
        adapter = HTTPAdapter(max_retries=retry, pool_connections=12, pool_maxsize=12)
        sess.mount("https://", adapter)
        sess.mount("http://", adapter)
        _thread_local.session = sess
    return sess

def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None

def parse_num(raw):
    try:
        if raw is None:
            return None
        s = re.sub(r"[^0-9.\-]", "", str(raw))
        return float(s) if s not in ("", "-", ".") else None
    except Exception:
        return None

def fmt_num(val, suffix="", digits=2, signed=False):
    if val is None:
        return "N/A"
    if isinstance(val, int) and digits == 0:
        return f"{val:+,}{suffix}" if signed else f"{val:,}{suffix}"
    fmt_str = f"{{:{'+' if signed else ''},.{digits}f}}{{}}"
    return fmt_str.format(val, suffix)

def make_stock_link(label, ticker):
    """국내 종목(6자리 또는 6자리.KS/.KQ)은 네이버 증권, 해외 종목은 야후 파이낸스로 정확히 연결"""
    clean = str(ticker).strip()
    kr_match = re.match(r"^(\d{6})(?:\.(?:KS|KQ))?$", clean, re.IGNORECASE)
    if kr_match:
        kr_code = kr_match.group(1)
        return f"[{label}](https://finance.naver.com/item/main.naver?code={kr_code})"
    return f"[{label}](https://finance.yahoo.com/quote/{clean})"

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            items = data.get("stocks") or data.get("watchlist") or []
            if items:
                return items, data.get("schema_version", "2.0")
        if isinstance(data, list) and data:
            return data, "list"
    raise FileNotFoundError(f"워치리스트 파일을 찾을 수 없거나 비어 있습니다: {filepath}")

# ==============================================================================
# 4. FRED 7대 거시지표 수집 및 기관 국면·액션 시그널 진단
# ==============================================================================
def fetch_fred_series(meta):
    code = meta["code"]
    sess = get_session()
    vals = []
    try:
        resp = sess.get(f"{FRED_CSV_BASE}{code}", timeout=12)
        if resp.status_code == 200 and "," in resp.text:
            for line in resp.text.splitlines()[1:]:
                parts = line.split(",")
                if len(parts) >= 2 and parts[1].strip() not in ("", "."):
                    v = parse_num(parts[1])
                    if v is not None:
                        vals.append((parts[0].strip(), v))
    except Exception:
        pass

    latest = vals[-1][1] if len(vals) >= 1 else None
    d1 = safe_round(latest - vals[-2][1], 2) if len(vals) >= 2 else None
    w1 = safe_round(latest - vals[-6][1], 2) if len(vals) >= 6 else None
    m1 = safe_round(latest - vals[-22][1], 2) if len(vals) >= 22 else None
    m6 = safe_round(latest - vals[-126][1], 2) if len(vals) >= 126 else None

    return {
        "code": code,
        "name": meta["name"],
        "unit": meta["unit"],
        "latest": safe_round(latest, 2),
        "chg_1d": d1,
        "chg_1w": w1,
        "chg_1m": m1,
        "chg_6m": m6,
        "as_of": vals[-1][0] if vals else "N/A",
    }

def collect_macro_dashboard():
    with ThreadPoolExecutor(max_workers=7) as ex:
        rows = list(ex.map(fetch_fred_series, MACRO_SERIES))

    by_code = {r["code"]: r for r in rows}
    vix = (by_code.get("VIXCLS") or {}).get("latest")
    hy = (by_code.get("BAMLH0A0HYM2") or {}).get("latest")
    nfci = (by_code.get("NFCI") or {}).get("latest")
    t10y2y = (by_code.get("T10Y2Y") or {}).get("latest")

    degraded = sum(1 for r in rows if r["latest"] is None)
    stress_pts = 0
    if vix is not None and vix >= 25.0:
        stress_pts += 2
    elif vix is not None and vix >= 20.0:
        stress_pts += 1
    if hy is not None and hy >= 4.5:
        stress_pts += 2
    elif hy is not None and hy >= 3.5:
        stress_pts += 1
    if nfci is not None and nfci > 0.0:
        stress_pts += 1
    if t10y2y is not None and t10y2y < 0.0:
        stress_pts += 1

    if stress_pts >= 4:
        regime = "DEFENSIVE (방어·현금비중 확대)"
    elif stress_pts <= 1:
        regime = "RISK_ON (확장·적극적 가치매수)"
    else:
        regime = "NEUTRAL (중립·선별 대응)"

    for r in rows:
        c = r["code"]
        lv = r["latest"]
        m1 = r["chg_1m"]
        if lv is None:
            r["signal"] = "CAUTION_WATCH"
            r["note"] = "데이터 지연 수신 (폴백 모니터링)"
        elif c == "BAMLH0A0HYM2":
            r["signal"] = "STRESS_ALERT" if lv >= 4.5 else ("CAUTION_WATCH" if lv >= 3.5 else "NORMAL_FLOW")
            r["note"] = f"1개월 {fmt_num(m1, '%p', 2, True)} 변동, 신용 스프레드 경계 수준 점검"
        elif c == "BAMLH0A0HYM2EY":
            r["signal"] = "STRESS_ALERT" if lv >= 8.5 else ("CAUTION_WATCH" if lv >= 7.0 else "NORMAL_FLOW")
            r["note"] = f"실효수익률 {fmt_num(lv, '%')}, 한계기업 차환 조달비용 압박 모니터링"
        elif c == "VIXCLS":
            r["signal"] = "STRESS_ALERT" if lv >= 25.0 else ("CAUTION_WATCH" if lv >= 20.0 else "NORMAL_FLOW")
            r["note"] = f"VIX {fmt_num(lv)} ({'경계 국면 상회' if lv >= 20 else '안정권 유지'})"
        elif c == "T10Y2Y":
            r["signal"] = "STRESS_ALERT" if lv < 0.0 else ("CAUTION_WATCH" if lv < 0.25 else "NORMAL_FLOW")
            r["note"] = f"장단기차 {fmt_num(lv, '%p', 2, True)} ({'정상 우상향' if lv >= 0 else '역전 경계'})"
        elif c == "DGS10":
            r["signal"] = "STRESS_ALERT" if lv >= 4.8 else ("CAUTION_WATCH" if lv >= 4.3 else "NORMAL_FLOW")
            r["note"] = f"명목 10년물 {fmt_num(lv, '%')}, 장기 할인율 및 밸류에이션 기준점"
        elif c == "DFII10":
            r["signal"] = "STRESS_ALERT" if lv >= 2.3 else ("CAUTION_WATCH" if lv >= 1.9 else "NORMAL_FLOW")
            r["note"] = f"실질금리 {fmt_num(lv, '%')}, 실질 자본비용 및 성장주 멀티플 제약 강도"
        elif c == "NFCI":
            r["signal"] = "STRESS_ALERT" if lv > 0.2 else ("CAUTION_WATCH" if lv > 0.0 else "NORMAL_FLOW")
            r["note"] = f"NFCI {fmt_num(lv, '', 2, True)} ({'금융여건 완화적' if lv < 0 else '유동성 긴축 전환'})"

    return {"regime": regime, "degraded_count": degraded, "indicators": rows}

# ==============================================================================
# 5. 실시간 시세 & OpenDART 재무제표 정밀 감사 (이상치 필터 + 3Q/2Q 연율화 보정)
# ==============================================================================
def get_corp_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"corp_code_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict) and len(cached) > 1000:
                return cached
        except Exception:
            pass

    sess = get_session()
    for _ in range(2):
        res = sess.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        res.raise_for_status()
        if res.content[:2] == b"PK":
            with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
                root = ET.fromstring(zf.read("CORPCODE.xml"))
            mapping = {
                (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
                for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
            }
            try:
                for fn in os.listdir(CACHE_DIR):
                    if fn.startswith("corp_code_") and fn != os.path.basename(cache_path):
                        os.remove(os.path.join(CACHE_DIR, fn))
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(mapping, f, ensure_ascii=False)
            except Exception:
                pass
            return mapping
        time.sleep(1.5)
    raise RuntimeError(f"OpenDART corpCode.xml ZIP 수신 실패: {res.text[:200]}")

def fetch_kr_realtime(code):
    with _CACHE_LOCK:
        if code in _KR_RT_MEM_CACHE:
            return dict(_KR_RT_MEM_CACHE[code])

    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    headers = {"User-Agent": "Mozilla/5.0"}
    sess = get_session()
    try:
        basic = sess.get(f"{NAVER_M_BASE}/{code}/basic", headers=headers, timeout=8).json()
        p = parse_num(basic.get("closePrice"))
        if p is not None and p > 0:
            out["price"] = int(p)
        out["chg_pct"] = safe_round(parse_num(basic.get("fluctuationsRatio")), 2)
    except Exception:
        pass

    dps_fallback = None
    try:
        integ = sess.get(f"{NAVER_M_BASE}/{code}/integration", headers=headers, timeout=8).json()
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

    with _CACHE_LOCK:
        _KR_RT_MEM_CACHE[code] = dict(out)
    return out

def fetch_yf_metrics(yf_ticker, is_etf=False):
    cache_key = (yf_ticker, is_etf)
    with _CACHE_LOCK:
        if cache_key in _YF_MEM_CACHE:
            return dict(_YF_MEM_CACHE[cache_key])

    out = {
        "price": None, "chg_1d_pct": None, "ret_1w_pct": None, "ret_1m_pct": None,
        "ret_6m_pct": None, "ret_1y_pct": None, "per": None, "pbr": None,
        "roe_pct": None, "div_yield_pct": None
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="1y", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                out["price"] = safe_round(closes.iloc[-1], 2)
            if len(closes) >= 2 and closes.iloc[-2] > 0:
                out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2)
            if len(closes) >= 6 and closes.iloc[-6] > 0:
                out["ret_1w_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-6] - 1) * 100, 2)
            if len(closes) >= 22 and closes.iloc[-22] > 0:
                out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2)
            if len(closes) >= 126 and closes.iloc[-126] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2)
            if len(closes) >= 200 and closes.iloc[0] > 0:
                out["ret_1y_pct"] = safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2)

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
                if roe_val is not None and -85.0 <= roe_val <= 85.0:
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

    with _CACHE_LOCK:
        _YF_MEM_CACHE[cache_key] = dict(out)
    return out

def fetch_dart_financial_audit(corp_code):
    """OpenDART 최근 확정 재무제표 기반 부채비율·OPM·ROE 실측 감사 및 이상치(±85% 초과) 차단"""
    default_out = {"debt_ratio_pct": None, "opm_pct": None, "roe_pct": None, "audit_basis": "N/A"}
    if not corp_code:
        return default_out

    with _CACHE_LOCK:
        if corp_code in _FIN_AUDIT_MEM_CACHE:
            return dict(_FIN_AUDIT_MEM_CACHE[corp_code])

    sess = get_session()
    cur_yr = NOW_DT.year
    candidates = [
        (str(cur_yr - 1), "11011"),
        (str(cur_yr),     "11014"),
        (str(cur_yr),     "11012"),
        (str(cur_yr - 2), "11011"),
    ]

    for bsns_year, reprt_code in candidates:
        for fs_div in ("CFS", "OFS"):
            try:
                res = sess.get(f"{DART_API_BASE}/fnlttSinglAcntAll.json", params={
                    "crtfc_key": DART_API_KEY,
                    "corp_code": corp_code,
                    "bsns_year": bsns_year,
                    "reprt_code": reprt_code,
                    "fs_div": fs_div,
                }, timeout=12).json()
                if not isinstance(res, dict) or res.get("status") != "000":
                    continue
                rows = res.get("list") or []
                if not rows:
                    continue

                liab = equity = rev = op_inc = ni = None
                ni_is_cumulative = True

                for row in rows:
                    acct_id = (row.get("account_id") or "").strip()
                    acct_nm = (row.get("account_nm") or "").replace(" ", "")
                    cur_val = parse_num(row.get("thstrm_amount"))
                    add_val = parse_num(row.get("thstrm_add_amount"))

                    if liab is None and ("Liabilities" == acct_id or acct_id.endswith("_Liabilities") or acct_nm == "부채총계"):
                        liab = cur_val
                    if equity is None and ("Equity" == acct_id or acct_id.endswith("_Equity") or acct_nm in ("자본총계", "지배기업소유주지분")):
                        equity = cur_val
                    if rev is None and ("Revenue" in acct_id or acct_nm in ("매출액", "영업수익", "수익(매출액)")):
                        rev = add_val if add_val is not None else cur_val
                    if op_inc is None and ("OperatingIncomeLoss" in acct_id or acct_nm in ("영업이익", "영업이익(손실)")):
                        op_inc = add_val if add_val is not None else cur_val
                    if ni is None and ("ProfitLoss" in acct_id or acct_nm in ("당기순이익", "당기순이익(손실)", "분기순이익", "반기순이익")):
                        if add_val is not None:
                            ni = add_val
                            ni_is_cumulative = True
                        elif cur_val is not None:
                            ni = cur_val
                            ni_is_cumulative = False

                debt_ratio = safe_round((liab / equity) * 100, 1) if (liab is not None and equity and equity > 0) else None
                if debt_ratio is not None and not (0 <= debt_ratio <= 2000):
                    debt_ratio = None

                opm = safe_round((op_inc / rev) * 100, 1) if (op_inc is not None and rev and rev > 0) else None
                if opm is not None and not (-85.0 <= opm <= 85.0):
                    opm = None

                roe = None
                if ni is not None and equity and equity > 0:
                    if reprt_code == "11014":
                        ann_mult = (4.0 / 3.0) if ni_is_cumulative else 4.0
                    elif reprt_code == "11012":
                        ann_mult = 2.0 if ni_is_cumulative else 4.0
                    else:
                        ann_mult = 1.0
                    roe_cand = safe_round(((ni * ann_mult) / equity) * 100, 1)
                    if roe_cand is not None and -85.0 <= roe_cand <= 85.0:
                        roe = roe_cand

                if any(v is not None for v in (debt_ratio, opm, roe)):
                    rep_label = {"11011": "사업", "11014": "3Q", "11012": "반기"}.get(reprt_code, reprt_code)
                    out = {
                        "debt_ratio_pct": debt_ratio,
                        "opm_pct": opm,
                        "roe_pct": roe,
                        "audit_basis": f"{bsns_year}.{rep_label}({fs_div})",
                    }
                    with _CACHE_LOCK:
                        _FIN_AUDIT_MEM_CACHE[corp_code] = dict(out)
                    return out
            except Exception:
                continue

    with _CACHE_LOCK:
        _FIN_AUDIT_MEM_CACHE[corp_code] = dict(default_out)
    return default_out

def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    if not corp_code:
        return []
    items = []
    sess = get_session()
    try:
        dl = sess.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code,
            "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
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
                    "url": f"{DART_VIEW_BASE}{rno}" if rno else "",
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                })
    except Exception:
        pass
    return items

# ==============================================================================
# 6. 코어·관찰 8종목 + 글로벌 10권역 ETF·8개국 업종 로테이션 + 배당/우선주 + 한·미 레이더
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        fin = fetch_dart_financial_audit(corp_code)
        disc = fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        latest = disc[0] if disc else None
        disc_link = f"[{latest['title'][:22]}]({latest['url']})" if latest else "최근 90일 주요공시 없음"

        opm = fin["opm_pct"]
        debt = fin["debt_ratio_pct"]
        roe = fin["roe_pct"] if fin["roe_pct"] is not None else yf_m["roe_pct"]
        pbr = rt["pbr"] or yf_m["pbr"]
        per = rt["per"] or yf_m["per"]
        dy = rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"]

        has_rf = len(red_flags) > 0
        if has_rf or (opm is not None and opm < 0) or (debt is not None and debt >= 150.0):
            signal = "FINANCIAL_CAUTION"
        elif "코어" in meta["group"] and (pbr is not None and pbr <= 0.55) and (dy is not None and dy >= 3.0):
            signal = "ACCUMULATE"
        elif "코어" in meta["group"]:
            signal = "STRONG_HOLD"
        elif (pbr is not None and pbr <= 0.65) and (dy is not None and dy >= 4.5):
            signal = "WATCH_ENTRY"
        else:
            signal = "WATCH"

        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "signal": signal,
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "opm_pct": opm,
            "debt_ratio_pct": debt,
            "audit_basis": fin["audit_basis"],
            "div_yield_pct": dy,
            "has_red_flag": has_rf,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": latest,
            "disclosure_link": disc_link,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))

def collect_region_etfs():
    def _fetch_region_etf(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        r1m = m["ret_1m_pct"]
        r6m = m["ret_6m_pct"]
        pe = m["per"]
        if (r1m is not None and r1m >= 2.0) and (r6m is not None and r6m >= 5.0) and (pe is None or pe <= 22.0):
            signal = "OVERWEIGHT"
        elif (r1m is not None and r1m <= -3.0) and (r6m is not None and r6m < 0.0):
            signal = "UNDERWEIGHT_CAUTION"
        else:
            signal = "NEUTRAL_HOLD"
        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "ret_1y_pct": m["ret_1y_pct"],
            "per": pe,
            "div_yield_pct": m["div_yield_pct"],
            "signal": signal,
        }
    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))

def collect_global_sector_and_gems():
    """8개국 업종 로테이션(1M) 진단 및 업종별 대표 가치우량주 Top 12 선별 + 액션 시그널 부여"""
    def _fetch_one(item):
        m = fetch_yf_metrics(item["ticker"])
        per, pbr, roe, dy = m["per"], m["pbr"], m["roe_pct"], m["div_yield_pct"]
        s_per = max(0.0, min(10.0, (20.0 - per) * 0.7)) if (per and 0 < per <= 20.0) else 2.0
        s_roe = max(0.0, min(10.0, roe * 0.35)) if (roe and roe > 0) else 2.0
        s_div = max(0.0, min(6.0, dy * 0.85)) if (dy and dy > 0) else 1.0
        s_pbr = 4.0 if (pbr and pbr <= 1.2) else (2.5 if (pbr and pbr <= 2.5) else 1.0)
        alpha = round(s_per + s_roe + s_div + s_pbr, 2)

        if alpha >= 19.0 and (per is not None and per <= 13.0) and (roe is not None and roe >= 12.0):
            signal = "ACCUMULATE"
        elif alpha >= 15.0:
            signal = "WATCH_ENTRY"
        else:
            signal = "HOLD_WATCH"

        return {
            **item,
            "price": m["price"],
            "ret_1m_pct": m["ret_1m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "alpha_score": alpha,
            "signal": signal,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        rows = list(ex.map(_fetch_one, GLOBAL_SECTOR_UNIVERSE))

    sec_map = {}
    for r in rows:
        if r["ret_1m_pct"] is not None:
            sec_map.setdefault(r["sector"], []).append(r)

    sector_perf = []
    for sec, items in sec_map.items():
        avg_1m = safe_round(sum(x["ret_1m_pct"] for x in items) / len(items), 2)
        leader = max(items, key=lambda x: x["ret_1m_pct"])
        sector_perf.append({
            "sector": sec,
            "avg_1m_pct": avg_1m,
            "leader_country": leader["country"],
            "leader_name": leader["name"],
            "leader_ret_1m": leader["ret_1m_pct"],
        })
    sector_perf.sort(key=lambda x: x["avg_1m_pct"], reverse=True)
    top5_sectors = sector_perf[:5]
    bottom3_sectors = sorted(sector_perf[-3:], key=lambda x: x["avg_1m_pct"]) if len(sector_perf) >= 3 else []

    valid_gems = [r for r in rows if r["price"] is not None and r["per"] is not None and r["roe_pct"] is not None]
    valid_gems.sort(key=lambda x: x["alpha_score"], reverse=True)

    selected = []
    seen_tkrs = set()
    for req_country in ("JP", "US", "CN"):
        for g in valid_gems:
            if g["country"] == req_country and g["ticker"] not in seen_tkrs:
                selected.append(g)
                seen_tkrs.add(g["ticker"])
                break
    for g in valid_gems:
        if len(selected) >= 12:
            break
        if g["ticker"] not in seen_tkrs:
            selected.append(g)
            seen_tkrs.add(g["ticker"])

    selected.sort(key=lambda x: x["alpha_score"], reverse=True)
    return {
        "top5_sectors": top5_sectors,
        "bottom3_sectors": bottom3_sectors,
        "gems_top12": selected,
    }

def build_dividend_and_pref_analysis(watchlist, code_to_corp):
    kr_yf_map = {}
    for it in watchlist:
        if it["market"] == "KR":
            kr_yf_map[it["ticker"]] = it.get("yf_ticker") or f"{it['ticker']}.KS"
            p_tkr = it.get("parent_ticker", it["ticker"])
            if p_tkr not in kr_yf_map:
                kr_yf_map[p_tkr] = f"{p_tkr}.KS"

    kr_cache = {}
    def _fetch_kr_div(sc):
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(kr_yf_map.get(sc, f"{sc}.KS"))
        if yf_m["price"] is None:
            alt = f"{sc}.KQ" if kr_yf_map.get(sc, "").endswith(".KS") else f"{sc}.KS"
            yf_m = fetch_yf_metrics(alt)
        fin = fetch_dart_financial_audit(corp_code)
        disc = fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, fin, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, fin, disc in ex.map(_fetch_kr_div, kr_yf_map.keys()):
            kr_cache[sc] = {"rt": rt, "yf": yf_m, "fin": fin, "disc": disc}

    non_kr = [it for it in watchlist if it["market"] != "KR"]
    global_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker") or it["ticker"]): it["ticker"] for it in non_kr}
        for fut in as_completed(futs):
            global_cache[futs[fut]] = fut.result()

    grouped = {}
    pref_spread_list = []

    for it in watchlist:
        mkt = it["market"]
        tkr = it["ticker"]
        p_tkr = it.get("parent_ticker", tkr)
        p_name = it.get("parent_name", it["name"])
        is_pref = bool(it.get("is_preferred", False)) or it.get("track") == "PREF_SPREAD"

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": it.get("sector", ""),
            "eval_profile": it.get("eval_profile", "") if not is_pref else "KR_OPERATING",
            "is_held": bool(it.get("is_held", False)),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "flags": []
        })

        if it.get("is_held"):
            grp["is_held"] = True
        if not is_pref and it.get("eval_profile"):
            grp["eval_profile"] = it["eval_profile"]

        if mkt == "KR":
            if not grp["common_metrics"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pyf, pfin = pb.get("rt", {}), pb.get("yf", {}), pb.get("fin", {})
                grp["common_metrics"] = {
                    "price": prt.get("price") or pyf.get("price"),
                    "ret_1m_pct": pyf.get("ret_1m_pct"),
                    "ret_6m_pct": pyf.get("ret_6m_pct"),
                    "per": prt.get("per") or pyf.get("per"),
                    "pbr": prt.get("pbr") or pyf.get("pbr"),
                    "roe_pct": pfin.get("roe_pct") if pfin.get("roe_pct") is not None else pyf.get("roe_pct"),
                    "opm_pct": pfin.get("opm_pct"),
                    "debt_ratio_pct": pfin.get("debt_ratio_pct"),
                    "div_yield_pct": prt.get("div_yield") if prt.get("div_yield") is not None else pyf.get("div_yield_pct"),
                }
                grp["disclosures_30d"] = pb.get("disc", [])[:3]

            if is_pref:
                b = kr_cache.get(tkr, {})
                brt, byf = b.get("rt", {}), b.get("yf", {})
                p_price = brt.get("price") or byf.get("price")
                p_dy = brt.get("div_yield") if brt.get("div_yield") is not None else byf.get("div_yield_pct")
                c_price = grp["common_metrics"].get("price")
                c_dy = grp["common_metrics"].get("div_yield_pct")
                disc_pct = safe_round((1 - p_price / c_price) * 100, 1) if (p_price and c_price and c_price > 0) else None
                dy_sprd = safe_round(p_dy - c_dy, 2) if (p_dy is not None and c_dy is not None) else None
                bonus = 0.0
                if dy_sprd and dy_sprd > 0:
                    bonus += dy_sprd * 2.5
                if disc_pct and disc_pct > 0:
                    bonus += disc_pct * 0.06
                bonus = min(10.0, round(bonus, 1))
                grp["preferred_variants"].append({
                    "ticker": tkr, "name": it["name"], "div_yield_pct": p_dy,
                    "discount_pct": disc_pct, "dy_spread_pct": dy_sprd, "bonus": bonus
                })
                if p_price and c_price and disc_pct is not None:
                    pref_spread_list.append({
                        "pref_ticker": tkr,
                        "pref_name": it["name"],
                        "common_name": p_name,
                        "common_price": c_price,
                        "pref_price": p_price,
                        "discount_pct": disc_pct,
                        "pref_dy": p_dy,
                        "dy_spread": dy_sprd,
                        "signal": "ACCUMULATE (초과할인)" if disc_pct >= 35.0 else "WATCH_ENTRY (적정할인)",
                    })
        else:
            grp["common_metrics"] = global_cache.get(tkr, {})

    scored = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr, per, dy, roe = cm.get("pbr"), cm.get("per"), cm.get("div_yield_pct"), cm.get("roe_pct")
        debt = cm.get("debt_ratio_pct")
        prof = g.get("eval_profile", "")

        if prof in ("FINANCIAL", "HOLDCO_ASSET"):
            s_pbr = 22.0 if (pbr and pbr <= 0.35) else (19.0 if (pbr and pbr <= 0.50) else (15.0 if (pbr and pbr <= 0.75) else (10.0 if (pbr and pbr <= 1.00) else 5.0)))
            s_per = 15.0 if (per and per <= 6.0) else (12.0 if (per and per <= 9.0) else (9.0 if (per and per <= 13.0) else (6.0 if (per and per <= 18.0) else 3.0)))
            s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(23.0, round(roe * 1.4, 1)) if (roe and roe > 0) else 12.0
        elif prof == "US_DIV_GROWTH":
            s_pbr = 15.0 if (pbr and pbr <= 1.50) else (12.0 if (pbr and pbr <= 3.00) else (9.0 if (pbr and pbr <= 6.00) else 6.0))
            s_per = 18.0 if (per and per <= 12.0) else (15.0 if (per and per <= 16.0) else (11.0 if (per and per <= 22.0) else 6.0))
            s_div = min(42.0, round(dy * 5.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(25.0, round(roe * 1.0, 1)) if (roe and roe > 0) else 12.5
        else:
            s_pbr = 20.0 if (pbr and pbr <= 0.35) else (17.0 if (pbr and pbr <= 0.50) else (14.0 if (pbr and pbr <= 0.80) else (10.0 if (pbr and pbr <= 1.20) else 5.0)))
            s_per = 15.0 if (per and per <= 6.0) else (12.0 if (per and per <= 10.0) else (9.0 if (per and per <= 15.0) else (6.0 if (per and per <= 22.0) else 3.0)))
            s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(25.0, round(roe * 1.2, 1)) if (roe and roe > 0) else 12.5

        has_rf = False
        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            if d.get("is_red_flag"):
                has_rf = True
                g["flags"].append(f"RedFlag:{d['title']}")

        rf_penalty = -5.0 if has_rf else 0.0
        base_score = round(max(0.0, s_pbr + s_per + s_div + s_roe + rf_penalty), 1)
        pref_bonus = max([pv["bonus"] for pv in g["preferred_variants"]], default=0.0)

        if g["is_held"]:
            g["flags"].append("코어·관찰보유")
        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")

        final_sc = round(base_score + pref_bonus, 1)
        g["base_score"] = base_score
        g["pref_bonus"] = pref_bonus
        g["final_score"] = final_sc
        g["score_30"] = round(final_sc * 0.3, 1)
        g["flags"] = list(dict.fromkeys(g["flags"]))

        # 배당성장 유니버스 액션 시그널 부여
        if has_rf or (prof != "FINANCIAL" and debt is not None and debt >= 180.0):
            g["signal"] = "FINANCIAL_CAUTION"
        elif final_sc >= 78.0:
            g["signal"] = "ACCUMULATE"
        elif g["is_held"] or final_sc >= 68.0:
            g["signal"] = "STRONG_HOLD"
        else:
            g["signal"] = "WATCH_ENTRY"

        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)

    os.makedirs(REPORT_DIR, exist_ok=True)
    hist_path = os.path.join(REPORT_DIR, "rank_history.json")
    prev_ranks = {}
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                prev_ranks = json.load(f)
        except Exception:
            prev_ranks = {}

    new_ranks = {}
    for idx, g in enumerate(scored, 1):
        tkr = g["parent_ticker"]
        new_ranks[tkr] = idx
        if tkr not in prev_ranks:
            g["rank_delta"] = "NEW"
        else:
            diff = prev_ranks[tkr] - idx
            g["rank_delta"] = f"+{diff}" if diff > 0 else str(diff)

    if not DRY_RUN:
        try:
            with open(hist_path, "w", encoding="utf-8") as f:
                json.dump(new_ranks, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    pref_spread_list.sort(key=lambda x: (x["discount_pct"] or 0), reverse=True)
    return scored[:15], pref_spread_list[:8], len(watchlist), len(grouped)

def scan_kr_new_radar(excluded_codes, code_to_corp):
    radar_map = {}
    sess = get_session()
    for page in range(1, 7):
        try:
            res = sess.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D7_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname or "리츠" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc, "name": cname, "events": [],
                        "daily_cnt": 0, "weekly_cnt": 0, "score": 0
                    })
                    entry["events"].append({
                        "date": rdt, "title": rnm, "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}" if rno else ""
                    })
                    entry["weekly_cnt"] += 1
                    w_pts = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3 if "대량보유" in rnm else 2)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["score"] += w_pts * 2
                    else:
                        entry["score"] += w_pts
        except Exception:
            break

    hits = list(radar_map.values())
    top_candidates = sorted(hits, key=lambda x: (x["score"], x["weekly_cnt"]), reverse=True)[:6]
    for it in top_candidates:
        sc = it["ticker"]
        m = fetch_kr_realtime(sc)
        fa = fetch_dart_financial_audit(code_to_corp.get(sc, ""))
        it["metrics"] = m
        it["fin_audit"] = fa
        it["events"].sort(key=lambda e: e["date"], reverse=True)
        it["events"] = it["events"][:3]
        top_ev = it["events"][0] if it["events"] else None
        it["disclosure_link"] = f"[{top_ev['title'][:22]}]({top_ev['url']})" if top_ev else "N/A"
        it["cycle_label"] = "일간" if it["daily_cnt"] > 0 else "주간"

        opm = fa.get("opm_pct")
        debt = fa.get("debt_ratio_pct")
        pbr = m.get("pbr")
        if (opm is not None and opm < 0) or (debt is not None and debt >= 150.0):
            it["signal"] = "FINANCIAL_CAUTION"
            it["rec_weight"] = "0.0% (편입 배제)"
        elif (pbr is not None and pbr <= 0.65) and (opm is not None and opm >= 5.0):
            it["signal"] = "ACCUMULATE"
            it["rec_weight"] = "신규 2~5% 편입권장"
        else:
            it["signal"] = "WATCH"
            it["rec_weight"] = "0.0% (관망 0%)"
    return top_candidates

def extract_us_ticker(src):
    tickers = src.get("tickers") or []
    if tickers and str(tickers[0]).strip():
        return str(tickers[0]).strip().upper()
    for dn in (src.get("display_names") or []):
        for cand in re.findall(r"\(([A-Z]{1,5}(?:-[A-Z])?)\)", str(dn)):
            if cand != "CIK":
                return cand
    return ""

def scan_us_new_radar(excluded_tickers):
    us_hits = {}
    sess = get_session()
    try:
        resp = sess.get(SEC_SEARCH_URL, params={
            "q": '"tender offer" OR "activist" OR "share repurchase"',
            "forms": "SC 13D,SC TO-T",
            "dateRange": "custom",
            "startdt": D7_DASH,
            "enddt": TODAY_DASH,
        }, headers=SEC_HEADERS, timeout=12).json()
        for h in ((resp.get("hits") or {}).get("hits") or [])[:25]:
            src = h.get("_source") or {}
            tkr = extract_us_ticker(src)
            if not tkr or tkr in excluded_tickers or tkr in us_hits or len(us_hits) >= 5:
                continue
            names = src.get("display_names") or [tkr]
            yf_m = fetch_yf_metrics(tkr)
            adsh = str(src.get("adsh", "")).strip()
            form_type = src.get("form", "")
            pbr = yf_m["pbr"]
            sig = "WATCH_ENTRY" if ("TO-T" in form_type or (pbr is not None and pbr <= 1.2)) else "WATCH"
            us_hits[tkr] = {
                "ticker": tkr,
                "name": str(names[0]).split("(")[0].strip(),
                "form": form_type,
                "filed_at": src.get("file_date", ""),
                "doc_id": adsh,
                "url": f"https://www.sec.gov/edgar/searchedgar/companysearch?q={tkr}",
                "signal": sig,
                "metrics": {
                    "price": yf_m["price"],
                    "per": yf_m["per"],
                    "pbr": pbr,
                    "roe_pct": yf_m["roe_pct"],
                    "div_yield_pct": yf_m["div_yield_pct"],
                }
            }
    except Exception:
        pass
    return list(us_hits.values())

# ==============================================================================
# 7. 4대 구루 합의 평결 & 깐깐한 김이사 최종 감사관 행정 명령 (다중 모델 폴백)
# ==============================================================================
def generate_guru_synthesis(payload):
    fallback = {
        "core_comments": {},
        "kr_radar_comments": {},
        "us_radar_comments": {},
        "guru_verdict": {
            "buffett": "거시 변동성이 확대될수록 무차입 순현금과 배당기준일 공시가 확인된 저PBR 코어 자산을 하단에서 분할 매수하는 안전마진 원칙이 유효합니다.",
            "munger": "단순 고배당 숫자에만 현혹되지 말고 영업이익률과 부채비율을 반드시 검증해야 합니다. 영업적자나 과다부채 종목은 즉각 걸러내고 우량주 할인 구간만 취하십시오.",
            "duan_yongping": "주가의 단기 소음보다 기업이 벌어들이는 현금흐름과 자사주 소각·배당 등 본분(本分)에 충실한 자본 배분 공시에 집중해야 합니다.",
            "li_lu": "아시아 주요국의 저PER·고ROE 가치우량주와 보통주 대비 40~60%대 초과할인이 발생한 우선주 괴리율 축소 구간에서 높은 복리 수익 기회를 포착할 수 있습니다."
        },
        "chief_auditor_orders": [
            "1. 코어 자산 집행 원칙: ACCUMULATE 시그널이 부여된 저PBR·고수익 코어 핵심주에 대해 목표 비중 밴드 상단 범위 내에서 분할 매수를 집행할 것.",
            "2. 부실 의심 종목 편입 절대 금지: 영업이익 적자 또는 부채비율 150% 초과로 FINANCIAL_CAUTION이 발령된 종목은 배당률과 무관하게 편입을 엄격히 차단할 것.",
            "3. 글로벌 업종·우선주·신규 공시 후속 감사: 아시아 가치우량주 Top 12, 초과할인 우선주 스프레드, 신규 주주가치 공시 포착 종목의 후속 공시 이행 여부를 일일 단위로 추적할 것."
        ]
    }
    if not GEMINI_API_KEY:
        return fallback

    compact_payload = {
        "macro": payload["macro"],
        "core_watch": [
            {
                "ticker": c["ticker"], "name": c["name"], "group": c["group"], "signal": c["signal"],
                "price": c["price"], "per": c["per"], "pbr": c["pbr"],
                "roe": c["roe_pct"], "opm": c["opm_pct"], "debt": c["debt_ratio_pct"],
                "dy": c["div_yield_pct"], "latest_disc": (c["latest_disclosure"] or {}).get("title")
            }
            for c in payload["core_and_watch_8"]
        ],
        "global_gems_top6": payload["global_sector_analysis"]["gems_top12"][:6],
        "dividend_top5": [
            {
                "ticker": d["parent_ticker"], "name": d["parent_name"], "score": d["final_score"],
                "signal": d["signal"], "dy": d["common_metrics"].get("div_yield_pct"),
                "roe": d["common_metrics"].get("roe_pct"), "debt": d["common_metrics"].get("debt_ratio_pct")
            }
            for d in payload["dividend_top15"][:5]
        ],
        "pref_top4": payload["preferred_top8"][:4],
        "kr_radar": [
            {
                "ticker": k["ticker"], "name": k["name"], "signal": k["signal"],
                "metrics": k["metrics"], "fin": k["fin_audit"], "events": [e["title"] for e in k["events"]]
            }
            for k in payload["new_radar"]["kr"]
        ],
        "us_radar": payload["new_radar"]["us"],
    }

    prompt = f"""
너는 가치투자 4대 구루(워렌 버핏, 찰리 멍거, 단융핑, 리루) 위원회이자 깐깐한 김이사(수석 감사관)이다.
제공된 실시간 정량 원장(JSON) 전체를 통합 분석하여 아래 JSON 스키마에 맞춰 한국어 분석 및 최종 투자 의사결정을 생성하라.
(금액·주수 표기 금지, 원장에 없는 수치 추정 절대 금지, 실제 포착된 티커와 수치를 직접 인용할 것)

[실시간 통합 원장]:
{json.dumps(compact_payload, ensure_ascii=False)}

출력 JSON 스키마 (반드시 유효한 JSON만 출력):
{{
  "core_comments": {{
    "016590": "공시 및 회계감사 수치 기반 1~2문장 코멘트",
    "111710": "...",
    "028100": "...",
    "007700": "...",
    "078000": "...",
    "036560": "...",
    "015360": "...",
    "036530": "..."
  }},
  "kr_radar_comments": {{
    "티커6자리": "공시 트리거 및 재무 건전성 기반 4대 구루 의사결정 근거 1~2문장"
  }},
  "us_radar_comments": {{
    "미국티커": "SEC 공시 및 밸류에이션 기반 4대 구루 판단 1~2문장"
  }},
  "guru_verdict": {{
    "buffett": "워렌 버핏 관점의 거시·코어 자산 안전마진 및 현금창출력 총평 (2~3문장, 실제 종목·수치 인용)",
    "munger": "찰리 멍거 관점의 회계 품질·부채·영업이익률 리스크 필터링 총평 (2~3문장, 실제 종목·수치 인용)",
    "duan_yongping": "단융핑 관점의 본분(本分)·주주환원 공시(소각·배당) 실행력 총평 (2~3문장, 실제 종목·수치 인용)",
    "li_lu": "리루 관점의 글로벌 8개국 가치우량주 및 우선주 초과할인 복리 기회 총평 (2~3문장, 실제 종목·수치 인용)"
  }},
  "chief_auditor_orders": [
    "1. 코어 자산 집행 원칙: (구체적 실행 지침 1~2문장)",
    "2. 부실 의심 종목 편입 절대 금지: (구체적 차단 기준 및 대상 1~2문장)",
    "3. 글로벌 가치주·우선주·신규 공시 추적 지시: (후속 감사 명령 1~2문장)"
  ]
}}
"""
    client = genai.Client(api_key=GEMINI_API_KEY)
    for model_name in GEMINI_MODEL_CANDIDATES:
        try:
            resp = client.models.generate_content(
                model=model_name,
                contents=prompt,
                config=types.GenerateContentConfig(
                    temperature=0.15,
                    response_mime_type="application/json"
                ),
            )
            txt = (getattr(resp, "text", None) or "").strip()
            if txt:
                parsed = json.loads(txt)
                if isinstance(parsed, dict):
                    print(f"✅ [4대 구루·김이사 종합 의결 생성 완료] 사용 모델: {model_name}", flush=True)
                    return parsed
        except Exception as e:
            print(f"⚠️ 모델 {model_name} 폴백 전환: {e}", flush=True)
            time.sleep(1.5)
    return fallback

def build_reports(payload, guru_data):
    macro = payload["macro"]
    core_watch = payload["core_and_watch_8"]
    region_etfs = payload["region_etfs_10"]
    sec_analysis = payload["global_sector_analysis"]
    div_top15 = payload["dividend_top15"]
    pref_top8 = payload["preferred_top8"]
    kr_radar = payload["new_radar"]["kr"]
    us_radar = payload["new_radar"]["us"]

    core_comments = guru_data.get("core_comments") or {}
    kr_comments = guru_data.get("kr_radar_comments") or {}
    us_comments = guru_data.get("us_radar_comments") or {}
    verdict = guru_data.get("guru_verdict") or {}
    orders = guru_data.get("chief_auditor_orders") or []

    acc_cores = [f"{c['name']}({c['ticker']})" for c in core_watch if "코어" in c["group"] and c["signal"] in ("ACCUMULATE", "STRONG_HOLD")]
    caution_watch = [f"{c['name']}({c['ticker']})" for c in core_watch if c["signal"] == "FINANCIAL_CAUTION"]
    top_div = div_top15[0] if div_top15 else None
    top_pref = pref_top8[0] if pref_top8 else None
    top_gem = sec_analysis["gems_top12"][0] if sec_analysis["gems_top12"] else None
    top_kr = kr_radar[0] if kr_radar else None

    md = [
        "# 📊 AI Berkshire 글로벌 투자·공시 정밀 감사 브리핑 (v9.0 통합 완결판)",
        f"- **기준 시각:** {NOW_KST} | **감사 기준:** OpenDART · FRED · Yahoo Finance 실측 원장 | **거시 국면:** **{macro['regime']}**",
        "- **5색 시맨틱 범례:** `파랑(핵심종목·티커·원문링크·수치)` | `초록(ACCUMULATE·STRONG_HOLD·OVERWEIGHT·NORMAL_FLOW)` | `빨강(FINANCIAL_CAUTION·RedFlag·STRESS_ALERT)` | `보라(WATCH_ENTRY·NEUTRAL_HOLD·구루판결)` | `검정(일반데이터)`",
        "",
        "## 0. [5초 요약] AI Berkshire 핵심 감사 대시보드",
        "| 구분 | 주요 진단 수치 및 감사 상태 | 액션 시그널 | 핵심 감사관 요약 의견 |",
        "| :--- | :--- | :---: | :--- |",
        f"| **거시 환경 (Macro 7)** | **{macro['regime']}** (Degraded: {macro['degraded_count']}개) | **{macro['regime'].split()[0]}** | VIX·하이일드 스프레드·실질금리 종합 진단 기반 선별적 가치배분 유지 |",
        f"| **Track A (코어 포트폴리오)** | {', '.join(acc_cores[:2]) if acc_cores else '코어 4종목 밴드 점검'} | **ACCUMULATE** | 배당기준일·수주 공시 및 무차입 순현금·저PBR 안전마진 확인 종목 분할매수 유지 |",
        f"| **Track A (지정 관찰군)** | {', '.join(caution_watch) if caution_watch else '특이 경고 없음 (정상 관찰)'} | **{'FINANCIAL_CAUTION' if caution_watch else 'WATCH'}** | 영업이익률(OPM)·부채비율 150% 기준 실시간 회계감사 통과 종목만 선별 진입 |",
        f"| **Track B (배당성장 & 우선주)** | {top_div['parent_name'] if top_div else 'N/A'} 1위({top_div['final_score'] if top_div else 0}점) · {top_pref['pref_name'] if top_pref else 'N/A'} 괴리율 {fmt_num(top_pref['discount_pct'] if top_pref else None, '%', 1)} | **{top_div['signal'] if top_div else 'WATCH'}** | 고배당·저PBR 우량주 및 보통주 대비 초과할인 우선주 배당 스프레드 복리 기회 |",
        f"| **Track B (글로벌 밸류젬)** | {top_gem['name'] if top_gem else 'N/A'} (`{top_gem['ticker'] if top_gem else ''}`) PER {fmt_num(top_gem['per'] if top_gem else None)}x · ROE {fmt_num(top_gem['roe_pct'] if top_gem else None, '%', 1)} | **{top_gem['signal'] if top_gem else 'WATCH'}** | 8개국 업종 대표주 중 저PER·고ROE·고배당 알파 상위 종목군 선별 |",
        f"| **신규 공시 레이더 1위** | {top_kr['name'] if top_kr else '포착 대기'} (`{top_kr['ticker'] if top_kr else '-'}`) | **{top_kr['signal'] if top_kr else 'WATCH'}** | 최근 7일 주주가치 트리거(소각·배당·대량보유) 및 DART 재무 건전성 교차 검증 |",
        "",
        f"## 1. [1/6] 거시환경 & 7대 매크로 지표 (1D·1W·1M·6M) 기관 국면 진단",
        f"- **종합 판정 국면:** **{macro['regime']}** (Degraded 지표 수: {macro['degraded_count']}개)",
        "| 지표 코드 | 지표명 | 최신값 | 1D 변동 | 1W 변동 | 1M 변동 | 6M 변동 | 액션 시그널 | 감사관 해석 및 스트레스 레벨 |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]

    for r in macro["indicators"]:
        u = r["unit"]
        md.append(
            f"| `{r['code']}` | {r['name']} | {fmt_num(r['latest'], u)} | "
            f"{fmt_num(r['chg_1d'], u, 2, True)} | {fmt_num(r['chg_1w'], u, 2, True)} | "
            f"{fmt_num(r['chg_1m'], u, 2, True)} | {fmt_num(r['chg_6m'], u, 2, True)} | **{r['signal']}** | {r['note']} |"
        )

    md.extend([
        "",
        "## 2. [2/6] 코어 보유 4종목 & 지정 관찰 4종목 정밀 회계감사",
        "| 구분 | 종목명(티커) | 목표 비중 밴드 | 투자 트랙 | 현재가(1D) | PER / PBR / ROE | 배당률 / OPM / 부채비율 | 액션 시그널 | 최신 공시 |",
        "| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |",
    ])
    for c in core_watch:
        stk = make_stock_link(c["name"], c["ticker"])
        p_str = f"{fmt_num(c['price'], '원', 0)} ({fmt_num(c['chg_1d_pct'], '%', 2, True)})"
        val_str = f"{fmt_num(c['per'], 'x')} / {fmt_num(c['pbr'], 'x')} / {fmt_num(c['roe_pct'], '%', 1)}"
        fin_str = f"{fmt_num(c['div_yield_pct'], '%')} / {fmt_num(c['opm_pct'], '%', 1)} / {fmt_num(c['debt_ratio_pct'], '%', 1)}"
        rf_tag = "🚨 RedFlag" if c["has_red_flag"] else "✅ 정상"
        md.append(
            f"| {c['group']} | {stk} (`{c['ticker']}`) | {c['weight_band']} | {c['track']} | {p_str} | "
            f"{val_str} | {fin_str} | **{c['signal']}** | {c['disclosure_link']} ({rf_tag}) |"
        )

    md.append("")
    md.append("### 🧭 코어·관찰 8종목 감사관 실천 지침 및 4대 구루 코멘트")
    for c in core_watch:
        bold_name = f"**{c['name']}**"
        comm = core_comments.get(c["ticker"]) or f"{c['track']} 기준 PBR {fmt_num(c['pbr'], 'x')}, OPM {fmt_num(c['opm_pct'], '%', 1)}, 부채비율 {fmt_num(c['debt_ratio_pct'], '%', 1)} ({c['audit_basis']}) 검증 완료."
        md.append(f"- {make_stock_link(bold_name, c['ticker'])} (`{c['ticker']}`) | 공시근거: {c['disclosure_link']} | **Comment (구루 감사):** {comm}")

    md.extend([
        "",
        "## 3. [3/6] 글로벌 10개 권역 ETF & 8개국 업종 로테이션·대표 가치우량주 Top 12",
        "### (3-1) 글로벌 10개 권역 대표 ETF 성과 현황 (1D·1W·1M·6M·1Y)",
        "| 권역 | ETF (티커) | 현재가($) | 1D | 1W | 1M | 6M | 1Y | PER / 배당률 | 액션 시그널 |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for e in region_etfs:
        etf_link = make_stock_link(e["ticker"], e["ticker"])
        md.append(
            f"| {e['region']} | {etf_link} ({e['name']}) | {fmt_num(e['price'], '', 2)} | "
            f"{fmt_num(e['chg_1d_pct'], '%', 2, True)} | {fmt_num(e['ret_1w_pct'], '%', 2, True)} | "
            f"{fmt_num(e['ret_1m_pct'], '%', 2, True)} | {fmt_num(e['ret_6m_pct'], '%', 2, True)} | "
            f"{fmt_num(e['ret_1y_pct'], '%', 2, True)} | {fmt_num(e['per'], 'x')} / {fmt_num(e['div_yield_pct'], '%')} | **{e['signal']}** |"
        )

    top5_str = ", ".join(
        f"{s['sector']}({fmt_num(s['avg_1m_pct'], '%', 2, True)}, 주도주 {s['leader_country']}:{s['leader_name']} {fmt_num(s['leader_ret_1m'], '%', 1, True)})"
        for s in sec_analysis["top5_sectors"]
    ) or "집계 중"
    bot3_str = ", ".join(
        f"{s['sector']}({fmt_num(s['avg_1m_pct'], '%', 2, True)})"
        for s in sec_analysis["bottom3_sectors"]
    ) or "집계 중"

    md.extend([
        "",
        "### (3-2) 8개국 업종 로테이션 특징 (1M 기준)",
        f"- **강세 섹터 Top 5:** {top5_str}",
        f"- **약세 섹터 Bottom 3:** {bot3_str}",
        "",
        "### (3-3) 8개국 업종별 대표 저PER·고ROE 가치우량주 Top 12 (일·미·중 필수포함)",
        "| 순위 | 국가 | 업종 | 종목명(티커) | 현재가 | 1M 변동 | PER / PBR | ROE | 배당률 | 알파점수(30) | 액션 시그널 |",
        "| :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for idx, g in enumerate(sec_analysis["gems_top12"], 1):
        stk = make_stock_link(g["name"], g["ticker"])
        md.append(
            f"| {idx} | {g['country']} | {g['sector']} | {stk} (`{g['ticker']}`) | "
            f"{fmt_num(g['price'], ' ' + g['curr'], 2)} | {fmt_num(g['ret_1m_pct'], '%', 2, True)} | "
            f"{fmt_num(g['per'], 'x')} / {fmt_num(g['pbr'], 'x')} | {fmt_num(g['roe_pct'], '%', 1)} | "
            f"{fmt_num(g['div_yield_pct'], '%')} | **{g['alpha_score']}점** | **{g['signal']}** |"
        )

    md.extend([
        "",
        "## 4. [4/6] 배당성장 유니버스 Top 15 & 우선주 괴리율·배당 스프레드 Top 8",
        "### (4-1) 배당성장 유니버스 통합 순위표 Top 15",
        "| 순위(변동) | 시장 | 종목명(티커) | 업종 | 현재가 | PER / PBR | ROE / 부채비율 | 배당률 | 1M / 6M | 종합점수 | 액션 시그널 | 특이 플래그 |",
        "| :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ])
    for idx, g in enumerate(div_top15, 1):
        cm = g["common_metrics"]
        stk = make_stock_link(g["parent_name"], g["parent_ticker"])
        flags_txt = ", ".join(g["flags"]) if g["flags"] else "-"
        p_unit = "원" if g["market"] == "KR" else ""
        p_dig = 0 if g["market"] == "KR" else 2
        md.append(
            f"| {idx} ({g.get('rank_delta', 'NEW')}) | {g['market']} | {stk} (`{g['parent_ticker']}`) | {g['sector']} | "
            f"{fmt_num(cm.get('price'), p_unit, p_dig)} | {fmt_num(cm.get('per'), 'x')} / {fmt_num(cm.get('pbr'), 'x')} | "
            f"{fmt_num(cm.get('roe_pct'), '%', 1)} / {fmt_num(cm.get('debt_ratio_pct'), '%', 1)} | "
            f"{fmt_num(cm.get('div_yield_pct'), '%')} | {fmt_num(cm.get('ret_1m_pct'), '%', 1, True)} / {fmt_num(cm.get('ret_6m_pct'), '%', 1, True)} | "
            f"**{g['final_score']}점** | **{g['signal']}** | {flags_txt} |"
        )

    if pref_top8:
        md.extend([
            "",
            "### (4-2) 우선주 괴리율 및 배당 스프레드 Top 8 분석",
            "| 순위 | 우선주 종목명(티커) | 보통주명 | 보통주가(원) | 우선주가(원) | 할인 괴리율 | 우선주 배당률 | 배당 스프레드 | 액션 시그널 |",
            "| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
        ])
        for idx, p in enumerate(pref_top8, 1):
            pstk = make_stock_link(p["pref_name"], p["pref_ticker"])
            md.append(
                f"| {idx} | {pstk} (`{p['pref_ticker']}`) | {p['common_name']} | "
                f"{fmt_num(p['common_price'], '', 0)} | {fmt_num(p['pref_price'], '', 0)} | "
                f"**{fmt_num(p['discount_pct'], '%', 1)}** | {fmt_num(p['pref_dy'], '%')} | "
                f"{fmt_num(p['dy_spread'], '%p', 2, True)} | **{p['signal']}** |"
            )

    md.extend([
        "",
        "## 5. [5/6] 한·미 미편입 신규 공시·촉매 레이더 (구루 정밀 회계감사표)",
        "### (5-1) 한국 전 시장(KOSPI·KOSDAQ) 신규 주주가치 촉매 포착 상위 종목",
    ])
    if kr_radar:
        md.extend([
            "| 주기 | 종목명(티커) | 현재가(등락) | PER / PBR | ROE / 부채비율 / OPM | 배당률 | 액션 시그널 | 권장비중 | 대표 DART 공시 원문 |",
            "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
        ])
        for k in kr_radar:
            m = k["metrics"]
            fa = k["fin_audit"]
            stk = make_stock_link(k["name"], k["ticker"])
            md.append(
                f"| {k['cycle_label']} | {stk} (`{k['ticker']}`) | {fmt_num(m.get('price'), '원', 0)} ({fmt_num(m.get('chg_pct'), '%', 2, True)}) | "
                f"{fmt_num(m.get('per'), 'x')} / {fmt_num(m.get('pbr'), 'x')} | "
                f"{fmt_num(fa.get('roe_pct'), '%', 1)} / {fmt_num(fa.get('debt_ratio_pct'), '%', 1)} / {fmt_num(fa.get('opm_pct'), '%', 1)} | "
                f"{fmt_num(m.get('div_yield'), '%')} | **{k['signal']}** | {k['rec_weight']} | {k['disclosure_link']} |"
            )
        md.append("")
        for k in kr_radar:
            bold_name = f"**{k['name']}**"
            k_comm = kr_comments.get(k["ticker"]) or "주주가치 제고 공시 포착. PBR 및 부채비율·OPM 안전마진 검증 후 분할 접근 여부 판단."
            md.append(f"- {make_stock_link(bold_name, k['ticker'])} (`{k['ticker']}`) | 공시근거: {k['disclosure_link']} | **Comment (4대 구루 의사결정 근거):** {k_comm}")
    else:
        md.append("- 최근 7일 내 기존 유니버스 외 신규 주주가치 트리거 포착 종목이 없습니다.")

    if us_radar:
        md.extend([
            "",
            "### (5-2) 미국 SEC EDGAR 최근 7일 행동주의·공개매수 레이더",
            "| 티커 | 기업명 | 공시 양식 (일자) | 현재가($) | PER / PBR | ROE / 배당률 | 액션 시그널 |",
            "| :--- | :--- | :---: | :---: | :---: | :---: | :---: |",
        ])
        for u in us_radar:
            um = u["metrics"]
            stk = make_stock_link(u["ticker"], u["ticker"])
            md.append(
                f"| {stk} | {u['name']} | {u['form']} ({u['filed_at']}) | {fmt_num(um.get('price'), '', 2)} | "
                f"{fmt_num(um.get('per'), 'x')} / {fmt_num(um.get('pbr'), 'x')} | "
                f"{fmt_num(um.get('roe_pct'), '%', 1)} / {fmt_num(um.get('div_yield_pct'), '%')} | **{u['signal']}** |"
            )
        md.append("")
        for u in us_radar:
            bold_tkr = f"**{u['ticker']}**"
            u_comm = us_comments.get(u["ticker"]) or f"SEC {u['form']} 공시 포착. 밸류에이션 멀티플 및 현금흐름 검증 후 편입 여부 판단."
            md.append(f"- {make_stock_link(bold_tkr, u['ticker'])} ({u['name']}) | **Comment (4대 구루 의사결정 근거):** {u_comm}")

    md.extend([
        "",
        "## 6. [6/6] AI 버크셔 4인 거장 합의 평결 & 깐깐한 김이사 최종 감사관 행정 명령",
        "### 1) AI 버크셔 4인 거장 합의 평결",
        f"- **워렌 버핏 (Warren Buffett):** \"{verdict.get('buffett', '')}\"",
        f"- **찰리 멍거 (Charlie Munger):** \"{verdict.get('munger', '')}\"",
        f"- **단융핑 (Duan Yongping):** \"{verdict.get('duan_yongping', '')}\"",
        f"- **리루 (Li Lu):** \"{verdict.get('li_lu', '')}\"",
        "",
        "### 2) 깐깐한 김이사 최종 감사관 행정 명령",
    ])
    for ord_line in orders:
        md.append(f"> **{ord_line}**")

    md.extend([
        "",
        "※ 본 리포트는 OpenDART · FRED · Yahoo Finance 실시간 원장 데이터 기반 자동 감사 자료이며, 국내 종목명 클릭 시 네이버 증권, 해외 종목명 클릭 시 야후 파이낸스, 공시 제목 클릭 시 공식 원문 페이지로 즉시 이동합니다.",
    ])
    return "\n".join(md)

# ==============================================================================
# 8. 5색 시맨틱 HTML 렌더러 (파랑·초록·빨강·보라·검정), 상태 원장, Docs & 메일 발송
# ==============================================================================
def apply_five_color_html(escaped_text):
    # 1. 마크다운 링크 ([label](url)) -> 파랑(#1d4ed8)
    s = re.sub(
        r"\[([^\]]+)\]\((https?://[^\)]+)\)",
        r'<a href="\2" target="_blank" style="color:#1d4ed8;text-decoration:underline;font-weight:700;">\1</a>',
        escaped_text,
    )
    # 2. 인라인 코드 (`...`) -> 보라(#7e22ce)
    s = re.sub(
        r"`([^`]+)`",
        r'<code style="color:#7e22ce;background:#f3e8ff;padding:1px 5px;border-radius:3px;font-size:12px;font-weight:600;">\1</code>',
        s,
    )
    # 3. 시그널별 5색 매핑 (초록: 매수/보유/긍정, 빨강: 경고/회피, 보라: 특수상황/촉매/구루)
    green_terms = (
        "ACCUMULATE (초과할인)", "ACCUMULATE", "STRONG_HOLD", "OVERWEIGHT",
        "NORMAL_FLOW", "✅ 정상", "초과할인매력", "RISK_ON"
    )
    red_terms = (
        "FINANCIAL_CAUTION", "UNDERWEIGHT_CAUTION", "STRESS_ALERT",
        "🚨 RedFlag", "RedFlag", "DEFENSIVE", "편입 배제"
    )
    purple_terms = (
        "WATCH_ENTRY (적정할인)", "WATCH_ENTRY", "NEUTRAL_HOLD", "HOLD_WATCH",
        "CAUTION_WATCH", "WATCH", "NEUTRAL",
        "Comment (구루 감사):", "Comment (4대 구루 의사결정 근거):",
        "워렌 버핏 (Warren Buffett):", "찰리 멍거 (Charlie Munger):",
        "단융핑 (Duan Yongping):", "리루 (Li Lu):", "적정할인구간"
    )

    for term in green_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#15803d;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#15803d;font-weight:700;">{term}</span>')
    for term in red_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#dc2626;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#dc2626;font-weight:700;">{term}</span>')
    for term in purple_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#7e22ce;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#7e22ce;font-weight:700;">{term}</span>')

    # 4. 나머지 볼드(**...**) -> 파랑(#1d4ed8)
    s = re.sub(r"\*\*(.+?)\*\*", r'<strong style="color:#1d4ed8;">\1</strong>', s)

    # 5. 등락률 부호 색상 처리 (+: 초록 #15803d, -: 빨강 #dc2626)
    s = re.sub(
        r"(\+\d+(?:\.\d+)?(?:%|%p))",
        r'<span style="color:#15803d;font-weight:600;">\1</span>',
        s,
    )
    s = re.sub(
        r"(-\d+(?:\.\d+)?(?:%|%p))",
        r'<span style="color:#dc2626;font-weight:600;">\1</span>',
        s,
    )
    return s

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.6; max-width: 1080px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 13px;">')
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(re.match(r"^:?-{2,}:?$", c) for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f1f5f9" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f8fafc")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                c_html = apply_five_color_html(html.escape(c))
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 7px 9px; text-align: left; color: #1f2937;">{c_html}</{tag}>')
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
            html_parts.append('<hr style="border:none;border-top:1px solid #e2e8f0;margin:16px 0;">')
        elif stripped.startswith("# "):
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #0f172a;padding-bottom:6px;margin-top:18px;">{apply_five_color_html(html.escape(stripped[2:]))}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;margin-bottom:8px;">{apply_five_color_html(html.escape(stripped[3:]))}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h4 style="color:#7e22ce;margin-top:14px;margin-bottom:6px;">{apply_five_color_html(html.escape(stripped[4:]))}</h4>')
        elif stripped.startswith("> "):
            html_parts.append(f'<blockquote style="border-left:4px solid #7e22ce;background:#faf5ff;padding:10px 14px;margin:8px 0;color:#1f2937;">{apply_five_color_html(html.escape(stripped[2:]))}</blockquote>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<div style="margin:5px 0 5px 12px;color:#1f2937;">• {apply_five_color_html(html.escape(stripped[2:]))}</div>')
        elif stripped == "":
            html_parts.append('<div style="height:6px;"></div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;color:#1f2937;">{apply_five_color_html(html.escape(stripped))}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

def save_local_artifacts(report_text, payload, email_sent=False, docs_written=False):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.html")
    state_path = os.path.join(REPORT_DIR, "latest_state.json")

    html_text = markdown_to_email_html(report_text)
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_text)

    state_obj = {
        "run_id": GITHUB_RUN_ID,
        "timestamp_kst": NOW_KST,
        "dry_run": DRY_RUN,
        "data_validated": True,
        "report_saved": True,
        "email_sent": bool(email_sent),
        "docs_written": bool(docs_written),
        "rank_state_updated": not DRY_RUN,
        "artifacts": {
            "markdown": md_path,
            "ledger": json_path,
            "html": html_path,
        },
    }
    with open(state_path, "w", encoding="utf-8") as f:
        json.dump(state_obj, f, ensure_ascii=False, indent=2)

    print(f"✅ [아티팩트·상태파일 저장 완료] {state_path} | {json.dumps(state_obj, ensure_ascii=False)}", flush=True)
    return state_obj

def update_google_doc(doc_id, text):
    if DRY_RUN or not doc_id or not GCP_SA_JSON:
        return False
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON), scopes=["https://" + "www.googleapis.com/auth/documents"]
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
        print("✅ [Google Docs 동기화 완료]", flush=True)
        return True
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}", flush=True)
        return False

def send_naver_email(subject, body_text):
    if DRY_RUN:
        print("ℹ️ DRY_RUN=true 설정으로 이메일 발송을 건너뜁니다.", flush=True)
        return False
    if not NAVER_APP_PASS:
        raise RuntimeError("DRY_RUN=false 상태이나 NAVER_APP_PASS 시크릿이 설정되지 않았습니다.")
    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = NAVER_EMAIL
        msg["To"] = RECEIVER_EMAIL
        msg.attach(MIMEText(body_text, "plain", "utf-8"))
        msg.attach(MIMEText(markdown_to_email_html(body_text), "html", "utf-8"))
        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
            server.login(NAVER_EMAIL, NAVER_APP_PASS)
            server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
        print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}", flush=True)
        return True
    except Exception as e:
        raise RuntimeError(f"네이버 메일 발송 실패: {e}") from e

# ==============================================================================
# 9. 메인 실행 파이프라인
# ==============================================================================
def main(dry_run=None):
    global DRY_RUN
    if dry_run is not None:
        DRY_RUN = bool(dry_run)

    t0 = time.time()
    print(f"🚀 [BOOT] AI Berkshire v9.0 통합 완결판 시작 (run_id={GITHUB_RUN_ID}, dry_run={DRY_RUN}, time={NOW_KST})", flush=True)
    if not DART_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY를 먼저 등록하세요.")

    print("⏳ [1/5] FRED 7대 거시지표 및 코어·관찰 8종목 정밀 감사 수집 중...", flush=True)
    code_to_corp = get_corp_map()
    macro_data = collect_macro_dashboard()
    core_watch = collect_core_and_watch(code_to_corp)

    print("⏳ [2/5] 글로벌 10개 권역 ETF 및 8개국 업종 로테이션·가치우량주 수집 중...", flush=True)
    region_etfs = collect_region_etfs()
    global_sector_analysis = collect_global_sector_and_gems()

    watchlist, schema_ver = load_dividend_watchlist()
    print(f"⏳ [3/5] 배당성장 유니버스 v{schema_ver} ({len(watchlist)}개 티커) 및 우선주 스프레드 분석 중...", flush=True)
    div_top15, pref_top8, total_tickers, total_groups = build_dividend_and_pref_analysis(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시 레이더 스캔 중...", flush=True)
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it["market"] == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"
    }
    excluded_us = {it["ticker"].upper() for it in watchlist if it["market"] != "KR"} | {
        etf["ticker"].upper() for etf in REGION_ETFS
    }
    kr_radar = scan_kr_new_radar(excluded_kr, code_to_corp)
    us_radar = scan_us_new_radar(excluded_us)

    payload = {
        "timestamp_kst": NOW_KST,
        "macro": macro_data,
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "global_sector_analysis": global_sector_analysis,
        "dividend_universe_meta": {
            "schema_version": schema_ver,
            "total_tickers": total_tickers,
            "total_groups": total_groups,
        },
        "dividend_top15": div_top15,
        "preferred_top8": pref_top8,
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    print("🧠 [5/5] 4대 구루 합의 평결 · 김이사 행정 명령 생성 및 리포트 발송 중...", flush=True)
    guru_data = generate_guru_synthesis(payload)
    final_report = build_reports(payload, guru_data)

    docs_written = update_google_doc(GOOGLE_DOC_ID, final_report)
    email_sent = send_naver_email(
        f"[AI 버크셔 감사 v9.0] {NOW_DT.strftime('%Y-%m-%d %H:%M')} 포트폴리오·거시·글로벌업종·공시 브리핑",
        final_report,
    )
    save_local_artifacts(final_report, payload, email_sent=email_sent, docs_written=docs_written)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {time.time() - t0:.1f}초)", flush=True)

if __name__ == "__main__":
    main()
