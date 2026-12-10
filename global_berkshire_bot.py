import os, io, re, json, time, math, zipfile, smtplib, logging, requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from googleapiclient.discovery import build
from google import genai
from google.genai import types

logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 1. 환경변수 및 사용자 설정
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
SEC_SUB_BASE   = "https://" + "data.sec.gov/submissions"
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
NAVER_FIN_BASE = "https://" + "finance.naver.com/item/main.naver?code="

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/4.2 (research@berkshire-audit.local)"}
WEB_HEADERS = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

KST        = timezone(timedelta(hours=9))
NOW_DT     = datetime.now(KST)
NOW_KST    = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR  = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR     = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR    = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D180_STR   = (NOW_DT - timedelta(days=180)).strftime("%Y%m%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.7-flash",
    "gemini-3.6-flash",
    "gemini-3.5-flash",
    "gemini-2.5-flash",
]

# ==============================================================================
# 2. 마스터 유니버스 정의
#    (A) 보유 코어·관찰 8종목
#    (B) [기존 유지] 6개국 주요 5선 (개별 30종목)
#    (C) [신규 추가] 6개국 x 10대 대표업종 시가총액 1위 도출 유니버스 (총 60종목)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재", "target_price": 13500, "cur_w": 28.8, "min_w": 25.0, "max_w": 29.0},
    "111710": {"name": "남화산업",   "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐",   "target_price": 14000, "cur_w": 29.7, "min_w": 24.0, "max_w": 30.0},
    "028100": {"name": "동아지질",   "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행",  "target_price": 22000, "cur_w": 23.7, "min_w": 21.0, "max_w": 24.0},
    "007700": {"name": "F&F홀딩스",  "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17000, "cur_w": 17.8, "min_w": 18.0, "max_w": 20.0},
    "078000": {"name": "텔코웨어",   "role": "신규 관찰 (목표 밴드 0~5%)",           "track": "배당성장+자사주상폐", "target_price": 16000, "cur_w": 0.0,  "min_w": 0.0,  "max_w": 5.0},
    "051370": {"name": "KJ정밀",     "role": "신규 관찰 (목표 밴드 0~5%)",           "track": "자산가치+배당성장",   "target_price": 12000, "cur_w": 0.0,  "min_w": 0.0,  "max_w": 5.0},
    "015360": {"name": "INVENI",     "role": "신규 관찰 (목표 밴드 0~5%)",           "track": "지주밸류업+배당성장", "target_price": 32000, "cur_w": 0.0,  "min_w": 0.0,  "max_w": 5.0},
    "036530": {"name": "SNT홀딩스",  "role": "신규 관찰 (목표 밴드 0~5%)",           "track": "고배당성장+자사주소각", "target_price": 35000, "cur_w": 0.0, "min_w": 0.0, "max_w": 5.0},
}

# [기존 로직 그대로 유지] 6개국 주요 5선 (개별 30종목)
GLOBAL_BENCHMARKS_30 = [
    # 한국 (5)
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자",       "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스",     "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차",         "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업",   "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector": "전력기기"},
    # 미국 (5)
    {"country": "US", "ticker": "AAPL",  "code": "AAPL",  "name": "애플",     "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA",  "code": "NVDA",  "name": "엔비디아", "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA",  "code": "TSLA",  "name": "테슬라",   "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳",   "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT",   "code": "CAT",   "name": "캐터필러", "sector": "인프라/중공업"},
    # 일본 (5)
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론",   "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트",   "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타",         "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치",         "sector": "전력인프라/IT"},
    # 중국 본토 (5)
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC",         "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA",        "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD",          "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA",         "sector": "전력기기"},
    # 대만 (5)
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC",               "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍",           "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)",     "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭",       "sector": "변압기/전력"},
    # 홍콩 (5)
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트",     "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체", "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미",     "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기", "sector": "전력/중공업"},
]

# [신규 추가 로직] 6개국 x 10대 대표업종 시가총액 1위 도출 정의 (총 60개 업종 슬롯)
# 각 업종별 후보군(candidates)의 실시간 시가총액(marketCap)을 비교해 자동으로 시총 1위(Rank #1) 종목을 선정합니다.
GLOBAL_SECTOR_LEADERS_10 = {
    "KR": [
        {"sector_10": "1.반도체/AI",       "candidates": [{"ticker": "005930.KS", "code": "005930", "name": "삼성전자"}, {"ticker": "000660.KS", "code": "000660", "name": "SK하이닉스"}]},
        {"sector_10": "2.빅테크/플랫폼",   "candidates": [{"ticker": "035420.KS", "code": "035420", "name": "NAVER"}, {"ticker": "035720.KS", "code": "035720", "name": "카카오"}]},
        {"sector_10": "3.자동차/모빌리티", "candidates": [{"ticker": "005380.KS", "code": "005380", "name": "현대차"}, {"ticker": "000270.KS", "code": "000270", "name": "기아"}]},
        {"sector_10": "4.방산/조선/중공업","candidates": [{"ticker": "012450.KS", "code": "012450", "name": "한화에어로스페이스"}, {"ticker": "329180.KS", "code": "329180", "name": "HD현대중공업"}]},
        {"sector_10": "5.전력/원전/인프라","candidates": [{"ticker": "034020.KS", "code": "034020", "name": "두산에너빌리티"}, {"ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭"}]},
        {"sector_10": "6.금융/은행/보험",  "candidates": [{"ticker": "105560.KS", "code": "105560", "name": "KB금융"}, {"ticker": "032830.KS", "code": "032830", "name": "삼성생명"}]},
        {"sector_10": "7.헬스케어/바이오", "candidates": [{"ticker": "207940.KS", "code": "207940", "name": "삼성바이오로직스"}, {"ticker": "068270.KS", "code": "068270", "name": "셀트리온"}]},
        {"sector_10": "8.2차전지/화학",    "candidates": [{"ticker": "373220.KS", "code": "373220", "name": "LG에너지솔루션"}, {"ticker": "006400.KS", "code": "006400", "name": "삼성SDI"}]},
        {"sector_10": "9.전자부품/가전",   "candidates": [{"ticker": "009150.KS", "code": "009150", "name": "삼성전기"}, {"ticker": "066570.KS", "code": "066570", "name": "LG전자"}]},
        {"sector_10": "10.지주/철강/소재", "candidates": [{"ticker": "028260.KS", "code": "028260", "name": "삼성물산"}, {"ticker": "005490.KS", "code": "005490", "name": "POSCO홀딩스"}]},
    ],
    "US": [
        {"sector_10": "1.반도체/AI",         "candidates": [{"ticker": "NVDA", "name": "엔비디아"}, {"ticker": "AVGO", "name": "브로드컴"}]},
        {"sector_10": "2.빅테크/소프트웨어", "candidates": [{"ticker": "AAPL", "name": "애플"}, {"ticker": "MSFT", "name": "마이크로소프트"}]},
        {"sector_10": "3.플랫폼/커뮤니케이션","candidates": [{"ticker": "GOOGL", "name": "알파벳"}, {"ticker": "META", "name": "메타"}]},
        {"sector_10": "4.자동차/임의소비재", "candidates": [{"ticker": "AMZN", "name": "아마존"}, {"ticker": "TSLA", "name": "테슬라"}]},
        {"sector_10": "5.항공우주/중공업",   "candidates": [{"ticker": "GE", "name": "GE에어로스페이스"}, {"ticker": "CAT", "name": "캐터필러"}]},
        {"sector_10": "6.금융/은행/지주",    "candidates": [{"ticker": "BRK-B", "name": "버크셔 해서웨이"}, {"ticker": "JPM", "name": "JP모건체이스"}]},
        {"sector_10": "7.헬스케어/제약",     "candidates": [{"ticker": "LLY", "name": "일라이 릴리"}, {"ticker": "JNJ", "name": "존슨앤드존슨"}]},
        {"sector_10": "8.필수소비재/유통",   "candidates": [{"ticker": "WMT", "name": "월마트"}, {"ticker": "COST", "name": "코스트코"}]},
        {"sector_10": "9.에너지/석유",       "candidates": [{"ticker": "XOM", "name": "엑슨모빌"}, {"ticker": "CVX", "name": "셰브론"}]},
        {"sector_10": "10.소재/산업가스",    "candidates": [{"ticker": "LIN", "name": "린데"}]},
    ],
    "JP": [
        {"sector_10": "1.반도체/장비",       "candidates": [{"ticker": "8035.T", "name": "도쿄일렉트론"}, {"ticker": "6857.T", "name": "어드밴테스트"}]},
        {"sector_10": "2.빅테크/통신투자",   "candidates": [{"ticker": "9984.T", "name": "소프트뱅크그룹"}, {"ticker": "9432.T", "name": "NTT"}]},
        {"sector_10": "3.자동차/모빌리티",   "candidates": [{"ticker": "7203.T", "name": "도요타자동차"}]},
        {"sector_10": "4.전력/인프라/중공업","candidates": [{"ticker": "6501.T", "name": "히타치제작소"}, {"ticker": "7011.T", "name": "미쓰비시중공업"}]},
        {"sector_10": "5.금융/메가뱅크",     "candidates": [{"ticker": "8306.T", "name": "미쓰비시UFJ FG"}, {"ticker": "8316.T", "name": "미쓰이스미토모 FG"}]},
        {"sector_10": "6.헬스케어/제약",     "candidates": [{"ticker": "4519.T", "name": "주가이제약"}, {"ticker": "4502.T", "name": "다케다약품"}]},
        {"sector_10": "7.소매/소비재",       "candidates": [{"ticker": "9983.T", "name": "패스트리테일링"}]},
        {"sector_10": "8.종합상사/도매",     "candidates": [{"ticker": "8058.T", "name": "미쓰비시상사"}, {"ticker": "8001.T", "name": "이토추상사"}]},
        {"sector_10": "9.화학/반도체소재",   "candidates": [{"ticker": "4063.T", "name": "신에츠화학"}]},
        {"sector_10": "10.전자/엔터/게임",   "candidates": [{"ticker": "6758.T", "name": "소니그룹"}, {"ticker": "7974.T", "name": "닌텐도"}]},
    ],
    "CN": [
        {"sector_10": "1.반도체/파운드리",   "candidates": [{"ticker": "688981.SS", "name": "SMIC"}, {"ticker": "002371.SZ", "name": "NAURA"}]},
        {"sector_10": "2.자동차/전기차",     "candidates": [{"ticker": "002594.SZ", "name": "BYD"}]},
        {"sector_10": "3.2차전지/신에너지",  "candidates": [{"ticker": "300750.SZ", "name": "CATL"}]},
        {"sector_10": "4.조선/전력중공업",   "candidates": [{"ticker": "600150.SS", "name": "중국선박공업"}, {"ticker": "600089.SS", "name": "TBEA"}]},
        {"sector_10": "5.금융/국유은행",     "candidates": [{"ticker": "601398.SS", "name": "공상은행(ICBC)"}, {"ticker": "601318.SS", "name": "핑안보험"}]},
        {"sector_10": "6.필수소비재/주류",   "candidates": [{"ticker": "600519.SS", "name": "귀주모태주"}]},
        {"sector_10": "7.헬스케어/제약",     "candidates": [{"ticker": "600276.SS", "name": "항서의약"}, {"ticker": "300760.SZ", "name": "마인드레이"}]},
        {"sector_10": "8.에너지/석유",       "candidates": [{"ticker": "601857.SS", "name": "페트로차이나"}]},
        {"sector_10": "9.통신/인프라",       "candidates": [{"ticker": "600941.SS", "name": "차이나모바일(A)"}]},
        {"sector_10": "10.가전/스마트제조",  "candidates": [{"ticker": "000333.SZ", "name": "메이디그룹"}]},
    ],
    "TW": [
        {"sector_10": "1.반도체/파운드리",   "candidates": [{"ticker": "2330.TW", "name": "TSMC"}]},
        {"sector_10": "2.반도체설계/팹리스", "candidates": [{"ticker": "2454.TW", "name": "미디어텍"}]},
        {"sector_10": "3.AI서버/EMS",        "candidates": [{"ticker": "2317.TW", "name": "훙하이(폭스콘)"}, {"ticker": "2382.TW", "name": "콴타컴퓨터"}]},
        {"sector_10": "4.전력/변압기/중공업","candidates": [{"ticker": "2308.TW", "name": "델타전자"}, {"ticker": "1519.TW", "name": "포춘일렉트릭"}]},
        {"sector_10": "5.금융/지주",         "candidates": [{"ticker": "2881.TW", "name": "푸본금융지주"}, {"ticker": "2882.TW", "name": "캐세이금융지주"}]},
        {"sector_10": "6.통신/인프라",       "candidates": [{"ticker": "2412.TW", "name": "중화텔레콤"}]},
        {"sector_10": "7.해운/물류",         "candidates": [{"ticker": "2603.TW", "name": "에버그린해운"}]},
        {"sector_10": "8.석유화학/소재",     "candidates": [{"ticker": "6505.TW", "name": "포모사석유화학"}]},
        {"sector_10": "9.철강/금속",         "candidates": [{"ticker": "2002.TW", "name": "차이나스틸"}]},
        {"sector_10": "10.식품/유통소비재",  "candidates": [{"ticker": "1216.TW", "name": "퉁이기업"}]},
    ],
    "HK": [
        {"sector_10": "1.빅테크/플랫폼",     "candidates": [{"ticker": "0700.HK", "name": "텐센트"}, {"ticker": "9988.HK", "name": "알리바바"}]},
        {"sector_10": "2.이커머스/소비서비스","candidates": [{"ticker": "3690.HK", "name": "메이투안"}, {"ticker": "9618.HK", "name": "징둥닷컴"}]},
        {"sector_10": "3.스마트/전기차",     "candidates": [{"ticker": "1810.HK", "name": "샤오미"}, {"ticker": "1211.HK", "name": "BYD(H)"}]},
        {"sector_10": "4.반도체/파운드리",   "candidates": [{"ticker": "0981.HK", "name": "SMIC(H)"}, {"ticker": "1347.HK", "name": "화홍반도체"}]},
        {"sector_10": "5.금융/글로벌은행",   "candidates": [{"ticker": "0005.HK", "name": "HSBC홀딩스"}, {"ticker": "1299.HK", "name": "AIA그룹"}]},
        {"sector_10": "6.에너지/해양석유",   "candidates": [{"ticker": "0883.HK", "name": "CNOOC"}]},
        {"sector_10": "7.통신/인프라",       "candidates": [{"ticker": "0941.HK", "name": "차이나모바일(H)"}]},
        {"sector_10": "8.전력/중공업/조선",  "candidates": [{"ticker": "2727.HK", "name": "상하이전기"}, {"ticker": "0317.HK", "name": "CSSC오프쇼어"}]},
        {"sector_10": "9.헬스케어/바이오",   "candidates": [{"ticker": "2269.HK", "name": "우시바이오로직스"}]},
        {"sector_10": "10.소비재/스포츠",    "candidates": [{"ticker": "2020.HK", "name": "안타스포츠"}]},
    ],
}

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분")

session = requests.Session()
METRICS_CACHE = {}  # 전역 실시간 시세·시총 캐시 (중복 API 호출 제거)

def safe_round(val, digits=2):
    if val is None or isinstance(val, bool):
        return None
    try:
        f = float(val)
        if math.isnan(f) or math.isinf(f):
            return None
        return round(f, digits)
    except Exception:
        return None

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if not os.path.exists(filepath):
        return {"reference_date": TODAY_DASH, "stocks": []}
    try:
        with open(filepath, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {"reference_date": TODAY_DASH, "stocks": []}

def get_corp_map(cache_path="corp_code_cache.json"):
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if cached.get("date") == TODAY_STR and cached.get("map"):
                return cached["map"]
        except Exception:
            pass
    if not DART_API_KEY:
        return {}
    try:
        res = session.get(f"{DART_API_BASE}/corpCode.xml?crtfc_key={DART_API_KEY}", timeout=25)
        with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
            root = ET.fromstring(zf.read("CORPCODE.xml"))
        cmap = {
            (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
            for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
        }
        try:
            with open(cache_path, "w", encoding="utf-8") as f:
                json.dump({"date": TODAY_STR, "map": cmap}, f, ensure_ascii=False)
        except Exception:
            pass
        return cmap
    except Exception:
        return {}

def resolve_yf_candidates(symbol, market=""):
    s = str(symbol).strip()
    if market == "KR" and len(s) == 6 and s.isalnum():
        return [f"{s}.KS", f"{s}.KQ"]
    if s.endswith(".KS"):
        return [s, s[:-3] + ".KQ"]
    return [s]

def fetch_kr_realtime(code):
    """한국 종목: 네이버 모바일/금융 실시간 시세 우선 조회 + 조건부 yfinance 폴백"""
    cache_key = f"KR_RT:{code}"
    if cache_key in METRICS_CACHE:
        return METRICS_CACHE[cache_key]

    out = {"price": None, "per": None, "pbr": None, "div_yield": None, "market_cap": None}
    try:
        pr = session.get(f"{NAVER_M_BASE}/{code}/basic", headers=WEB_HEADERS, timeout=8).json()
        cp = str(pr.get("closePrice") or "").replace(",", "")
        if cp.isdigit():
            out["price"] = int(cp)
    except Exception:
        pass

    try:
        html = session.get(f"{NAVER_FIN_BASE}{code}", headers=WEB_HEADERS, timeout=8).text
        m_per = re.search(r'id="_per"[^>]*>([\d,\.]+)<', html)
        m_pbr = re.search(r'id="_pbr"[^>]*>([\d,\.]+)<', html)
        m_dvr = re.search(r'id="_dvr"[^>]*>([\d,\.]+)<', html)
        m_cap = re.search(r'id="_market_sum"[^>]*>(.*?)</em>', html, re.S)
        if m_per: out["per"] = safe_round(m_per.group(1).replace(",", ""))
        if m_pbr: out["pbr"] = safe_round(m_pbr.group(1).replace(",", ""))
        if m_dvr: out["div_yield"] = safe_round(m_dvr.group(1).replace(",", ""))
        if m_cap:
            raw_cap = re.sub(r"<[^>]+>", "", m_cap.group(1))
            nums = re.findall(r"\d+", raw_cap.replace(",", ""))
            if nums:
                out["market_cap"] = int("".join(nums)) * 100_000_000
    except Exception:
        pass

    if out["price"] is None or out["per"] is None or out["market_cap"] is None:
        yf_m = fetch_yf_metrics(f"{code}.KS", market="KR")
        if out["price"] is None: out["price"] = yf_m.get("price")
        if out["per"] is None: out["per"] = yf_m.get("per")
        if out["pbr"] is None: out["pbr"] = yf_m.get("pbr")
        if out["div_yield"] is None: out["div_yield"] = yf_m.get("div_yield")
        if out["market_cap"] is None: out["market_cap"] = yf_m.get("market_cap")

    METRICS_CACHE[cache_key] = out
    return out

def fetch_yf_metrics(symbol, market=""):
    """글로벌/국내 통합 yfinance 조회 + 전역 캐시 적용"""
    cache_key = f"YF:{market}:{symbol}"
    if cache_key in METRICS_CACHE:
        return METRICS_CACHE[cache_key]

    res = {
        "resolved_ticker": symbol, "currency": None, "price": None,
        "market_cap": None, "market_cap_b": None,
        "per": None, "pbr": None, "roe": None, "div_yield": None,
        "ret_1m": None, "ret_3m": None, "ret_6m": None
    }
    for cand in resolve_yf_candidates(symbol, market=market):
        try:
            tk = yf.Ticker(cand)
            inf = {}
            try:
                inf = tk.info or {}
            except Exception:
                inf = {}
            hist = tk.history(period="7mo", auto_adjust=True)
            price = inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose")
            if price is None and hist is not None and not hist.empty:
                price = float(hist["Close"].iloc[-1])
            if price is None:
                continue

            mcap = inf.get("marketCap")
            if mcap is None:
                try:
                    mcap = getattr(tk.fast_info, "market_cap", None)
                except Exception:
                    mcap = None

            div_rate = inf.get("dividendRate")
            raw_dy = inf.get("dividendYield")
            if price and div_rate:
                norm_dy = safe_round((float(div_rate) / float(price)) * 100, 2)
            elif raw_dy is not None:
                norm_dy = safe_round(float(raw_dy) * 100, 2) if float(raw_dy) < 0.3 else safe_round(raw_dy, 2)
            else:
                norm_dy = None

            ret_1m = ret_3m = ret_6m = None
            if hist is not None and len(hist) >= 2:
                closes = hist["Close"].dropna()
                cur_c = float(closes.iloc[-1])
                if len(closes) >= 22:
                    ret_1m = safe_round((cur_c / float(closes.iloc[-22]) - 1) * 100, 2)
                if len(closes) >= 64:
                    ret_3m = safe_round((cur_c / float(closes.iloc[-64]) - 1) * 100, 2)
                if len(closes) >= 126:
                    ret_6m = safe_round((cur_c / float(closes.iloc[-126]) - 1) * 100, 2)

            res = {
                "resolved_ticker": cand,
                "currency": inf.get("currency", "KRW" if market == "KR" else "USD"),
                "price": safe_round(price, 2),
                "market_cap": float(mcap) if mcap else None,
                "market_cap_b": safe_round(float(mcap) / 1e9, 2) if mcap else None,
                "per": safe_round(inf.get("trailingPE"), 2),
                "pbr": safe_round(inf.get("priceToBook"), 2),
                "roe": safe_round(float(inf["returnOnEquity"]) * 100, 2) if inf.get("returnOnEquity") is not None else None,
                "div_yield": norm_dy,
                "ret_1m": ret_1m,
                "ret_3m": ret_3m,
                "ret_6m": ret_6m,
            }
            break
        except Exception:
            continue

    METRICS_CACHE[cache_key] = res
    return res

def fetch_dart_disclosures(corp_code, bgn_de=D180_STR, page_count=30):
    if not (DART_API_KEY and corp_code):
        return []
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code,
            "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
        }, timeout=12).json()
        if dl.get("status") != "000":
            return []
        items = []
        for d in (dl.get("list") or []):
            rnm = (d.get("report_nm") or "").strip()
            rdt = (d.get("rcept_dt") or "").strip()
            rno = (d.get("rcept_no") or "").strip()
            items.append({
                "date": rdt, "title": rnm, "doc_id": rno,
                "is_today": (rdt == TODAY_STR),
                "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                "url": f"{DART_VIEW_BASE}{rno}"
            })
        return items
    except Exception:
        return []

# ==============================================================================
# 3-A. [기존 유지] 6개국 주요 5선 (개별 30종목) + 4대 섹터 중앙값
# ==============================================================================
def collect_benchmarks_30():
    rows = []
    for item in GLOBAL_BENCHMARKS_30:
        m = fetch_yf_metrics(item["ticker"], market=item["country"])
        rows.append({**item, **m})
        time.sleep(0.06)

    sector_groups = {}
    for r in rows:
        sec_key = r["sector"]
        if any(k in sec_key for k in ("반도체", "AI", "파운드리", "팹리스", "빅테크")):
            bucket = "반도체/AI/테크"
        elif any(k in sec_key for k in ("자동차", "모빌리티", "전기차", "스마트")):
            bucket = "자동차/모빌리티"
        elif any(k in sec_key for k in ("조선", "방산", "중공업")):
            bucket = "조선/방산/중공업"
        else:
            bucket = "전력기기/인프라"
        sector_groups.setdefault(bucket, []).append(r)

    def median_of(vals):
        clean = sorted([v for v in vals if v is not None])
        if not clean:
            return None
        n = len(clean)
        mid = n // 2
        return clean[mid] if n % 2 == 1 else safe_round((clean[mid - 1] + clean[mid]) / 2, 2)

    sector_summary = []
    for bkt, grp in sector_groups.items():
        sector_summary.append({
            "sector_group": bkt,
            "count": len(grp),
            "median_ret_1m": median_of([x["ret_1m"] for x in grp]),
            "median_ret_3m": median_of([x["ret_3m"] for x in grp]),
            "median_ret_6m": median_of([x["ret_6m"] for x in grp]),
            "median_per":    median_of([x["per"] for x in grp]),
            "median_pbr":    median_of([x["pbr"] for x in grp]),
            "median_roe":    median_of([x["roe"] for x in grp]),
        })
    return {"individual_30": rows, "sector_summary": sector_summary}

# ==============================================================================
# 3-B. [신규 추가 로직] 6개국 x 10대 대표업종 시가총액 1위 도출 (총 60종목)
# ==============================================================================
def collect_sector_leaders_60():
    """
    각국 10대 대표업종별로 등록된 후보군(candidates)의 실시간 시가총액(marketCap)을 비교하여
    업종별 시가총액 1위(Rank #1) 종목을 자동 도출하고, 국가별·업종별 횡단 비교표를 생성합니다.
    """
    leaders_60 = []
    country_buckets = {}
    sector_cross_buckets = {}

    for country, sectors in GLOBAL_SECTOR_LEADERS_10.items():
        for sec_obj in sectors:
            sec_label = sec_obj["sector_10"]
            evaluated = []
            for cand in sec_obj["candidates"]:
                m = fetch_yf_metrics(cand["ticker"], market=country)
                mcap = m.get("market_cap")
                if mcap is None and country == "KR" and cand.get("code"):
                    kr_rt = fetch_kr_realtime(cand["code"])
                    mcap = kr_rt.get("market_cap")
                    if mcap:
                        m["market_cap"] = float(mcap)
                        m["market_cap_b"] = safe_round(float(mcap) / 1e9, 2)
                evaluated.append({
                    "country": country,
                    "sector_10": sec_label,
                    "name": cand["name"],
                    "ticker": cand["ticker"],
                    "code": cand.get("code", cand["ticker"]),
                    **m
                })
                time.sleep(0.05)

            evaluated.sort(key=lambda x: (x["market_cap"] is not None, x["market_cap"] or 0.0), reverse=True)
            winner = evaluated[0]
            runner_up = evaluated[1] if len(evaluated) > 1 else None

            if runner_up and winner.get("market_cap_b") and runner_up.get("market_cap_b"):
                ratio = safe_round(winner["market_cap_b"] / runner_up["market_cap_b"], 2)
                vs_note = f"2위 {runner_up['name']}({runner_up['market_cap_b']}B) 대비 {ratio}배"
            elif runner_up:
                vs_note = f"2위 후보: {runner_up['name']}"
            else:
                vs_note = "업종 단독 대표 대장주"

            record = {
                "country": country,
                "sector_10": sec_label,
                "rank": 1,
                "name": winner["name"],
                "ticker": winner["ticker"],
                "currency": winner.get("currency"),
                "price": winner.get("price"),
                "market_cap_b": winner.get("market_cap_b"),
                "per": winner.get("per"),
                "pbr": winner.get("pbr"),
                "roe": winner.get("roe"),
                "div_yield": winner.get("div_yield"),
                "ret_1m": winner.get("ret_1m"),
                "ret_3m": winner.get("ret_3m"),
                "ret_6m": winner.get("ret_6m"),
                "vs_runner_up": vs_note,
            }
            leaders_60.append(record)
            country_buckets.setdefault(country, []).append(record)
            sector_cross_buckets.setdefault(sec_label, []).append(record)

    def avg_of(vals):
        clean = [v for v in vals if v is not None]
        return safe_round(sum(clean) / len(clean), 2) if clean else None

    country_10_summary = []
    for ctry, items in country_buckets.items():
        country_10_summary.append({
            "country": ctry,
            "sector_count": len(items),
            "avg_ret_1m": avg_of([x["ret_1m"] for x in items]),
            "avg_ret_3m": avg_of([x["ret_3m"] for x in items]),
            "avg_ret_6m": avg_of([x["ret_6m"] for x in items]),
            "avg_per": avg_of([x["per"] for x in items]),
            "avg_pbr": avg_of([x["pbr"] for x in items]),
            "avg_roe": avg_of([x["roe"] for x in items]),
            "avg_div_yield": avg_of([x["div_yield"] for x in items]),
        })

    cross_country_10_sectors = []
    for sec_lbl, items in sector_cross_buckets.items():
        cross_country_10_sectors.append({
            "sector_10": sec_lbl,
            "leaders_by_country": [
                {
                    "country": x["country"],
                    "name": x["name"],
                    "ticker": x["ticker"],
                    "ret_1m": x["ret_1m"],
                    "ret_6m": x["ret_6m"],
                    "per": x["per"],
                    "roe": x["roe"],
                }
                for x in items
            ]
        })

    return {
        "total_count": len(leaders_60),
        "leaders_60": leaders_60,
        "country_10_summary": country_10_summary,
        "cross_country_10_sectors": cross_country_10_sectors,
    }

def format_sector_leaders_60_markdown(s60_data):
    def fmt_v(v, suffix=""):
        return f"{v}{suffix}" if v is not None else "N/A"
    lines = [
        "\n---\n",
        "## 📋 [정량 원장 직출력] 6개국 × 10대 대표업종 시가총액 1위 전체 일람 (총 60종목)",
        "| 국가 | 10대 대표업종 | 시총 1위 종목명 | 티커 | 현재가 | 시총(B) | PER | PBR | ROE | 배당률 | 1M | 6M | 2위 대비 시총 격차 |",
        "| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |",
    ]
    for x in s60_data.get("leaders_60", []):
        lines.append(
            f"| {x['country']} | {x['sector_10']} | **{x['name']}** | `{x['ticker']}` | "
            f"{fmt_v(x.get('price'))} | {fmt_v(x.get('market_cap_b'), 'B')} | "
            f"{fmt_v(x.get('per'), 'x')} | {fmt_v(x.get('pbr'), 'x')} | "
            f"{fmt_v(x.get('roe'), '%')} | {fmt_v(x.get('div_yield'), '%')} | "
            f"{fmt_v(x.get('ret_1m'), '%')} | {fmt_v(x.get('ret_6m'), '%')} | "
            f"{x.get('vs_runner_up', '')} |"
        )
    return "\n".join(lines)

# ==============================================================================
# 4. 배당성장주 & 한·미 신규 레이더 모듈
# ==============================================================================
def build_grouped_dividend_universe(wl_data, corp_map):
    stocks = wl_data.get("stocks", [])
    enriched = []
    for s in stocks:
        mkt = s.get("market", "KR")
        code = str(s.get("ticker", "")).strip()
        if mkt == "KR" and len(code) == 6:
            rt = fetch_kr_realtime(code)
            cc = corp_map.get(code, "")
            discs = fetch_dart_disclosures(cc, bgn_de=D30_STR, page_count=10)
            enriched.append({**s, **rt, "recent_30d_triggers": [d for d in discs if d["is_trigger"]][:3]})
        else:
            yf_m = fetch_yf_metrics(code, market=mkt)
            enriched.append({**s, **yf_m, "recent_30d_triggers": []})
        time.sleep(0.05)
    return enriched

def scan_kr_new_radar(excluded_codes):
    if not DART_API_KEY:
        return {"daily": [], "weekly": [], "monthly": []}
    radar_map = {}
    for page in range(1, 6):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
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
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc, "name": d.get("corp_name", ""), "market": "KR",
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "score": 0
                    })
                    entry["events"].append({"date": rdt, "title": rnm, "doc_id": rno})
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
    daily_top   = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top  = sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_top = sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    for grp in (daily_top, weekly_top, monthly_top):
        for item in grp:
            item["metrics"] = fetch_kr_realtime(item["ticker"])
            item["events"] = item["events"][:3]
    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}

def scan_us_new_radar(excluded_tickers):
    us_hits = {}
    queries = [
        ('"share repurchase" OR "tender offer"', "8-K,SC TO-T"),
        ('"activist" OR "beneficial ownership"', "SC 13D"),
    ]
    bgn_dash = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
    d7_dash  = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
    for q_str, forms in queries:
        try:
            r = session.get(SEC_SEARCH_URL, params={
                "q": q_str, "forms": forms, "dateRange": "custom",
                "startdt": bgn_dash, "enddt": TODAY_DASH
            }, headers=SEC_HEADERS, timeout=12).json()
            for h in (r.get("hits", {}).get("hits") or [])[:25]:
                src = h.get("_source", {})
                disp = (src.get("display_names") or [""])[0]
                m_tkr = re.search(r"\(([A-Z]{1,5})\)", disp)
                if not m_tkr:
                    continue
                tkr = m_tkr.group(1)
                if tkr in excluded_tickers:
                    continue
                fdt = src.get("file_date", "")
                form = src.get("form", "")
                ent = us_hits.setdefault(tkr, {
                    "ticker": tkr, "name": disp, "market": "US",
                    "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "score": 0
                })
                ent["events"].append({"date": fdt, "form": form})
                ent["monthly_cnt"] += 1
                if fdt == TODAY_DASH:
                    ent["daily_cnt"] += 1
                    ent["score"] += 6
                elif fdt >= d7_dash:
                    ent["weekly_cnt"] += 1
                    ent["score"] += 3
                else:
                    ent["score"] += 1
        except Exception:
            continue

    all_us = list(us_hits.values())
    return {
        "daily":   sorted([x for x in all_us if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5],
        "weekly":  sorted([x for x in all_us if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5],
        "monthly": sorted(all_us, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5],
    }

# ==============================================================================
# 5. Google Docs 동기화 + Naver 이메일 발송 + Gemini 리포트 생성
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id:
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
        end_idx = doc.get("body").get("content")[-1].get("endIndex")
        reqs = []
        if end_idx > 2:
            reqs.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}})
        reqs.append({"insertText": {"location": {"index": 1}, "text": text}})
        docs_service.documents().batchUpdate(documentId=doc_id, body={"requests": reqs}).execute()
        print("✅ [Google Docs 동기화 완료]")
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 경고] {e}")

def send_naver_email(subject, markdown_body):
    if not (NAVER_EMAIL and NAVER_APP_PASS and RECEIVER_EMAIL):
        print("ℹ️ 네이버 메일 설정 미입력 — 발송 건너뜀")
        return
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(markdown_body, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, RECEIVER_EMAIL, msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}")

def generate_ai_report(prompt):
    if not GEMINI_API_KEY:
        return "[경고] GEMINI_API_KEY 미설정으로 AI 분석 본문을 생략합니다."
    client = genai.Client(api_key=GEMINI_API_KEY)
    last_err = None
    for model_name in GEMINI_MODEL_CANDIDATES:
        for attempt in range(1, 3):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.15),
                )
                txt = getattr(resp, "text", None)
                if txt and txt.strip():
                    print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                    return txt.strip()
            except Exception as e:
                last_err = e
                if any(k in str(e) for k in ("404", "429", "500", "503", "RESOURCE_EXHAUSTED", "UNAVAILABLE")):
                    time.sleep(1.5 * attempt)
                    break
                time.sleep(1.0)
    return f"[주의] Gemini 모델 호출 일시 실패 (마지막 오류: {last_err})"

# ==============================================================================
# 6. 메인 실행 파이프라인
# ==============================================================================
def main():
    t0 = time.time()
    print(f"🚀 [1/5] OpenDART 기업코드(일일캐시) 및 배당성장주 워치리스트 로드 ({NOW_KST})...")
    corp_map = get_corp_map()
    wl_data = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·XML공시검증·목표가/비중이탈 점검 중...")
    core_records = []
    for code, meta in CORE_WATCH_UNIVERSE.items():
        rt = fetch_kr_realtime(code)
        discs = fetch_dart_disclosures(corp_map.get(code, ""), bgn_de=D180_STR, page_count=30)
        today_discs = [d for d in discs if d["is_today"]]
        red_flags = [d for d in discs if d["is_red_flag"]]
        cur_p = rt.get("price")
        tgt_p = meta["target_price"]
        upside = safe_round((tgt_p / cur_p - 1) * 100, 2) if (cur_p and tgt_p) else None
        core_records.append({
            "ticker": code, "name": meta["name"], "role": meta["role"], "track": meta["track"],
            "price": cur_p, "target_price": tgt_p, "upside_pct": upside,
            "per": rt.get("per"), "pbr": rt.get("pbr"), "div_yield": rt.get("div_yield"),
            "today_disclosures": today_discs,
            "red_flags_180d": red_flags,
            "recent_triggers": [d for d in discs if d["is_trigger"]][:5],
        })

    print("🌍 [3/5] 6개국 주요 5선(30종목) + 6개국 10대 대표업종 시총 1위(60종목) 배치 수집 및 섹터 산출 중...")
    bench_30 = collect_benchmarks_30()
    sector_leaders_60 = collect_sector_leaders_60()

    print("💰 [4/5] 배당성장주 & 한·미 베이지안 신규 레이더 스캔 중...")
    div_enriched = build_grouped_dividend_universe(wl_data, corp_map)
    excluded_kr = (
        set(CORE_WATCH_UNIVERSE.keys())
        | {x["code"] for x in GLOBAL_BENCHMARKS_30 if x["country"] == "KR"}
        | {s["ticker"] for s in wl_data.get("stocks", []) if s.get("market") == "KR"}
    )
    excluded_us = (
        {x["code"] for x in GLOBAL_BENCHMARKS_30 if x["country"] == "US"}
        | {s["ticker"] for s in wl_data.get("stocks", []) if s.get("market") == "US"}
    )
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    print("🧠 [5/5] AI 버크셔 4인 거장(이중 트랙 판정) + 증거기반 감사관 통합 브리핑 생성 중...")
    payload = {
        "timestamp_kst": NOW_KST,
        "core_watch_8": core_records,
        "global_benchmarks_30": bench_30,
        "global_sector_leaders_60_summary": {
            "total_count": sector_leaders_60["total_count"],
            "country_10_summary": sector_leaders_60["country_10_summary"],
            "cross_country_10_sectors": sector_leaders_60["cross_country_10_sectors"],
        },
        "dividend_watchlist": div_enriched,
        "kr_new_radar": kr_radar,
        "us_new_radar": us_radar,
    }

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[절대 원칙]
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 아래 원장에 없는 재무/공시 수치는 절대 추정하지 말고 '원문 미확인(N/A)'으로 표기하라.
3. 기존 6개국 주요 5선(30종목) 분석을 그대로 유지하면서, 신규 추가된 [6개국 × 10대 대표업종 시총 1위(총 60종목)] 도출 결과를 별도 섹션(섹션 4)으로 정밀 브리핑하라. (60종목 전체 일람표는 본문 하단에 정량 원장으로 자동 첨부되므로, 섹션 4에서는 국가별 10대 업종 평균 비교표와 업종별 6개국 대장주 횡단 인사이트에 집중하라.)

[실시간 통합 원장]
{json.dumps(payload, ensure_ascii=False, separators=(",", ":"))}

아래 6개 섹션 구조로 정교하고 가독성 높은 마크다운 리포트를 작성하라:
1. **[🚨 오늘의 공시 & Red Flag 긴급 감사]**: 코어·관찰 8종목의 금일 공시(`today_disclosures`) 및 180일 Red Flag 점검.
2. **[📊 코어 4종목 & 신규 관찰 4종목 포트폴리오 점검표]**: 현재가, 목표가 대비 괴리율, 목표 비중 밴드 이탈 여부, 핵심 공시(`doc_id` 포함).
3. **[🌍 글로벌 매크로 벤치마크 I — 6개국 주요 5선(30종목) & 4대 핵심 섹터 중앙값]** *(기존 로직 유지)*:
   - 4대 핵심 섹터 중앙값 요약표 및 6개국 주요 5선(30종목) 핵심 흐름 요약.
4. **[🏆 글로벌 매크로 벤치마크 II — 6개국 × 10대 대표업종 시총 1위(60종목) 횡단 분석]** *(신규 추가 로직)*:
   - 4-1. **국가별 10대 업종 대장주 평균 수익률(1M/3M/6M)·밸류에이션(PER/PBR/ROE/배당률) 비교표** (`country_10_summary` 기반)
   - 4-2. **10대 표준 업종별 6개국 시총 1위 대장주 비교 및 4인 거장 코멘트** (어느 국가의 어떤 업종 대장주가 모멘텀·자본효율성·저평가 매력에서 우위인지 분석)
5. **[💰 배당성장주 & 한·미 베이지안 신규 레이더 Top 5]**: 일간/주간/월간 신규 포착 종목 및 배당성장주 점검.
6. **[🔎 자기감사(Self-Audit) 출처 부록]**: 인용 공시 `doc_id` 및 N/A 항목 명시.
"""
    ai_text = generate_ai_report(prompt)
    raw_60_table = format_sector_leaders_60_markdown(sector_leaders_60)
    final_report = (
        f"# 📊 [12시간 정기 브리핑] AI 버크셔 글로벌 통합 감사 리포트\n"
        f"- **갱신 시각:** {NOW_KST}\n"
        f"- **유니버스 커버리지:** 코어·관찰 8종목 + 6개국 주요 5선(30종목) + 6개국 10대 업종 시총 1위(60종목) + 배당성장·신규 레이더\n\n"
        f"{ai_text}\n{raw_60_table}"
    )

    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(f"[AI 버크셔 공시·글로벌60대장주] {NOW_DT.strftime('%m/%d %H:%M')} 정기 브리핑", final_report)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {round(time.time() - t0, 1)}초)")

if __name__ == "__main__":
    main()
