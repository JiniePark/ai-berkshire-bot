import os, io, re, sys, json, time, math, argparse, zipfile, smtplib, requests
from concurrent.futures import ThreadPoolExecutor, as_completed
import yfinance as yf
import pandas as pd
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# ==============================================================================
# 1. 실행 인자 및 환경변수 설정 (하루 4회 발송: full 2회 + radar 2회)
# ==============================================================================
parser = argparse.ArgumentParser(description="AI Berkshire Global Audit Bot v5.0")
parser.add_argument("--mode", choices=["full", "radar"], default="full",
                    help="full: 전체 240종목+ETF+배당+5개국 레이더 / radar: 코어8+5개국 5구간 공시 레이더 고속 점검")
args, _ = parser.parse_known_args()
RUN_MODE = os.environ.get("RUN_MODE", args.mode).strip().lower()

DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()
EDINET_API_KEY = os.environ.get("EDINET_API_KEY", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
TODAY_DATE = NOW_DT.date()
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

os.makedirs("cache", exist_ok=True)
os.makedirs("reports", exist_ok=True)

DART_API_BASE = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"
SEC_TICKERS_URL = "https://" + "www.sec.gov/files/company_tickers.json"
TWSE_MOPS_URL = "https://" + "openapi.twse.com.tw/v1/opendata/t187ap04_L"
TWSE_STAKE_URL = "https://" + "openapi.twse.com.tw/v1/opendata/t187ap08_L"
HKEX_FEED_URL = "https://" + "www1.hkexnews.hk/ncms/json/eds/lcisehk1inewseng.json"
HKEX_SEARCH_URL = "https://" + "www1.hkexnews.hk/search/titleSearchServlet.do"
EDINET_DOC_URL = "https://" + "api.edinet-fsa.go.jp/api/v2/documents.json"
TDNET_LIST_BASE = "https://" + "www.release.tdnet.info/inbs/I_list_001_"

SEC_HEADERS = {
    "User-Agent": f"GlobalBerkshireAudit/5.0 ({NAVER_EMAIL})",
    "Accept": "application/json, text/plain, */*"
}
WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
    "Accept": "application/json, text/html, */*"
}

# ==============================================================================
# 2. 유니버스 정의 (코어 4 + 지정 관찰 4 / 10개 권역 ETF / 8개국 30업종 240종목)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "role": "코어 보유",   "cur_w": 28.8, "band": "25~29%", "track": "공개매수/소각잠재"},
    "111710": {"name": "남화산업",   "role": "코어 1순위",  "cur_w": 29.7, "band": "24~30%", "track": "고배당+소액상폐"},
    "028100": {"name": "동아지질",   "role": "코어 2순위",  "cur_w": 23.7, "band": "21~24%", "track": "PEF회수+소각실행"},
    "007700": {"name": "F&F홀딩스",  "role": "코어 3순위",  "cur_w": 17.8, "band": "18~20%", "track": "매도청구+배당성장"},
    "078000": {"name": "텔코웨어",   "role": "지정 관찰",   "cur_w": 0.0,  "band": "0~5%",   "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀",     "role": "지정 관찰",   "cur_w": 0.0,  "band": "0~5%",   "track": "자산가치+배당성장"},
    "015360": {"name": "INVENI",     "role": "지정 관찰",   "cur_w": 0.0,  "band": "0~5%",   "track": "지주밸류업+배당성장"},
    "036530": {"name": "SNT홀딩스",  "role": "지정 관찰",   "cur_w": 0.0,  "band": "0~5%",   "track": "고배당성장+자사주소각"},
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

COUNTRY_SECTOR_240 = {
    "KR": [
        ("반도체", "005930.KS"), ("AI·소프트웨어", "035420.KS"), ("자동차·모빌리티", "005380.KS"),
        ("2차전지·배터리", "373220.KS"), ("조선", "329180.KS"), ("방위산업", "012450.KS"),
        ("전력기기·원전", "267260.KS"), ("철강·비철금속", "005490.KS"), ("화학·정유", "051910.KS"),
        ("바이오·헬스케어", "207940.KS"), ("은행·금융지주", "105560.KS"), ("증권·보험", "032830.KS"),
        ("통신", "017670.KS"), ("유틸리티·전력", "015760.KS"), ("음식료·필수소비", "097950.KS"),
        ("화장품·뷰티", "090430.KS"), ("엔터·미디어", "352820.KS"), ("해운·물류", "011200.KS"),
        ("건설·인프라", "000720.KS"), ("기계·로봇", "277810.KS"), ("지주회사", "003550.KS"),
        ("소매·유통", "139480.KS"), ("제약·CDMO", "068270.KS"), ("IT하드웨어", "009150.KS"),
        ("게임", "259960.KS"), ("항공·여행", "003490.KS"), ("섬유·의류", "383220.KS"),
        ("제지·포장", "016590.KS"), ("가전·디스플레이", "066570.KS"), ("인프라·리츠", "088980.KS"),
    ],
    "US": [
        ("반도체", "NVDA"), ("AI·소프트웨어", "MSFT"), ("자동차·모빌리티", "TSLA"),
        ("2차전지·배터리", "ALB"), ("조선", "HII"), ("방위산업", "LMT"),
        ("전력기기·원전", "GEV"), ("철강·비철금속", "FCX"), ("화학·정유", "XOM"),
        ("바이오·헬스케어", "LLY"), ("은행·금융지주", "JPM"), ("증권·보험", "BRK-B"),
        ("통신", "TMUS"), ("유틸리티·전력", "NEE"), ("음식료·필수소비", "COST"),
        ("화장품·뷰티", "EL"), ("엔터·미디어", "NFLX"), ("해운·물류", "UNP"),
        ("건설·인프라", "CAT"), ("기계·로봇", "ISRG"), ("지주회사", "DHR"),
        ("소매·유통", "WMT"), ("제약·CDMO", "TMO"), ("IT하드웨어", "AAPL"),
        ("게임", "EA"), ("항공·여행", "BKNG"), ("섬유·의류", "NKE"),
        ("제지·포장", "IP"), ("가전·디스플레이", "WHR"), ("인프라·리츠", "PLD"),
    ],
    "JP": [
        ("반도체", "8035.T"), ("AI·소프트웨어", "9984.T"), ("자동차·모빌리티", "7203.T"),
        ("2차전지·배터리", "6752.T"), ("조선", "7011.T"), ("방위산업", "7012.T"),
        ("전력기기·원전", "6501.T"), ("철강·비철금속", "5401.T"), ("화학·정유", "4063.T"),
        ("바이오·헬스케어", "4568.T"), ("은행·금융지주", "8306.T"), ("증권·보험", "8766.T"),
        ("통신", "9432.T"), ("유틸리티·전력", "9501.T"), ("음식료·필수소비", "2914.T"),
        ("화장품·뷰티", "4911.T"), ("엔터·미디어", "6758.T"), ("해운·물류", "9101.T"),
        ("건설·인프라", "1925.T"), ("기계·로봇", "6954.T"), ("지주회사", "8058.T"),
        ("소매·유통", "9983.T"), ("제약·CDMO", "4502.T"), ("IT하드웨어", "6857.T"),
        ("게임", "7974.T"), ("항공·여행", "9202.T"), ("섬유·의류", "3402.T"),
        ("제지·포장", "3861.T"), ("가전·디스플레이", "6762.T"), ("인프라·리츠", "8951.T"),
    ],
    "CN": [
        ("반도체", "688981.SS"), ("AI·소프트웨어", "002230.SZ"), ("자동차·모빌리티", "002594.SZ"),
        ("2차전지·배터리", "300750.SZ"), ("조선", "600150.SS"), ("방위산업", "600893.SS"),
        ("전력기기·원전", "600089.SS"), ("철강·비철금속", "601899.SS"), ("화학·정유", "600028.SS"),
        ("바이오·헬스케어", "600276.SS"), ("은행·금융지주", "601398.SS"), ("증권·보험", "601318.SS"),
        ("통신", "600941.SS"), ("유틸리티·전력", "600900.SS"), ("음식료·필수소비", "600519.SS"),
        ("화장품·뷰티", "603605.SS"), ("엔터·미디어", "002027.SZ"), ("해운·물류", "601919.SS"),
        ("건설·인프라", "601668.SS"), ("기계·로봇", "600031.SS"), ("지주회사", "600600.SS"),
        ("소매·유통", "601888.SS"), ("제약·CDMO", "603259.SS"), ("IT하드웨어", "002475.SZ"),
        ("게임", "002555.SZ"), ("항공·여행", "601111.SS"), ("섬유·의류", "600398.SS"),
        ("제지·포장", "002078.SZ"), ("가전·디스플레이", "000333.SZ"), ("인프라·리츠", "600009.SS"),
    ],
    "TW": [
        ("반도체", "2330.TW"), ("AI·소프트웨어", "2454.TW"), ("자동차·모빌리티", "2207.TW"),
        ("2차전지·배터리", "1101.TW"), ("조선", "2208.TW"), ("방위산업", "2634.TW"),
        ("전력기기·원전", "1519.TW"), ("철강·비철금속", "2002.TW"), ("화학·정유", "1301.TW"),
        ("바이오·헬스케어", "6446.TW"), ("은행·금융지주", "2881.TW"), ("증권·보험", "2882.TW"),
        ("통신", "2412.TW"), ("유틸리티·전력", "9908.TW"), ("음식료·필수소비", "1216.TW"),
        ("화장품·뷰티", "4137.TW"), ("엔터·미디어", "8454.TW"), ("해운·물류", "2603.TW"),
        ("건설·인프라", "2542.TW"), ("기계·로봇", "2049.TW"), ("지주회사", "3711.TW"),
        ("소매·유통", "2912.TW"), ("제약·CDMO", "4743.TW"), ("IT하드웨어", "2317.TW"),
        ("게임", "3293.TWO"), ("항공·여행", "2618.TW"), ("섬유·의류", "1476.TW"),
        ("제지·포장", "1907.TW"), ("가전·디스플레이", "2308.TW"), ("인프라·리츠", "9941.TW"),
    ],
    "HK": [
        ("반도체", "1347.HK"), ("AI·소프트웨어", "0700.HK"), ("자동차·모빌리티", "1211.HK"),
        ("2차전지·배터리", "3931.HK"), ("조선", "0317.HK"), ("방위산업", "2357.HK"),
        ("전력기기·원전", "2727.HK"), ("철강·비철금속", "1378.HK"), ("화학·정유", "0883.HK"),
        ("바이오·헬스케어", "2269.HK"), ("은행·금융지주", "0005.HK"), ("증권·보험", "1299.HK"),
        ("통신", "0941.HK"), ("유틸리티·전력", "0002.HK"), ("음식료·필수소비", "0291.HK"),
        ("화장품·뷰티", "2367.HK"), ("엔터·미디어", "1024.HK"), ("해운·물류", "1919.HK"),
        ("건설·인프라", "0688.HK"), ("기계·로봇", "0669.HK"), ("지주회사", "0001.HK"),
        ("소매·유통", "9988.HK"), ("제약·CDMO", "1177.HK"), ("IT하드웨어", "1810.HK"),
        ("게임", "9999.HK"), ("항공·여행", "0293.HK"), ("섬유·의류", "2020.HK"),
        ("제지·포장", "2689.HK"), ("가전·디스플레이", "0669.HK"), ("인프라·리츠", "0823.HK"),
    ],
    "VN": [
        ("반도체", "FPT.VN"), ("AI·소프트웨어", "CMG.VN"), ("자동차·모빌리티", "VFS"),
        ("2차전지·배터리", "PAC.VN"), ("조선", "PVS.VN"), ("방위산업", "VTP.VN"),
        ("전력기기·원전", "GEX.VN"), ("철강·비철금속", "HPG.VN"), ("화학·정유", "GAS.VN"),
        ("바이오·헬스케어", "DHG.VN"), ("은행·금융지주", "VCB.VN"), ("증권·보험", "SSI.VN"),
        ("통신", "CTR.VN"), ("유틸리티·전력", "REE.VN"), ("음식료·필수소비", "VNM.VN"),
        ("화장품·뷰티", "PNJ.VN"), ("엔터·미디어", "YEG.VN"), ("해운·물류", "GMD.VN"),
        ("건설·인프라", "VHM.VN"), ("기계·로봇", "BMP.VN"), ("지주회사", "VIC.VN"),
        ("소매·유통", "MWG.VN"), ("제약·CDMO", "IMP.VN"), ("IT하드웨어", "DGW.VN"),
        ("게임", "VNZ.VN"), ("항공·여행", "HVN.VN"), ("섬유·의류", "TCM.VN"),
        ("제지·포장", "DHC.VN"), ("가전·디스플레이", "RAL.VN"), ("인프라·리츠", "KBC.VN"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS"), ("AI·소프트웨어", "TCS.NS"), ("자동차·모빌리티", "TATAMOTORS.NS"),
        ("2차전지·배터리", "EXIDEIND.NS"), ("조선", "MAZDOCK.NS"), ("방위산업", "HAL.NS"),
        ("전력기기·원전", "SIEMENS.NS"), ("철강·비철금속", "TATASTEEL.NS"), ("화학·정유", "RELIANCE.NS"),
        ("바이오·헬스케어", "SUNPHARMA.NS"), ("은행·금융지주", "HDB"), ("증권·보험", "BAJFINANCE.NS"),
        ("통신", "BHARTIARTL.NS"), ("유틸리티·전력", "NTPC.NS"), ("음식료·필수소비", "HINDUNILVR.NS"),
        ("화장품·뷰티", "TITAN.NS"), ("엔터·미디어", "ZEEL.NS"), ("해운·물류", "ADANIPORTS.NS"),
        ("건설·인프라", "LT.NS"), ("기계·로봇", "ABB.NS"), ("지주회사", "INFY"),
        ("소매·유통", "DMART.NS"), ("제약·CDMO", "DIVISLAB.NS"), ("IT하드웨어", "DIXON.NS"),
        ("게임", "NAZARA.NS"), ("항공·여행", "INDIGO.NS"), ("섬유·의류", "PAGEIND.NS"),
        ("제지·포장", "JKPAPER.NS"), ("가전·디스플레이", "HAVELLS.NS"), ("인프라·리츠", "EMBASSY.NS"),
    ],
}

POSITIVE_TRIGGERS_KR = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주변경", "기업가치제고", "단일판매", "무상증자", "분할")
RED_FLAG_WORDS_KR    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "처분결과")

# ==============================================================================
# 3. 공통 유틸리티 및 5구간(일간/1주전/2주전/3주전/1개월전) 중복 허용 집계 엔진
# ==============================================================================
def get_session():
    s = requests.Session()
    adapter = requests.adapters.HTTPAdapter(pool_connections=16, pool_maxsize=16, max_retries=2)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    return s

session = get_session()

def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        if math.isnan(f) or math.isinf(f):
            return None
        return round(f, digits)
    except Exception:
        return None

def parse_num(raw):
    try:
        if raw is None:
            return None
        s = re.sub(r"[^0-9.-]", "", str(raw))
        return float(s) if s not in ("", "-", ".") else None
    except Exception:
        return None

def parse_iso_date(date_str):
    if not date_str:
        return None
    clean = re.sub(r"[^0-9]", "", str(date_str))
    if len(clean) >= 8:
        try:
            return datetime.strptime(clean[:8], "%Y%m%d").date()
        except Exception:
            return None
    return None

def classify_time_buckets(days_ago: int):
    """
    중복 허용 5구간 분류기:
    - daily: 일간 (당일~1일전, 월요일은 금~일 포함)
    - w1: 1주전 (최근 7일 이내 누적)
    - w2: 2주전 (최근 14일 이내 누적)
    - w3: 3주전 (최근 21일 이내 누적)
    - m1: 1개월전 (최근 30일 이내 누적)
    """
    if days_ago < 0:
        days_ago = 0
    buckets = []
    daily_limit = 3 if NOW_DT.weekday() == 0 else 1
    if days_ago <= daily_limit:
        buckets.append("daily")
    if days_ago <= 7:
        buckets.append("w1")
    if days_ago <= 14:
        buckets.append("w2")
    if days_ago <= 21:
        buckets.append("w3")
    if days_ago <= 30:
        buckets.append("m1")
    return buckets

def build_5_bucket_radar(market_code, active_paths, raw_events, top_n=5, enrich_fn=None):
    """
    각 기간 구간(daily, w1, w2, w3, m1)에 대해 중복을 허용하여 독립적으로 Top N을 산출한다.
    """
    bucket_keys = ["daily", "w1", "w2", "w3", "m1"]
    bucket_maps = {k: {} for k in bucket_keys}

    for ev in raw_events:
        ev_dt = parse_iso_date(ev.get("date"))
        if not ev_dt:
            continue
        days_ago = (TODAY_DATE - ev_dt).days
        if days_ago > 30:
            continue
        matched_buckets = classify_time_buckets(days_ago)
        tkr = str(ev["ticker"]).strip()
        w = float(ev.get("weight", 2.0))
        recency_mult = 2.0 if days_ago <= 1 else (1.5 if days_ago <= 7 else (1.2 if days_ago <= 14 else 1.0))

        for bk in matched_buckets:
            entry = bucket_maps[bk].setdefault(tkr, {
                "ticker": tkr,
                "name": ev.get("name", tkr),
                "market": market_code,
                "event_count": 0,
                "score": 0.0,
                "events": [],
            })
            if not any(x["doc_id"] == ev["doc_id"] and x["title"] == ev["title"] for x in entry["events"]):
                entry["event_count"] += 1
                entry["score"] = round(entry["score"] + w * recency_mult, 2)
                entry["events"].append({
                    "date": ev_dt.strftime("%Y-%m-%d"),
                    "days_ago": max(0, days_ago),
                    "title": ev["title"],
                    "doc_id": ev["doc_id"],
                    "url": ev.get("url", ""),
                    "reason": ev.get("reason", ""),
                })

    result_buckets = {}
    unique_tickers_to_enrich = set()
    for bk in bucket_keys:
        items = list(bucket_maps[bk].values())
        for it in items:
            it["events"].sort(key=lambda x: x["date"], reverse=True)
            it["events"] = it["events"][:3]
        top_items = sorted(items, key=lambda x: (x["score"], x["event_count"]), reverse=True)[:top_n]
        result_buckets[bk] = top_items
        for it in top_items:
            unique_tickers_to_enrich.add(it["ticker"])

    enriched_cache = {}
    if enrich_fn and unique_tickers_to_enrich:
        with ThreadPoolExecutor(max_workers=6) as ex:
            fut_map = {ex.submit(enrich_fn, t): t for t in unique_tickers_to_enrich}
            for fut in as_completed(fut_map):
                t = fut_map[fut]
                try:
                    enriched_cache[t] = fut.result()
                except Exception:
                    enriched_cache[t] = {"price": None, "per": None, "pbr": None, "div_yield_pct": None}

    for bk in bucket_keys:
        for it in result_buckets[bk]:
            it["metrics"] = enriched_cache.get(it["ticker"], {"price": None, "per": None, "pbr": None, "div_yield_pct": None})

    return {
        "market": market_code,
        "status": "ACTIVE_HITS" if len(raw_events) > 0 else "NO_HITS",
        "active_paths": active_paths,
        "total_raw_hits_30d": len(raw_events),
        "bucket_counts": {bk: len(result_buckets[bk]) for bk in bucket_keys},
        "buckets": result_buckets,
    }

# ==============================================================================
# 4. 기본 데이터 수집 모듈 (DART 기업코드, 실시간 시세/밸류, 코어8, ETF10, 글로벌240, 배당10)
# ==============================================================================
def get_corp_map():
    cache_path = "cache/dart_corp_map.json"
    if os.path.exists(cache_path):
        mtime = datetime.fromtimestamp(os.path.getmtime(cache_path), tz=KST)
        if (NOW_DT - mtime).total_seconds() < 86400:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    mapping = {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
    }
    with open(cache_path, "w", encoding="utf-8") as f:
        json.dump(mapping, f, ensure_ascii=False)
    return mapping

def fetch_kr_realtime(code):
    price, per, pbr, div_yield = None, None, None, None
    try:
        r1 = session.get(f"https://m.stock.naver.com/api/stock/{code}/basic", headers=WEB_HEADERS, timeout=8).json()
        price = parse_num(r1.get("closePrice"))
        r2 = session.get(f"https://m.stock.naver.com/api/stock/{code}/integration", headers=WEB_HEADERS, timeout=8).json()
        for it in (r2.get("totalInfos") or []):
            key = str(it.get("code") or it.get("key") or "")
            val = parse_num(it.get("value"))
            if "PER" in key and "추정" not in str(it.get("key", "")) and per is None:
                per = val
            elif "PBR" in key and pbr is None:
                pbr = val
            elif ("배당수익률" in str(it.get("key", "")) or "dividend" in key.lower()) and div_yield is None:
                div_yield = val
    except Exception:
        pass
    return {"price": price, "per": safe_round(per), "pbr": safe_round(pbr), "div_yield_pct": safe_round(div_yield)}

def fetch_yf_metrics(ticker):
    try:
        inf = yf.Ticker(ticker).info or {}
        price = inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose")
        div_rate = inf.get("dividendRate")
        raw_dy = inf.get("dividendYield")
        if price and div_rate:
            norm_dy = safe_round((div_rate / price) * 100, 2)
        elif raw_dy is not None:
            norm_dy = safe_round(raw_dy * 100, 2) if raw_dy < 0.35 else safe_round(raw_dy, 2)
        else:
            norm_dy = None
        return {
            "price": safe_round(price, 2),
            "per": safe_round(inf.get("trailingPE"), 2),
            "pbr": safe_round(inf.get("priceToBook"), 2),
            "div_yield_pct": norm_dy,
            "roe_pct": safe_round((inf.get("returnOnEquity") or 0) * 100, 1) if inf.get("returnOnEquity") else None,
        }
    except Exception:
        return {"price": None, "per": None, "pbr": None, "div_yield_pct": None, "roe_pct": None}

def collect_core_and_watch(code_to_corp):
    def _worker(item):
        code, meta = item
        metrics = fetch_kr_realtime(code)
        cc = code_to_corp.get(code, "")
        discs, today_discs = [], []
        has_red_flag = False
        if cc:
            try:
                dl = session.get(f"{DART_API_BASE}/list.json", params={
                    "crtfc_key": DART_API_KEY, "corp_code": cc, "bgn_de": D90_STR, "end_de": TODAY_STR, "page_count": 20
                }, timeout=12).json()
                for d in (dl.get("list") or []):
                    rdt = d.get("rcept_dt", "")
                    rnm = d.get("report_nm", "")
                    rno = d.get("rcept_no", "")
                    if any(rf in rnm for rf in RED_FLAG_WORDS_KR):
                        has_red_flag = True
                    rec = {"date": rdt, "title": rnm, "doc_id": rno, "url": f"{DART_VIEW_BASE}{rno}"}
                    discs.append(rec)
                    if rdt == TODAY_STR:
                        today_discs.append(rec)
            except Exception:
                pass
        return {
            "ticker": code, "name": meta["name"], "role": meta["role"],
            "cur_w_pct": meta["cur_w"], "target_band": meta["band"], "track": meta["track"],
            "metrics": metrics, "has_red_flag": has_red_flag,
            "today_disclosures": today_discs, "recent_disclosures": discs[:5]
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_worker, CORE_WATCH_UNIVERSE.items()))

def collect_region_etfs():
    tickers = [x["ticker"] for x in REGION_ETFS]
    hist = yf.download(tickers, period="6mo", progress=False, threads=True)
    close_df = hist["Close"] if "Close" in hist else pd.DataFrame()
    results = []
    for item in REGION_ETFS:
        t = item["ticker"]
        r1d, r1m, r6m, cur_p = None, None, None, None
        if t in close_df.columns:
            s = close_df[t].dropna()
            if len(s) >= 1:
                cur_p = safe_round(s.iloc[-1], 2)
            if len(s) >= 2:
                r1d = safe_round((s.iloc[-1] / s.iloc[-2] - 1) * 100, 2)
            if len(s) >= 22:
                r1m = safe_round((s.iloc[-1] / s.iloc[-22] - 1) * 100, 2)
            if len(s) >= 2:
                r6m = safe_round((s.iloc[-1] / s.iloc[0] - 1) * 100, 2)
        m = fetch_yf_metrics(t)
        results.append({
            "region": item["region"], "ticker": t, "name": item["name"],
            "price": cur_p or m["price"], "ret_1d_pct": r1d, "ret_1m_pct": r1m, "ret_6m_pct": r6m,
            "per": m["per"], "div_yield_pct": m["div_yield_pct"]
        })
    return results

def collect_country_sector_240(use_cache=False):
    cache_path = "cache/macro_240_cache.json"
    if use_cache and os.path.exists(cache_path):
        mtime = datetime.fromtimestamp(os.path.getmtime(cache_path), tz=KST)
        if mtime.date() == TODAY_DATE:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)

    all_tickers = sorted({t for pairs in COUNTRY_SECTOR_240.values() for _, t in pairs})
    hist = yf.download(all_tickers, period="6mo", progress=False, threads=True)
    close_df = hist["Close"] if "Close" in hist else pd.DataFrame()

    country_summaries = {}
    sector_matrix = {}
    for ctry, pairs in COUNTRY_SECTOR_240.items():
        up_cnt = 0
        r1m_list, r6m_list = [], []
        sec_perf = []
        for sec_name, tkr in pairs:
            r1d, r1m, r6m = None, None, None
            if tkr in close_df.columns:
                s = close_df[tkr].dropna()
                if len(s) >= 2:
                    r1d = safe_round((s.iloc[-1] / s.iloc[-2] - 1) * 100, 2)
                    if r1d is not None and r1d > 0:
                        up_cnt += 1
                if len(s) >= 22:
                    r1m = safe_round((s.iloc[-1] / s.iloc[-22] - 1) * 100, 2)
                if len(s) >= 2:
                    r6m = safe_round((s.iloc[-1] / s.iloc[0] - 1) * 100, 2)
            if r1m is not None:
                r1m_list.append(r1m)
                sec_perf.append((sec_name, tkr, r1m, r6m))
            if r6m is not None:
                r6m_list.append(r6m)
            sector_matrix.setdefault(sec_name, {})[ctry] = {"ticker": tkr, "ret_1m": r1m, "ret_6m": r6m}

        sec_perf.sort(key=lambda x: x[2], reverse=True)
        country_summaries[ctry] = {
            "total": len(pairs),
            "up_today": up_cnt,
            "avg_1m_pct": safe_round(sum(r1m_list) / len(r1m_list), 2) if r1m_list else None,
            "avg_6m_pct": safe_round(sum(r6m_list) / len(r6m_list), 2) if r6m_list else None,
            "top3_1m": [f"{x[0]}({x[1]} {x[2]}%)" for x in sec_perf[:3]],
            "bottom3_1m": [f"{x[0]}({x[1]} {x[2]}%)" for x in sec_perf[-3:]],
        }

    out = {"country_summaries": country_summaries, "sector_matrix": sector_matrix}
    with open(cache_path, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False)
    return out

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            return data.get("stocks") or data.get("watchlist") or []
        if isinstance(data, list):
            return data
    return [
        {"ticker": "VZ", "name": "Verizon (VZ)", "market": "US", "eval_profile": "US_DIV_GROWTH", "is_preferred": False, "parent_ticker": "VZ", "parent_name": "Verizon"},
        {"ticker": "EIX", "name": "Edison International (EIX)", "market": "US", "eval_profile": "US_DIV_GROWTH", "is_preferred": False, "parent_ticker": "EIX", "parent_name": "Edison International"},
        {"ticker": "095570", "name": "AJ네트웍스", "market": "KR", "eval_profile": "HOLDCO_ASSET", "is_preferred": False, "parent_ticker": "095570", "parent_name": "AJ네트웍스"},
        {"ticker": "092230", "name": "KPX홀딩스", "market": "KR", "eval_profile": "HOLDCO_ASSET", "is_preferred": False, "parent_ticker": "092230", "parent_name": "KPX홀딩스"},
        {"ticker": "001540", "name": "안국약품", "market": "KR", "eval_profile": "KR_OPERATING", "is_preferred": False, "parent_ticker": "001540", "parent_name": "안국약품"},
        {"ticker": "194370", "name": "제이에스코퍼레이션", "market": "KR", "eval_profile": "KR_OPERATING", "is_preferred": False, "parent_ticker": "194370", "parent_name": "제이에스코퍼레이션"},
        {"ticker": "023590", "name": "다우기술", "market": "KR", "eval_profile": "KR_OPERATING", "is_preferred": False, "parent_ticker": "023590", "parent_name": "다우기술"},
        {"ticker": "015360", "name": "INVENI", "market": "KR", "eval_profile": "HOLDCO_ASSET", "is_preferred": False, "parent_ticker": "015360", "parent_name": "INVENI"},
        {"ticker": "036530", "name": "SNT홀딩스", "market": "KR", "eval_profile": "HOLDCO_ASSET", "is_preferred": False, "parent_ticker": "036530", "parent_name": "SNT홀딩스"},
        {"ticker": "KMB", "name": "Kimberly-Clark (KMB)", "market": "US", "eval_profile": "US_DIV_GROWTH", "is_preferred": False, "parent_ticker": "KMB", "parent_name": "Kimberly-Clark"},
    ]

def build_dividend_top10(watchlist, use_cache=False):
    cache_path = "cache/div_top10_cache.json"
    if use_cache and os.path.exists(cache_path):
        mtime = datetime.fromtimestamp(os.path.getmtime(cache_path), tz=KST)
        if mtime.date() == TODAY_DATE:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)

    groups = {}
    def _eval_one(item):
        tkr = item["ticker"]
        mkt = item.get("market", "KR")
        m = fetch_kr_realtime(tkr) if mkt == "KR" else fetch_yf_metrics(tkr)
        return item, m

    with ThreadPoolExecutor(max_workers=10) as ex:
        rows = list(ex.map(_eval_one, watchlist))

    for item, m in rows:
        pt = item.get("parent_ticker", item["ticker"])
        g = groups.setdefault(pt, {
            "parent_ticker": pt,
            "parent_name": item.get("parent_name", item["name"]),
            "market": item.get("market", "KR"),
            "profile": item.get("eval_profile", "KR_OPERATING"),
            "common_dy": None, "pref_dy": None, "per": None, "pbr": None, "roe": None
        })
        dy = m.get("div_yield_pct")
        if item.get("is_preferred"):
            if dy is not None and (g["pref_dy"] is None or dy > g["pref_dy"]):
                g["pref_dy"] = dy
        else:
            g["common_dy"] = dy
            g["per"] = m.get("per")
            g["pbr"] = m.get("pbr")
            g["roe"] = m.get("roe_pct")

    scored = []
    for g in groups.values():
        cdy = g["common_dy"] or 0.0
        pdy = g["pref_dy"]
        spread = safe_round(pdy - cdy, 2) if (pdy is not None and g["common_dy"] is not None) else None
        bonus = min(10.0, max(0.0, round(spread * 2.5, 1))) if (spread is not None and spread > 0) else 0.0
        base = min(90.0, round(cdy * 12.0 + (10.0 if (g["pbr"] and g["pbr"] < 0.7) else 0.0), 1))
        g["spread_pct"] = spread
        g["bonus"] = bonus
        g["final_score"] = round(base + bonus, 1)
        scored.append(g)

    scored.sort(key=lambda x: (x["final_score"], x["common_dy"] or 0.0), reverse=True)
    out = {"top10": scored[:10], "total_tickers": len(watchlist), "total_groups": len(groups)}
    with open(cache_path, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False)
    return out

# ==============================================================================
# 5. 한·미·일·대만·홍콩 5개국 전 시장 신규 공시 레이더 (5구간 중복 허용 리스팅)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    raw_events = []
    active_paths = [f"{DART_API_BASE}/list.json (bgn_de={D30_STR}, end_de={TODAY_STR})"]
    for page in range(1, 13):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            items = res.get("list") or []
            if not items:
                break
            for d in items:
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS_KR) and not any(rf in rnm for rf in RED_FLAG_WORDS_KR):
                    w = 4.0 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3.0 if "대량보유" in rnm else 2.0)
                    raw_events.append({
                        "ticker": sc, "name": cname, "date": rdt, "title": rnm,
                        "doc_id": rno, "url": f"{DART_VIEW_BASE}{rno}",
                        "weight": w, "reason": "DART 핵심 주주환원·지분 트리거"
                    })
        except Exception:
            break
    return build_5_bucket_radar("KR", active_paths, raw_events, top_n=5, enrich_fn=fetch_kr_realtime)

def get_sec_cik_ticker_map():
    cache_path = "cache/sec_cik_map.json"
    if os.path.exists(cache_path):
        mtime = datetime.fromtimestamp(os.path.getmtime(cache_path), tz=KST)
        if (NOW_DT - mtime).total_seconds() < 604800:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
    mapping = {}
    try:
        res = session.get(SEC_TICKERS_URL, headers=SEC_HEADERS, timeout=20).json()
        for row in res.values():
            cik_pad = str(row.get("cik_str", "")).zfill(10)
            tkr = str(row.get("ticker", "")).upper().strip()
            title = str(row.get("title", "")).strip()
            if cik_pad and tkr and "." not in tkr and "-" not in tkr:
                mapping[cik_pad] = {"ticker": tkr, "name": title}
        if mapping:
            with open(cache_path, "w", encoding="utf-8") as f:
                json.dump(mapping, f, ensure_ascii=False)
    except Exception:
        pass
    return mapping

def scan_us_new_radar(excluded_tickers):
    cik_map = get_sec_cik_ticker_map()
    raw_events = []
    queries = [
        ('"tender offer" OR "going private"', "SC TO-T,SC 13E-3", 5.0, "SEC 공개매수·상장폐지"),
        ('"activist" OR "strategic alternatives" OR "share repurchase"', "SC 13D,SC 13D/A", 4.0, "SEC 5% 대량보유·행동주의"),
        ('"share repurchase" OR "stock buyback" OR "special dividend"', "8-K", 3.0, "SEC 자사주매입·특별배당"),
    ]
    active_paths = [
        f"{SEC_SEARCH_URL} (sort=desc, startdt={D30_DASH}, enddt={TODAY_DASH})",
        f"{SEC_TICKERS_URL} (CIK->Ticker 역매핑 {len(cik_map)}건)"
    ]

    for q_str, forms, weight, reason_tag in queries:
        try:
            resp = session.get(SEC_SEARCH_URL, params={
                "q": q_str,
                "forms": forms,
                "dateRange": "custom",
                "startdt": D30_DASH,
                "enddt": TODAY_DASH,
                "sort": "desc",
            }, headers=SEC_HEADERS, timeout=15).json()
            hits = (resp.get("hits") or {}).get("hits") or []
            for h in hits[:60]:
                src = h.get("_source") or {}
                fdt = str(src.get("file_date") or "")[:10]
                fm = str(src.get("form") or "").strip()
                adsh = str(src.get("adsh") or h.get("_id") or "").split(":")[0].strip()
                ciks = [str(c).zfill(10) for c in (src.get("ciks") or [])]
                disp_names = src.get("display_names") or []

                resolved_tkr, resolved_name, resolved_cik = "", "", ""
                # 1순위: 제출자 및 대상기업 모든 CIK를 SEC 공식 CIK-Ticker 테이블에서 탐색
                for c_pad in ciks:
                    if c_pad in cik_map:
                        cand = cik_map[c_pad]
                        if cand["ticker"] not in excluded_tickers:
                            resolved_tkr = cand["ticker"]
                            resolved_name = cand["name"]
                            resolved_cik = c_pad
                            break
                # 2순위: display_names 내 (TICKER) 정규식 추출 폴백
                if not resolved_tkr:
                    for dn in disp_names:
                        m = re.search(r"\(([A-Z]{1,5})\)", str(dn))
                        if m and m.group(1) not in excluded_tickers:
                            resolved_tkr = m.group(1)
                            resolved_name = str(dn).split("(")[0].strip()
                            resolved_cik = ciks[0] if ciks else ""
                            break

                if not resolved_tkr or resolved_tkr in excluded_tickers:
                    continue

                cik_int = int(resolved_cik) if resolved_cik.isdigit() else 0
                adsh_clean = adsh.replace("-", "")
                sec_url = (f"https://www.sec.gov/Archives/edgar/data/{cik_int}/{adsh_clean}/{adsh}-index.htm"
                           if cik_int and adsh_clean else f"https://www.sec.gov/edgar/browse/?CIK={resolved_cik}")

                raw_events.append({
                    "ticker": resolved_tkr,
                    "name": resolved_name or resolved_tkr,
                    "date": fdt,
                    "title": f"SEC Form {fm} ({reason_tag})",
                    "doc_id": adsh,
                    "url": sec_url,
                    "weight": weight,
                    "reason": reason_tag,
                })
        except Exception:
            continue

    return build_5_bucket_radar("US", active_paths, raw_events, top_n=5, enrich_fn=fetch_yf_metrics)

def scan_jp_new_radar(excluded_tickers):
    raw_events = []
    active_paths = []
    jp_pos = ("自己株式", "消却", "公開買付", "TOB", "増配", "剰余金の配当", "資本コスト", "MBO", "大量保有")
    jp_neg = ("新株予約権", "第三者割当", "希薄化", "上場廃止", "破産", "民事再生")

    if EDINET_API_KEY:
        active_paths.append(f"{EDINET_DOC_URL} (EDINET v2 법정공시)")
        for offset in range(0, 31):
            dt_obj = NOW_DT - timedelta(days=offset)
            if dt_obj.weekday() >= 5:
                continue
            dt_str = dt_obj.strftime("%Y-%m-%d")
            try:
                r = session.get(EDINET_DOC_URL, params={
                    "date": dt_str, "type": 2, "Subscription-Key": EDINET_API_KEY
                }, timeout=10).json()
                for doc in (r.get("results") or []):
                    sec_code = str(doc.get("secCode") or "").strip()
                    desc = str(doc.get("docDescription") or "").strip()
                    if len(sec_code) >= 4 and any(k in desc for k in jp_pos) and not any(n in desc for n in jp_neg):
                        tkr = f"{sec_code[:4]}.T"
                        if tkr in excluded_tickers:
                            continue
                        doc_id = str(doc.get("docID") or "")
                        raw_events.append({
                            "ticker": tkr, "name": str(doc.get("filerName") or tkr),
                            "date": dt_str, "title": f"[EDINET] {desc}",
                            "doc_id": doc_id, "url": f"https://disclosure2.edinet-fsa.go.jp/WZEK0040.aspx?{doc_id}",
                            "weight": 4.0, "reason": "일본 EDINET 법정공시"
                        })
            except Exception:
                continue

    active_paths.append(f"{TDNET_LIST_BASE}YYYYMMDD.html (TSE TDnet 적시공시)")
    for offset in range(0, 31):
        dt_obj = NOW_DT - timedelta(days=offset)
        if dt_obj.weekday() >= 5:
            continue
        ymd = dt_obj.strftime("%Y%m%d")
        dt_dash = dt_obj.strftime("%Y-%m-%d")
        cache_file = f"cache/tdnet_{ymd}.json"
        day_rows = None
        if offset >= 2 and os.path.exists(cache_file):
            try:
                with open(cache_file, "r", encoding="utf-8") as f:
                    day_rows = json.load(f)
            except Exception:
                day_rows = None

        if day_rows is None:
            day_rows = []
            try:
                resp = session.get(f"{TDNET_LIST_BASE}{ymd}.html", headers=WEB_HEADERS, timeout=10)
                if resp.status_code == 200:
                    resp.encoding = "utf-8"
                    html_txt = resp.text
                    for tr in re.findall(r"<tr[^>]*>(.*?)</tr>", html_txt, flags=re.S):
                        code_m = re.search(r"<td[^>]*kjCode[^>]*>\s*([0-9A-Z]{4,5})\s*</td>", tr)
                        name_m = re.search(r"<td[^>]*kjName[^>]*>(.*?)</td>", tr, flags=re.S)
                        title_m = re.search(r"<td[^>]*kjTitle[^>]*>.*?<a[^>]*href=\"([^\"]+)\"[^>]*>(.*?)</a>", tr, flags=re.S)
                        if code_m and title_m:
                            c4 = code_m.group(1).strip()[:4]
                            cname = re.sub(r"<[^>]+>", "", name_m.group(1)).strip() if name_m else c4
                            href = title_m.group(1).strip()
                            ttl = re.sub(r"<[^>]+>", "", title_m.group(2)).strip()
                            day_rows.append({"c4": c4, "name": cname, "title": ttl, "href": href})
                    if offset >= 2:
                        with open(cache_file, "w", encoding="utf-8") as f:
                            json.dump(day_rows, f, ensure_ascii=False)
            except Exception:
                pass

        for idx, row in enumerate(day_rows):
            tkr = f"{row['c4']}.T"
            ttl = row["title"]
            if tkr in excluded_tickers:
                continue
            if any(k in ttl for k in jp_pos) and not any(n in ttl for n in jp_neg):
                w = 4.0 if any(k in ttl for k in ("公開買付", "TOB", "消却", "MBO")) else 3.0
                raw_events.append({
                    "ticker": tkr, "name": row["name"], "date": dt_dash,
                    "title": f"[TDnet] {ttl}", "doc_id": f"TDNET-{ymd}-{row['c4']}-{idx}",
                    "url": f"https://www.release.tdnet.info/inbs/{row['href']}" if row.get("href") else "",
                    "weight": w, "reason": "일본 TDnet 자사주·배당·TOB 공시"
                })

    return build_5_bucket_radar("JP", active_paths, raw_events, top_n=3, enrich_fn=fetch_yf_metrics)

def scan_tw_new_radar(excluded_tickers):
    raw_events = []
    active_paths = [TWSE_MOPS_URL, TWSE_STAKE_URL]
    tw_pos = ("庫藏股", "公開收購", "股利", "併購", "企業價值", "減資", "買回")
    tw_neg = ("違約", "重整", "下市", "全額交割")

    for api_url, tag_name in [(TWSE_MOPS_URL, "MOPS重大訊息"), (TWSE_STAKE_URL, "MOPS大股東異動")]:
        try:
            data = session.get(api_url, headers=WEB_HEADERS, timeout=15).json()
            if not isinstance(data, list):
                continue
            for idx, row in enumerate(data):
                code = str(row.get("公司代號") or "").strip()
                cname = str(row.get("公司名稱") or code).strip()
                subject = str(row.get("主旨") or row.get("異動原因") or "").strip()
                roc_dt = re.sub(r"[^0-9]", "", str(row.get("發言日期") or row.get("申報日期") or ""))
                if len(code) != 4 or len(roc_dt) < 7:
                    continue
                tkr = f"{code}.TW"
                if tkr in excluded_tickers:
                    continue
                yr = int(roc_dt[:-4]) + 1911
                iso_dt = f"{yr:04d}-{roc_dt[-4:-2]}-{roc_dt[-2:]}"
                if any(k in subject for k in tw_pos) and not any(n in subject for n in tw_neg):
                    w = 4.0 if any(k in subject for k in ("庫藏股", "公開收購", "併購")) else 3.0
                    raw_events.append({
                        "ticker": tkr, "name": cname, "date": iso_dt,
                        "title": f"[{tag_name}] {subject[:90]}",
                        "doc_id": f"TWSE-{roc_dt}-{code}-{idx}",
                        "url": "https://mops.twse.com.tw/mops/web/t05st01",
                        "weight": w, "reason": "대만 TWSE 중대공시 트리거"
                    })
        except Exception:
            continue

    return build_5_bucket_radar("TW", active_paths, raw_events, top_n=3, enrich_fn=fetch_yf_metrics)

def scan_hk_new_radar(excluded_tickers):
    raw_events = []
    active_paths = [HKEX_FEED_URL, HKEX_SEARCH_URL]
    hk_pos = ("Next Day Disclosure Return", "Share Repurchase", "Buy-back", "General Offer",
              "Privatisation", "Takeover", "Special Dividend", "Final Dividend", "Discloseable Transaction")
    hk_neg = ("Placing", "Rights Issue", "Winding Up", "Suspension", "Liquidation")

    try:
        res = session.get(HKEX_FEED_URL, headers=WEB_HEADERS, timeout=15).json()
        news_list = res.get("newsInfoLst") if isinstance(res, dict) else (res if isinstance(res, list) else [])
        for idx, item in enumerate(news_list or []):
            title = str(item.get("title") or "").strip()
            rel_time = str(item.get("relTime") or "")
            stocks = item.get("stock") or []
            if not stocks or not title:
                continue
            dm = re.search(r"(\d{2})/(\d{2})/(\d{4})", rel_time)
            iso_dt = f"{dm.group(3)}-{dm.group(2)}-{dm.group(1)}" if dm else TODAY_DASH
            if any(k.lower() in title.lower() for k in hk_pos) and not any(n.lower() in title.lower() for n in hk_neg):
                for st in stocks[:2]:
                    raw_sc = re.sub(r"[^0-9]", "", str(st.get("sc") or ""))
                    sname = str(st.get("sn") or raw_sc).strip()
                    if not raw_sc:
                        continue
                    tkr = f"{raw_sc.lstrip('0').zfill(4)}.HK"
                    if tkr in excluded_tickers:
                        continue
                    w = 4.0 if any(k in title.lower() for k in ("repurchase", "buy-back", "offer", "privatisation")) else 3.0
                    web_path = str(item.get("webPath") or "")
                    raw_events.append({
                        "ticker": tkr, "name": sname, "date": iso_dt,
                        "title": f"[HKEX] {title[:100]}",
                        "doc_id": f"HKEX-{iso_dt.replace('-', '')}-{raw_sc}-{idx}",
                        "url": f"https://www1.hkexnews.hk{web_path}" if web_path.startswith("/") else "https://www1.hkexnews.hk",
                        "weight": w, "reason": "홍콩 HKEX 자사주·공개매수·배당 공시"
                    })
    except Exception:
        pass

    return build_5_bucket_radar("HK", active_paths, raw_events, top_n=3, enrich_fn=fetch_yf_metrics)

# ==============================================================================
# 6. Gemini AI 감사 브리핑 생성 및 HTML 이메일·Google Docs 동기화
# ==============================================================================
def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    candidate_models = ["gemini-3.8-flash", "gemini-3.5-flash-lite", "gemini-3.8-pro"]
    mode_label = "정기 풀 감사 (FULL)" if RUN_MODE == "full" else "장중·장마감 공시 레이더 집중 점검 (RADAR)"

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 원장에 없는 수치는 절대 추정하지 말고 'N/A'로 표기하라.
3. 섹션 5(5개국 신규 공시 레이더)는 반드시 **한국(KR) · 미국(US) · 일본(JP) · 대만(TW) · 홍콩(HK)** 5개국 모두에 대해, 각각 **① 일간(Daily) / ② 1주전(7일 이내) / ③ 2주전(14일 이내) / ④ 3주전(21일 이내) / ⑤ 1개월전(30일 이내)** 5개 기간 구간을 빠짐없이 구분하여 리스팅하라.
4. **중복 허용 원칙:** 일간이나 1주전에 포착된 종목이 2주전·3주전·1개월전 리스트에 중복으로 포함되더라도 절대 생략하거나 통폐합하지 말고 각 기간 구간별로 독립 리스팅하라. 해당 구간 포착 건수가 0건인 경우에만 '해당 구간 신규 포착 없음'으로 표기하라.

[실행 모드]: {mode_label}
[기준 시각]: {NOW_KST}
[실시간 정제 원장]:
{json.dumps(payload, ensure_ascii=False, indent=2)}

아래 5개 섹션 구조로 정교하고 일목요연하게 브리핑을 작성하라:
1. **[🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]**: 코어 4종목·지정 관찰 4종목 내부의 금일(`{TODAY_STR}`) 공시 및 `has_red_flag` 여부를 최상단 요약.
2. **[코어 4종목 & 지정 관찰 4종목 정밀 점검표]**: 종목명(티커), 역할, 현재 비중(목표 밴드), 현재가, PER, PBR, 배당률(%), 최신 공시(일자/`doc_id`), 실행 의견(유지/비중확대/관망) 마크다운 표 및 버핏·멍거 코멘트.
3. **[글로벌 10개 권역 대표 ETF & 8개국 30업종 대표 240종목 추세 요약]**:
   - (3-1) 10개 권역 ETF 비교표 (현재가, 1D/1M/6M 수익률, PER, 배당률)
   - (3-2) 8개국(KR·US·CN·JP·TW·HK·VN·IN) 30업종 강세 Top 3 / 약세 Bottom 3 요약
4. **[배당성장주 정예 Top 10 (보통주 통합 & 우선주 스프레드 반영)]**: 순위, 기업명(티커), 시장, 프로파일, 보통주/우선주 배당률, 스프레드, 가산점, 최종점수 표.
5. **[5개국(한·미·일·대만·홍콩) 전 시장 미편입 신규 공시 레이더 — 5구간 중복 허용 정밀 리스팅]**:
   - 국가별(`🇰🇷 한국 DART`, `🇺🇸 미국 SEC EDGAR`, `🇯🇵 일본 EDINET·TDnet`, `🇹🇼 대만 TWSE MOPS`, `🇭🇰 홍콩 HKEXnews`) 원장 상태(`status`, `total_raw_hits_30d`)를 먼저 명시.
   - 각 국가별로 **일간 / 1주전 / 2주전 / 3주전 / 1개월전** 5개 구간을 모두 구분하여 종목명(티커), 공시 일자, 공시 제목/Form, 공시 레퍼런스(`doc_id`), 현재가·PER·PBR·배당률, 도출 근거를 마크다운 표로 정리.
   - 마지막에 **[깐깐한 김이사 감사 총평]** 3문장으로 마무리.
"""
    last_err = None
    tried = []

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.append(clean_name)
            try:
                resp = client.models.generate_content(
                    model=clean_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.1)
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name})")
                    return resp.text
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {clean_name} 폴백: {e}")
                time.sleep(1.5)
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and "generateContent" in (getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or [])
        ]
        res_text = _try_models(discovered[:5])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        "<html><body style='font-family:Malgun Gothic,Apple SD Gothic Neo,sans-serif;line-height:1.6;color:#1f2937;max-width:960px;margin:0 auto;padding:16px;'>"
    ]
    table_buf = []

    def _inline(s):
        s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
        s = re.sub(r"`([^`]+)`", r"<code style='background:#f3f4f6;padding:1px 4px;border-radius:3px;'>\1</code>", s)
        return s

    def _flush_table():
        nonlocal table_buf
        if not table_buf:
            return
        html_parts.append("<table style='border-collapse:collapse;width:100%;margin:10px 0 18px 0;font-size:12.5px;'>")
        for idx, row in enumerate(table_buf):
            cells = [c.strip() for c in row.strip().strip("|").split("|")]
            if all(re.match(r"^:?-{2,}:?\$", c) for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#1e3a8a" if idx == 0 else ("#f8fafc" if idx % 2 == 0 else "#ffffff")
            fg = "#ffffff" if idx == 0 else "#1f2937"
            html_parts.append("<tr>")
            for c in cells:
                html_parts.append(f"<{tag} style='border:1px solid #cbd5e1;padding:6px 8px;background:{bg};color:{fg};text-align:left;'>{_inline(c)}</{tag}>")
            html_parts.append("</tr>")
        html_parts.append("</table>")
        table_buf = []

    for ln in lines:
        s = ln.strip()
        if s.startswith("|") and s.endswith("|"):
            table_buf.append(s)
            continue
        _flush_table()
        if s.startswith("### "):
            html_parts.append(f"<h3 style='color:#1e40af;margin:16px 0 6px 0;border-left:4px solid #2563eb;padding-left:8px;'>{_inline(s[4:])}</h3>")
        elif s.startswith("## "):
            html_parts.append(f"<h2 style='color:#0f172a;margin:20px 0 8px 0;border-bottom:2px solid #1e3a8a;padding-bottom:4px;'>{_inline(s[3:])}</h2>")
        elif s.startswith("# "):
            html_parts.append(f"<h1 style='color:#0f172a;font-size:20px;margin:0 0 10px 0;'>{_inline(s[2:])}</h1>")
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f"<div style='margin:3px 0 3px 12px;'>• {_inline(s[2:])}</div>")
        elif s == "":
            html_parts.append("<br/>")
        else:
            html_parts.append(f"<p style='margin:4px 0;'>{_inline(s)}</p>")
    _flush_table()
    html_parts
