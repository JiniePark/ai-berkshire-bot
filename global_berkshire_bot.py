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

# yfinance 내부 404/delisted 콘솔 노이즈 억제
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 1. 환경 변수 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/4.0 (pakjuny@naver.com)"}
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
]

# ==============================================================================
# 2. 유니버스 정의:
#    [축 1] 코어·관찰 8종목
#    [축 2] 글로벌 10개 권역 주요 5선(50종목) + 권역별 대표 ETF 벤치마크(10개)
# ==============================================================================
CORE_AND_WATCHLIST = {
    "016590": {"name": "신대양제지", "market": "KR", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업",   "market": "KR", "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐",   "target_price": None},
    "028100": {"name": "동아지질",   "market": "KR", "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스",  "market": "KR", "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어",   "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)",           "track": "배당성장+자사주상폐", "target_price": None},
    "051370": {"name": "KZ정밀",     "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)",           "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI",     "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)",           "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스",  "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)",           "track": "고배당성장+자사주소각", "target_price": None},
}

# 10개 권역(기존 6개 + 신흥 4개: 베트남, 인도, 남미, 동남아) 대표 ETF 벤치마크
MARKET_ETF_BENCHMARKS = {
    "KR":    {"etf": "EWY",  "etf_name": "iShares MSCI South Korea ETF",     "region_label": "한국",      "listing_rule": "KRX(KOSPI)"},
    "US":    {"etf": "SPY",  "etf_name": "SPDR S&P 500 ETF Trust",           "region_label": "미국",      "listing_rule": "NYSE/NASDAQ"},
    "JP":    {"etf": "EWJ",  "etf_name": "iShares MSCI Japan ETF",           "region_label": "일본",      "listing_rule": "TSE(.T)"},
    "CN":    {"etf": "MCHI", "etf_name": "iShares MSCI China ETF",           "region_label": "중국 본토", "listing_rule": "SSE/SZSE(.SS/.SZ)"},
    "TW":    {"etf": "EWT",  "etf_name": "iShares MSCI Taiwan ETF",          "region_label": "대만",      "listing_rule": "TWSE(.TW)"},
    "HK":    {"etf": "EWH",  "etf_name": "iShares MSCI Hong Kong ETF",       "region_label": "홍콩",      "listing_rule": "HKEX(.HK)"},
    "VN":    {"etf": "VNM",  "etf_name": "VanEck Vietnam ETF",               "region_label": "베트남",    "listing_rule": "HOSE(.VN) 우선 + 미국대체/VNM ETF 보완"},
    "IN":    {"etf": "INDA", "etf_name": "iShares MSCI India ETF",           "region_label": "인도",      "listing_rule": "미국ADR(NYSE) + 인도NSE(.NS) 하이브리드"},
    "LATAM": {"etf": "ILF",  "etf_name": "iShares Latin America 40 ETF",     "region_label": "남미",      "listing_rule": "미국 상장(NYSE/NASDAQ) 한정"},
    "ASEAN": {"etf": "ASEA", "etf_name": "Global X FTSE Southeast Asia ETF", "region_label": "동남아",    "listing_rule": "미국 상장(NYSE/NASDAQ) 한정"},
}

# 10개 권역 주요 5선 (총 50종목)
GLOBAL_BENCHMARKS_50 = [
    # 1. 한국 (5)
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자",       "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스",     "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차",         "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업",   "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector": "전력기기"},
    # 2. 미국 (5)
    {"country": "US", "ticker": "AAPL",  "code": "AAPL",  "name": "애플",     "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA",  "code": "NVDA",  "name": "엔비디아", "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA",  "code": "TSLA",  "name": "테슬라",   "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳",   "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT",   "code": "CAT",   "name": "캐터필러", "sector": "인프라/중공업"},
    # 3. 일본 (5)
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론",   "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트",   "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타",         "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치",         "sector": "전력인프라/IT"},
    # 4. 중국 본토 (5)
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC",         "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA",        "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD",          "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA",         "sector": "전력기기"},
    # 5. 대만 (5)
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC",               "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍",           "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)",     "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭",       "sector": "변압기/전력"},
    # 6. 홍콩 (5)
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트",       "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체",   "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미",       "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기",   "sector": "전력/중공업"},
    # 7. 베트남 (5) - 자체시장(HOSE .VN) 우선 + 대체시장(미국 상장 VFS / VNM ETF) 자동 폴백
    {"country": "VN", "ticker": "VCB.VN", "code": "VCB.VN", "name": "비엣콤뱅크(VCB)", "sector": "국영은행/금융",   "fallback_tickers": ["VNM"]},
    {"country": "VN", "ticker": "VNM.VN", "code": "VNM.VN", "name": "비나밀크(VNM)",   "sector": "필수소비재/배당", "fallback_tickers": ["VNM"]},
    {"country": "VN", "ticker": "HPG.VN", "code": "HPG.VN", "name": "호아팟그룹(HPG)", "sector": "철강/인프라",     "fallback_tickers": ["VNM"]},
    {"country": "VN", "ticker": "FPT.VN", "code": "FPT.VN", "name": "FPT그룹(FPT)",    "sector": "IT서비스/AI",     "fallback_tickers": ["VNM"]},
    {"country": "VN", "ticker": "VHM.VN", "code": "VHM.VN", "name": "빈홈즈(VHM)",     "sector": "부동산/인프라",   "fallback_tickers": ["VFS", "VNM"]},
    # 8. 인도 (5) - 미국 NYSE ADR + 인도 NSE(.NS) 하이브리드 (ETF INDA 연계)
    {"country": "IN", "ticker": "HDB",         "code": "HDB",         "name": "HDFC Bank (ADR)",        "sector": "민간은행/금융",     "fallback_tickers": ["HDFCBANK.NS"]},
    {"country": "IN", "ticker": "IBN",         "code": "IBN",         "name": "ICICI Bank (ADR)",       "sector": "민간은행/금융",     "fallback_tickers": ["ICICIBANK.NS"]},
    {"country": "IN", "ticker": "INFY",        "code": "INFY",        "name": "Infosys (ADR)",          "sector": "IT서비스/AI",       "fallback_tickers": ["INFY.NS"]},
    {"country": "IN", "ticker": "RELIANCE.NS", "code": "RELIANCE.NS", "name": "Reliance Industries",    "sector": "에너지/통신/리테일", "fallback_tickers": ["INDA"]},
    {"country": "IN", "ticker": "TCS.NS",      "code": "TCS.NS",      "name": "Tata Consultancy (TCS)", "sector": "IT/클라우드",       "fallback_tickers": ["INDA"]},
    # 9. 남미 (5) - 미국 상장(NYSE/NASDAQ) 종목 한정 (ETF ILF 연계)
    {"country": "LATAM", "ticker": "NU",   "code": "NU",   "name": "Nu Holdings (누홀딩스)",      "sector": "핀테크/디지털은행"},
    {"country": "LATAM", "ticker": "MELI", "code": "MELI", "name": "MercadoLibre (메르카도)",    "sector": "이커머스/핀테크"},
    {"country": "LATAM", "ticker": "PBR",  "code": "PBR",  "name": "Petrobras (페트로브라스)",   "sector": "에너지/고배당"},
    {"country": "LATAM", "ticker": "VALE", "code": "VALE", "name": "Vale (발레)",                "sector": "철광석/구리원자재"},
    {"country": "LATAM", "ticker": "AMX",  "code": "AMX",  "name": "América Móvil (아메리카모빌)", "sector": "통신/인프라"},
    # 10. 동남아 (5) - 미국 상장(NYSE/NASDAQ) 종목 한정 (ETF ASEA 연계)
    {"country": "ASEAN", "ticker": "SE",   "code": "SE",   "name": "Sea Limited (씨리미티드)",   "sector": "이커머스/핀테크"},
    {"country": "ASEAN", "ticker": "GRAB", "code": "GRAB", "name": "Grab Holdings (그랩)",       "sector": "슈퍼앱/모빌리티"},
    {"country": "ASEAN", "ticker": "TLK",  "code": "TLK",  "name": "Telkom Indonesia (텔콤인니)", "sector": "통신/데이터센터"},
    {"country": "ASEAN", "ticker": "FLEX", "code": "FLEX", "name": "Flex Ltd. (싱가포르EMS)",    "sector": "AI데이터센터/전력"},
    {"country": "ASEAN", "ticker": "VFS",  "code": "VFS",  "name": "VinFast Auto (빈패스트)",    "sector": "전기차/모빌리티"},
]

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분")

session = requests.Session()

# ==============================================================================
# 3. 공통 헬퍼 및 실시간 데이터 수집 함수
# ==============================================================================
def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None

def load_dividend_watchlist():
    path = "dividend_growth_watchlist.json"
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f).get("stocks", [])
    return []

def get_corp_map():
    cache_file = f".dart_corp_cache_{TODAY_STR}.json"
    if os.path.exists(cache_file):
        with open(cache_file, "r", encoding="utf-8") as f:
            return json.load(f)
    res = session.get(f"{DART_API_BASE}/corpCode.xml?crtfc_key={DART_API_KEY}", timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    mapping = {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
    }
    try:
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(mapping, f)
    except Exception:
        pass
    return mapping

def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    try:
        pr = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_raw = str(pr.get("closePrice") or "").replace(",", "").strip()
        if p_raw.isdigit():
            out["price"] = int(p_raw)
        out["chg_pct"] = safe_round(pr.get("fluctuationsRatio"), 2)
        integ = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        for item in (integ.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value") or "").replace(",", "").replace("%", "").replace("배", "").replace("원", "").strip()
            if k == "per":
                out["per"] = safe_round(v, 2)
            elif k == "pbr":
                out["pbr"] = safe_round(v, 2)
            elif k == "dividendYieldRatio":
                out["div_yield"] = safe_round(v, 2)
    except Exception:
        pass
    return out

def resolve_yf_candidates(symbol, market="", fallback_tickers=None):
    cands = [symbol]
    if market == "KR" and symbol.isdigit() and len(symbol) == 6:
        cands = [f"{symbol}.KS", f"{symbol}.KQ"]
    elif symbol.endswith(".KS"):
        cands = [symbol, symbol[:-3] + ".KQ"]
    if fallback_tickers:
        for fb in fallback_tickers:
            if fb not in cands:
                cands.append(fb)
    return cands

def fetch_yf_metrics(symbol, market="", fallback_tickers=None):
    cands = resolve_yf_candidates(symbol, market=market, fallback_tickers=fallback_tickers)
    for cand in cands:
        try:
            tk = yf.Ticker(cand)
            inf = {}
            try:
                inf = tk.info or {}
            except Exception:
                inf = {}
            hist = tk.history(period="6mo")
            price = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)
            if price is None and hist is not None and not hist.empty:
                price = safe_round(hist["Close"].iloc[-1], 2)
            if price is None:
                continue

            chg_1d = None
            ret_1m = None
            ret_6m = None
            if hist is not None and len(hist) >= 2:
                chg_1d = safe_round((hist["Close"].iloc[-1] / hist["Close"].iloc[-2] - 1) * 100, 2)
            if hist is not None and len(hist) >= 22:
                ret_1m = safe_round((hist["Close"].iloc[-1] / hist["Close"].iloc[-22] - 1) * 100, 2)
            if hist is not None and len(hist) >= 5:
                ret_6m = safe_round((hist["Close"].iloc[-1] / hist["Close"].iloc[0] - 1) * 100, 2)

            div_rate = inf.get("dividendRate")
            raw_dy = inf.get("dividendYield") or inf.get("trailingAnnualDividendYield")
            if price and div_rate:
                norm_dy = safe_round((float(div_rate) / float(price)) * 100, 2)
            elif raw_dy is not None:
                r_f = float(raw_dy)
                norm_dy = safe_round(r_f * 100, 2) if r_f < 0.35 else safe_round(r_f, 2)
            else:
                norm_dy = None

            return {
                "resolved_ticker": cand,
                "is_fallback_proxy": (cand != symbol and not cand.endswith(".KQ")),
                "currency": inf.get("currency", "USD"),
                "price": price,
                "chg_1d_pct": chg_1d,
                "ret_1m_pct": ret_1m,
                "ret_6m_pct": ret_6m,
                "per": safe_round(inf.get("trailingPE"), 2),
                "pbr": safe_round(inf.get("priceToBook"), 2),
                "roe_pct": safe_round(inf["returnOnEquity"] * 100, 1) if inf.get("returnOnEquity") is not None else None,
                "div_yield_pct": norm_dy,
            }
        except Exception:
            continue
    return {
        "resolved_ticker": symbol, "is_fallback_proxy": False, "currency": "N/A",
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
    }

def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=12):
    out = []
    if not corp_code:
        return out
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code, "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
        }, timeout=12).json()
        if dl.get("status") == "000":
            for d in (dl.get("list") or []):
                rdt = (d.get("rcept_dt") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                out.append({
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                    "url": f"{DART_VIEW_BASE}{rno}"
                })
    except Exception:
        pass
    return out

# ==============================================================================
# 4. 10개 권역 주요 5선(50종목) + 권역 ETF(10개) 통합 수집 및 ETF 관점 괴리 산출
# ==============================================================================
def collect_benchmarks_50_and_etfs():
    etf_metrics = {}

    def _fetch_etf(mkt_code, meta):
        m = fetch_yf_metrics(meta["etf"])
        return mkt_code, {
            "market": mkt_code,
            "region_label": meta["region_label"],
            "listing_rule": meta["listing_rule"],
            "etf_ticker": meta["etf"],
            "etf_name": meta["etf_name"],
            "price": m.get("price"),
            "chg_1d_pct": m.get("chg_1d_pct"),
            "ret_1m_pct": m.get("ret_1m_pct"),
            "ret_6m_pct": m.get("ret_6m_pct"),
            "div_yield_pct": m.get("div_yield_pct"),
            "per": m.get("per"),
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        for mkt_code, info in ex.map(lambda kv: _fetch_etf(kv[0], kv[1]), MARKET_ETF_BENCHMARKS.items()):
            etf_metrics[mkt_code] = info

    def _fetch_bench_item(item):
        c = item["country"]
        if c == "KR":
            rt = fetch_kr_realtime(item["code"])
            yf_m = fetch_yf_metrics(item["ticker"], market="KR") if rt.get("price") is None else {}
            m = {
                "resolved_ticker": item["ticker"],
                "is_fallback_proxy": False,
                "currency": "KRW",
                "price": rt.get("price") or yf_m.get("price"),
                "chg_1d_pct": rt.get("chg_pct") if rt.get("chg_pct") is not None else yf_m.get("chg_1d_pct"),
                "ret_1m_pct": yf_m.get("ret_1m_pct"),
                "ret_6m_pct": yf_m.get("ret_6m_pct"),
                "per": rt.get("per") or yf_m.get("per"),
                "pbr": rt.get("pbr") or yf_m.get("pbr"),
                "roe_pct": yf_m.get("roe_pct"),
                "div_yield_pct": rt.get("div_yield") or yf_m.get("div_yield_pct"),
            }
        else:
            m = fetch_yf_metrics(item["ticker"], market=c, fallback_tickers=item.get("fallback_tickers"))
        return {**item, **m}

    with ThreadPoolExecutor(max_workers=10) as ex:
        results = list(ex.map(_fetch_bench_item, GLOBAL_BENCHMARKS_50))

    # 권역별 Top 5 바스켓 vs 대표 ETF 알파 스프레드 산출
    etf_vs_top5_summary = []
    for mkt_code, etf_info in etf_metrics.items():
        peers = [r for r in results if r["country"] == mkt_code and r.get("price") is not None]
        r1m_list = [p["ret_1m_pct"] for p in peers if p.get("ret_1m_pct") is not None]
        r6m_list = [p["ret_6m_pct"] for p in peers if p.get("ret_6m_pct") is not None]
        per_list = sorted([p["per"] for p in peers if p.get("per") is not None and p["per"] > 0])
        pbr_list = sorted([p["pbr"] for p in peers if p.get("pbr") is not None and p["pbr"] > 0])

        avg_1m = safe_round(sum(r1m_list) / len(r1m_list), 2) if r1m_list else None
        avg_6m = safe_round(sum(r6m_list) / len(r6m_list), 2) if r6m_list else None
        etf_1m = etf_info.get("ret_1m_pct")
        etf_6m = etf_info.get("ret_6m_pct")

        spread_1m = safe_round(avg_1m - etf_1m, 2) if (avg_1m is not None and etf_1m is not None) else None
        spread_6m = safe_round(avg_6m - etf_6m, 2) if (avg_6m is not None and etf_6m is not None) else None

        etf_vs_top5_summary.append({
            **etf_info,
            "active_top5_count": len(peers),
            "top5_avg_ret_1m_pct": avg_1m,
            "top5_avg_ret_6m_pct": avg_6m,
            "top5_vs_etf_1m_alpha_pct": spread_1m,
            "top5_vs_etf_6m_alpha_pct": spread_6m,
            "top5_median_per": per_list[len(per_list) // 2] if per_list else None,
            "top5_median_pbr": pbr_list[len(pbr_list) // 2] if pbr_list else None,
        })

    return results, etf_vs_top5_summary

# ==============================================================================
# 5. 배당성장주 통합 스코어링 (다국가 확장 지원: KR + US + CN + 신흥/글로벌)
# ==============================================================================
def build_grouped_dividend_universe(watchlist, code_to_corp):
    kr_metrics_cache = {}
    parent_kr_codes = {
        item.get("parent_ticker") for item in watchlist
        if item.get("market") == "KR" and item.get("parent_ticker")
    }
    all_kr_codes = {item["ticker"] for item in watchlist if item.get("market") == "KR"} | parent_kr_codes

    def _fetch_kr_bundle(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(sc, market="KR") if rt.get("price") is None else {}
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=10)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    global_items = [item for item in watchlist if item.get("market") != "KR"]
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {
            ex.submit(fetch_yf_metrics, it["ticker"], it.get("market", ""), it.get("fallback_tickers")): it["ticker"]
            for it in global_items
        }
        for fut in as_completed(futs):
            tkr = futs[fut]
            global_metrics_cache[tkr] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item.get("market", "US")
        tkr = item["ticker"]
        p_tkr = item.get("parent_ticker", tkr)
        p_name = item.get("parent_name", item["name"])
        is_pref = item.get("is_preferred", False)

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
            rt, yf_m = bundle.get("rt", {}), bundle.get("yf", {})
            price = rt.get("price") or yf_m.get("price")
            dy = rt.get("div_yield") or yf_m.get("div_yield_pct")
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
                    "div_yield_pct": p_rt.get("div_yield") or p_yf.get("div_yield_pct"),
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
                grp["preferred_variants"].append({
                    "ticker": tkr, "name": item["name"], "price": price, "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy, "common_discount_pct": discount_pct,
                    "div_yield_spread_pct": dy_spread, "pref_bonus_score": bonus_pts
                })
        else:
            grp["common_metrics"] = global_metrics_cache.get(tkr, {})

        cm = grp["common_metrics"]
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            grp["unusual_flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in grp["disclosures_30d"]:
            if d.get("is_today"):
                grp["unusual_flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                grp["unusual_flags"].append(f"RedFlag:{d['title']}")

    scored_groups = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr = cm.get("pbr")
        per = cm.get("per")
        dy = cm.get("div_yield_pct")
        roe = cm.get("roe_pct")

        s_val = 30 if (pbr and pbr <= 0.8) else (22 if (pbr and pbr <= 1.2) else (15 if (per and per <= 12) else 10))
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
# 6. 한·미 전 시장 미편입 신규 레이더 (10개 권역 기준점 + 배당성장주 자동 제외)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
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

    seen_enrich = {}
    for group in (daily_top, weekly_top, monthly_top):
        for item in group:
            sc = item["ticker"]
            if sc not in seen_enrich:
                seen_enrich[sc] = fetch_kr_realtime(sc)
            item["metrics"] = seen_enrich[sc]
            item["events"] = item["events"][:4]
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
            for hit in (r.get("hits", {}).get("hits") or [])[:25]:
                src = hit.get("_source", {})
                disp = (src.get("display_names") or [""])[0]
                m_tkr = re.search(r"\(([A-Z]{1,5})\)", disp)
                if not m_tkr:
                    continue
                tkr = m_tkr.group(1)
                if tkr in excluded_tickers:
                    continue
                fdt = src.get("file_date", "")
                form = src.get("form", "")
                entry = us_hits.setdefault(tkr, {
                    "ticker": tkr, "name": disp, "market": "US",
                    "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "score": 0
                })
                entry["events"].append({"date": fdt, "title": f"SEC {form}"})
                entry["monthly_cnt"] += 1
                if fdt == TODAY_DASH:
                    entry["daily_cnt"] += 1
                    entry["score"] += 6
                elif fdt >= d7_dash:
                    entry["weekly_cnt"] += 1
                    entry["score"] += 3
                else:
                    entry["score"] += 1
        except Exception:
            continue
    top_us = sorted(us_hits.values(), key=lambda x: x["score"], reverse=True)[:5]
    for item in top_us:
        item["metrics"] = fetch_yf_metrics(item["ticker"], market="US")
        item["events"] = item["events"][:3]
    return top_us

# ==============================================================================
# 7. 출력 & AI 리포트 생성 (Google Docs + Naver Email + Gemini 3.8/3.5 폴백)
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id:
        return
    try:
        if GCP_SA_JSON:
            from google.oauth2 import service_account
            creds = service_account.Credentials.from_service_account_info(
                json.loads(GCP_SA_JSON), scopes=["https://" + "www.googleapis.com/auth/documents"]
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
        print(f"⚠️ [Google Docs 동기화 경고]: {e}")

def send_naver_email(subject, body_text):
    if not (NAVER_EMAIL and NAVER_APP_PASS):
        print("ℹ️ NAVER_APP_PASS 미설정 — 이메일 발송 건너뜀")
        return
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, RECEIVER_EMAIL, msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}")

def generate_ai_report(prompt):
    if not GEMINI_API_KEY:
        return "[경고] GEMINI_API_KEY 미설정으로 정량 원장 요약만 출력합니다."
    client = genai.Client(api_key=GEMINI_API_KEY)
    last_err = None
    for model_name in GEMINI_MODEL_CANDIDATES:
        for attempt in range(1, 3):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.2),
                )
                txt = getattr(resp, "text", None)
                if txt and txt.strip():
                    print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                    return txt.strip()
            except Exception as e:
                last_err = e
                err_msg = str(e)
                if any(k in err_msg for k in ("404", "429", "500", "503", "RESOURCE_EXHAUSTED", "UNAVAILABLE")):
                    time.sleep(2.0 * attempt)
                    break
                time.sleep(1.0)
    return f"[주의] Gemini 모델 일시 호출 실패(마지막 오류: {last_err}) — 수집된 원장 데이터를 참조하세요."

# ==============================================================================
# 8. 메인 실행 파이프라인
# ==============================================================================
def main():
    t0 = time.time()
    print(f"🚀 [1/5] OpenDART 기업코드 및 배당성장주 워치리스트 로드 ({NOW_KST})...")
    code_to_corp = get_corp_map()
    div_watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·DART 공시·Red Flag 점검 중...")
    core_records = []
    for sc, meta in CORE_AND_WATCHLIST.items():
        rt = fetch_kr_realtime(sc)
        discs = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        core_records.append({
            "ticker": sc, **meta, "realtime": rt,
            "today_disclosures": [d for d in discs if d["is_today"]],
            "recent_disclosures": discs[:6],
            "has_red_flag": any(d["is_red_flag"] for d in discs)
        })

    print("🌍 [3/5] 글로벌 10개 권역(기존 6개 + 신흥 4개: 베트남·인도·남미·동남아) 50종목 & 대표 ETF 10개 수집 중...")
    bench_50, etf_10_summary = collect_benchmarks_50_and_etfs()

    print("💰 [4/5] 배당성장주 통합 스코어링 & 10개 권역 중복 차단 신규 레이더 스캔 중...")
    div_scored = build_grouped_dividend_universe(div_watchlist, code_to_corp)
    country_counts = {}
    for g in div_scored:
        country_counts[g["market"]] = country_counts.get(g["market"], 0) + 1

    excluded_kr = set(CORE_AND_WATCHLIST.keys()) | {
        b["code"] for b in bench_50 if b["country"] == "KR"
    } | {
        it["ticker"] for it in div_watchlist if it.get("market") == "KR"
    }
    excluded_global = {
        b["ticker"] for b in bench_50 if b["country"] != "KR"
    } | {
        b["resolved_ticker"] for b in bench_50 if b.get("resolved_ticker")
    } | {
        v["etf"] for v in MARKET_ETF_BENCHMARKS.values()
    } | {
        it["ticker"] for it in div_watchlist if it.get("market") != "KR"
    }

    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_global)

    print("🧠 [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 통합 브리핑 생성 중...")
    ledger_payload = {
        "timestamp_kst": NOW_KST,
        "core_and_watchlist_8": core_records,
        "global_10_markets_etf_vs_top5": etf_10_summary,
        "global_benchmarks_50": bench_50,
        "dividend_growth_summary": {
            "total_tickers": len(div_watchlist),
            "unique_parent_groups": len(div_scored),
            "country_group_counts": country_counts,
            "top_15_groups": div_scored[:15],
            "flagged_groups": [g for g in div_scored if g["unusual_flags"]][:15],
        },
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자 증거기반 특수상황 감사관('깐깐한 김이사')이다.
[절대 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 오직 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 원장에 없는 수치는 절대 추정하지 말고 'N/A'로 표기하라.

[실시간 통합 원장 JSON]:
{json.dumps(ledger_payload, ensure_ascii=False)}

다음 5개 섹션으로 정교하게 브리핑을 작성하라:
1. **[🚨 오늘의 공시 & Red Flag 긴급 브리핑]**: 코어·관찰 8종목 및 배당성장주 중 금일 공시 또는 Red Flag(유상증자·CB/EB·배당삭감 등) 포착 건 우선 보고.
2. **[코어 보유 4종목 & 지정 관찰 4종목 정밀 점검표]**: 현재가, 목표 비중 밴드, 최신 DART 공시 접수번호(`doc_id`) 및 실행 의견.
3. **[글로벌 10개 권역(한·미·일·중·대만·홍콩 + 신흥 4개: 베트남·인도·남미·동남아) ETF 관점 & 주도주 50선 비교]**:
   - 각 권역 대표 ETF(EWY, SPY, EWJ, MCHI, EWT, EWH, VNM, INDA, ILF, ASEA) 수익률 대비 개별 5선 평균의 초과 알파(`top5_vs_etf_1m_alpha_pct`, `6m`)와 섹터 밸류에이션(PER/PBR 중앙값) 해석.
   - 특히 신흥 4개국(베트남: 자체시장/VNM ETF 보완, 인도: ADR+NSE 하이브리드/INDA, 남미·동남아: 미국 상장 한정/ILF·ASEA)의 자금 흐름 및 한국 보유주와의 밸류에이션 매력도 비교.
4. **[배당성장주 통합 Top 15 & 국가별 편성 현황]**: 우선주 배당 스프레드 가산점 반영 순위 및 특이 플래그 종목.
5. **[한·미 전 시장 미편입 신규 레이더 (일간/주간/월간 Top 5)]**: 기존 유니버스(코어8 + 10개국 50선 + ETF 10개 + 배당성장주) 제외 순수 신규 포착 종목 및 출처(`doc_id`).
"""
    ai_body = generate_ai_report(prompt)
    final_report = (
        f"# 📊 [AI 버크셔 정기 감사 브리핑] 10개 권역(선진·중화·신흥4) & 배당성장·특수상황 통합 리포트\n"
        f"- **갱신 시각:** {NOW_KST}\n\n{ai_body}"
    )

    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(f"[AI 버크셔] {NOW_DT.strftime('%m/%d %H:%M')} 10개 권역·공시 통합 브리핑", final_report)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {time.time() - t0:.1f}초)")

if __name__ == "__main__":
    main()
