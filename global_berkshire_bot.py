import os
import io
import sys
import json
import time
import math
import zipfile
import smtplib
import argparse
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from concurrent.futures import ThreadPoolExecutor, as_completed
from googleapiclient.discovery import build
from google import genai

# ==============================================================================
# 1. 환경 변수 및 기본 경로 설정
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip() or "pakjuny@naver.com"
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip() or NAVER_EMAIL
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"
SEC_HEADERS = {"User-Agent": f"GlobalBerkshireAudit/4.2 ({NAVER_EMAIL})"}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

CACHE_DIR = "cache"
REPORTS_DIR = "reports"
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(REPORTS_DIR, exist_ok=True)

# ==============================================================================
# 2. 유니버스 정의: [축 1] 코어·관찰 8종목 & [축 2] 글로벌 6개국 주요 5선(30종목)
# ==============================================================================
CORE_AND_WATCHLIST = {
    "016590": {"name": "신대양제지", "market": "KR", "role": "코어 보유 (목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업", "market": "KR", "role": "코어 1순위 (목표 24~30%)", "track": "고배당+소액상폐", "target_price": None},
    "028100": {"name": "동아지질", "market": "KR", "role": "코어 2순위 (목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스", "market": "KR", "role": "코어 3순위 (목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어", "market": "KR", "role": "지정 관찰 (목표 0~5%)", "track": "배당성장+자사주상폐", "target_price": None},
    "036560": {"name": "KZ정밀", "market": "KR", "role": "지정 관찰 (목표 0~5%)", "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI", "market": "KR", "role": "지정 관찰 (목표 0~5%)", "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스", "market": "KR", "role": "지정 관찰 (목표 0~5%)", "track": "고배당성장+자사주소각", "target_price": None},
}

DEFAULT_DIVIDEND_WATCHLIST = [
    {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
    {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "003550", "name": "LG", "market": "KR", "sector": "지주", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": False},
    {"ticker": "003555", "name": "LG우", "market": "KR", "sector": "지주", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": True},
    {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "가전/전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": False},
    {"ticker": "066575", "name": "LG전자우", "market": "KR", "sector": "가전/전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": True},
    {"ticker": "011780", "name": "금호석유", "market": "KR", "sector": "화학", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": False},
    {"ticker": "011785", "name": "금호석유우", "market": "KR", "sector": "화학", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": True},
    {"ticker": "105560", "name": "KB금융", "market": "KR", "sector": "금융지주", "parent_ticker": "105560", "parent_name": "KB금융", "is_preferred": False},
    {"ticker": "086790", "name": "하나금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "086790", "parent_name": "하나금융지주", "is_preferred": False},
    {"ticker": "KO", "name": "코카콜라", "market": "US", "sector": "필수소비재", "parent_ticker": "KO", "parent_name": "코카콜라", "is_preferred": False},
    {"ticker": "JNJ", "name": "존슨앤존슨", "market": "US", "sector": "헬스케어", "parent_ticker": "JNJ", "parent_name": "존슨앤존슨", "is_preferred": False},
]

GLOBAL_BENCHMARKS_30 = [
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스", "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차", "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업", "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector": "전력기기"},
    {"country": "US", "ticker": "AAPL", "code": "AAPL", "name": "애플", "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA", "code": "NVDA", "name": "엔비디아", "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA", "code": "TSLA", "name": "테슬라", "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳", "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT", "code": "CAT", "name": "캐터필러", "sector": "인프라/중공업"},
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론", "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트", "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타", "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치", "sector": "전력인프라/IT"},
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC", "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA", "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD", "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA", "sector": "전력기기"},
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC", "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍", "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)", "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭", "sector": "변압기/전력"},
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트", "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체", "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미", "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기", "sector": "전력/중공업"},
]

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분")

session = requests.Session()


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
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
                stocks = data.get("stocks", data) if isinstance(data, dict) else data
                if stocks:
                    return stocks
        except Exception as e:
            print(f"⚠️ dividend_growth_watchlist.json 파싱 실패 (기본 내장 리스트 사용): {e}", flush=True)
    return DEFAULT_DIVIDEND_WATCHLIST


# ==============================================================================
# 3. 데이터 수집 모듈 (일일 캐시 + 시세/밸류에이션 + OpenDART + SEC EDGAR)
# ==============================================================================
def get_corp_map():
    cache_file = os.path.join(CACHE_DIR, f"corp_code_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                cached = json.load(f)
                return cached["code_to_corp"], cached["corp_to_code"], cached["corp_to_name"]
        except Exception:
            pass

    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=30)
    res.raise_for_status()
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))

    code_to_corp, corp_to_code, corp_to_name = {}, {}, {}
    for x in root.findall("list"):
        sc = (x.findtext("stock_code") or "").strip()
        cc = (x.findtext("corp_code") or "").strip()
        nm = (x.findtext("corp_name") or "").strip()
        if len(sc) == 6 and cc:
            code_to_corp[sc] = cc
            corp_to_code[cc] = sc
            corp_to_name[sc] = nm

    try:
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump({"code_to_corp": code_to_corp, "corp_to_code": corp_to_code, "corp_to_name": corp_to_name}, f, ensure_ascii=False)
    except Exception:
        pass

    return code_to_corp, corp_to_code, corp_to_name


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "mcap_eok": None}
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "")
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass

    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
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
    return out


def fetch_yf_metrics(yf_ticker):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None, "payout_pct": None
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="6mo", auto_adjust=True)
        if not hist.empty and len(hist) >= 2:
            c = hist["Close"]
            out["price"] = safe_round(c.iloc[-1], 2)
            out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
            if len(c) >= 21:
                out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
            out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)

        inf = tk.info or {}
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
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20):
    items = []
    if not corp_code:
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
                items.append({
                    "date": rdt, "title": rnm, "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_7d": (rdt >= D7_STR),
                    "is_positive": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                    "url": f"{DART_VIEW_BASE}{rno}"
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 4. 한·미 전 시장 미보유 신규 레이더 (일간 / 주간 / 월간 포착)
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
    daily_top = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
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
                entry["events"].append({"date": fdt, "title": f"SEC {fm} ({q_str[:18]})", "doc_id": h.get("_id", "")})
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

    enriched = {}
    for grp in (daily_us, weekly_us, monthly_us):
        for item in grp:
            tkr = item["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_metrics(tkr)
            item["metrics"] = enriched[tkr]
            item["events"] = item["events"][:3]
    return {"daily": daily_us, "weekly": weekly_us, "monthly": monthly_us}


# ==============================================================================
# 5. 배당성장주 보통주 통합 분류 및 우선주 배당 우위 가산점 산출
# ==============================================================================
def build_grouped_dividend_universe(watchlist, code_to_corp):
    parent_kr_codes = {item.get("parent_ticker", item["ticker"]) for item in watchlist if item["market"] == "KR"}

    def _fetch_kr_bundle(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=10)
        return sc, rt, yf_m, disc

    kr_metrics_cache = {}
    all_kr_codes = {item["ticker"] for item in watchlist if item["market"] == "KR"} | parent_kr_codes
    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    us_cn_items = [item for item in watchlist if item["market"] != "KR"]
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it["ticker"]): it["ticker"] for it in us_cn_items}
        for fut in as_completed(futs):
            global_metrics_cache[futs[fut]] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item["market"]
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
        pbr, per, dy, roe = cm.get("pbr"), cm.get("per"), cm.get("div_yield_pct"), cm.get("roe_pct")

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


def collect_benchmarks_30(code_to_corp):
    def _worker(b):
        ym = fetch_yf_metrics(b["ticker"])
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
            if rt.get("div_yield"):
                ym["div_yield_pct"] = rt["div_yield"]
            disc = fetch_dart_disclosures(code_to_corp.get(b["code"], ""), bgn_de=D30_STR, page_count=5)[:3]
        return {**b, "metrics": ym, "recent_disclosures": disc}

    with ThreadPoolExecutor(max_workers=10) as ex:
        return list(ex.map(_worker, GLOBAL_BENCHMARKS_30))


# ==============================================================================
# 6. Google Docs 동기화 및 네이버 메일 발송 (실패 시 명시적 에러 발생)
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id or not GCP_SA_JSON:
        print("ℹ️ Google Docs 연동 생략 (GOOGLE_DOC_ID 또는 GCP_SA_JSON 미설정)", flush=True)
        return
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON), scopes=["https://www.googleapis.com/auth/documents"]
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
    except Exception as e:
        print(f"⚠️ [Google Docs 오류 - 계속 진행]: {e}", flush=True)


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise RuntimeError("❌ NAVER_APP_PASS 환경변수가 비어 있어 메일을 발송할 수 없습니다. GitHub Secrets를 확인하세요.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=25) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}", flush=True)


# ==============================================================================
# 7. 통합 파이프라인 메인 실행부 (어떤 --mode 값에도 안전 폴백 보장)
# ==============================================================================
def run_audit(mode_arg):
    t0 = time.time()
    raw_mode = (mode_arg or "").strip().lower()
    mode = raw_mode if raw_mode in ("daily", "weekly", "monthly") else "daily"

    print(f"⚙️ 실행 모드 확정: 요청='{mode_arg}' -> 적용='{mode}' | 기준시각: {NOW_KST}", flush=True)
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("❌ DART_API_KEY 또는 GEMINI_API_KEY 환경변수가 비어 있습니다. GitHub Secrets를 확인하세요.")

    print("🚀 [1/5] OpenDART 기업코드 및 배당성장주 워치리스트 로드 중...", flush=True)
    code_to_corp, _, _ = get_corp_map()
    watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·공시·목표가 괴리율 점검 중...", flush=True)
    core_records = []
    for code, meta in CORE_AND_WATCHLIST.items():
        rt = fetch_kr_realtime(code)
        disc = fetch_dart_disclosures(code_to_corp.get(code, ""), bgn_de=D90_STR, page_count=15)
        tp = meta.get("target_price")
        gap_pct = safe_round((tp / rt["price"] - 1) * 100, 1) if (tp and rt.get("price")) else None
        core_records.append({
            "ticker": code, "name": meta["name"], "role": meta["role"], "track": meta["track"],
            "metrics": rt, "target_price": tp, "upside_to_target_pct": gap_pct,
            "today_disclosures": [d for d in disc if d["is_today"]],
            "recent_disclosures": disc[:5]
        })

    print("🌍 [3/5] 6개국 주요 5선(개별 30종목) 전수 데이터 수집 중...", flush=True)
    benchmarks_30 = collect_benchmarks_30(code_to_corp)

    print("💰 [4/5] 배당성장주 통합 스코어링 & 한·미 전 시장 신규 레이더 스캔 중...", flush=True)
    div_groups = build_grouped_dividend_universe(watchlist, code_to_corp)
    div_top15 = div_groups[:15]
    div_unusual = [g for g in div_groups if g["unusual_flags"]][:20]

    excluded_kr = set(CORE_AND_WATCHLIST.keys()) | {b["code"] for b in GLOBAL_BENCHMARKS_30 if b["country"] == "KR"}
    for w in watchlist:
        if w["market"] == "KR":
            excluded_kr.add(w["ticker"])
            excluded_kr.add(w.get("parent_ticker", w["ticker"]))
    excluded_us = {b["ticker"].upper() for b in GLOBAL_BENCHMARKS_30 if b["country"] == "US"} | {
        w["ticker"].upper() for w in watchlist if w["market"] == "US"
    }

    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    payload = {
        "mode": mode,
        "timestamp_kst": NOW_KST,
        "section1_core_and_watchlist_8": core_records,
        "section2_dividend_top15_grouped": div_top15,
        "section2_dividend_unusual_alerts": div_unusual,
        "section3_global_benchmarks_30_individual": benchmarks_30,
        "section4_new_radar_kr": kr_radar,
        "section4_new_radar_us": us_radar,
    }

    # reports/*.json 원장 선저장 (Upload Artifact 보장)
    ts_file = NOW_DT.strftime("%Y%m%d_%H%M%S")
    json_path = os.path.join(REPORTS_DIR, f"berkshire_audit_{mode}_{ts_file}.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    print(f"💾 수집 원장 저장 완료: {json_path}", flush=True)

    print("🧠 [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 통합 브리핑 생성 중...", flush=True)
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자 증거기반 감사관이다.
절대 투자금액(원/달러 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 사용하라.
데이터가 None인 항목은 추정하지 말고 'N/A'로 표기하라.

[실행 모드]: {mode.upper()} | [기준 시각]: {NOW_KST}
[통합 수집 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 4개 섹션을 빠짐없이 체계적으로 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 정밀 브리핑]
- 각 8종목의 현재가, 일간 등락률, 목표가 괴리율, 최근 공시(접수번호 `doc_id` 명시) 및 Red Flag(유증·CB·자사주 처분 등) 점검 결과를 표와 핵심 코멘트로 제시하라.

## 2. [배당성장주 유니버스 (보통주 통합 분류 & 우선주 배당 우위 분석)]
- 우선주는 모회사 보통주 기준으로 통합 분류하되, 보통주 대비 우선주의 **할인율과 초과 배당수익률(배당 우위 가산점)**이 돋보이는 종목을 강조하라.
- 통합 스코어 상위 종목표와 당일 급등락(±4% 이상)·금일 공시·Red Flag 특이점을 요약하라.

## 3. [글로벌 6개국 주요 5선 — 개별 30종목 전수 투자 분석]
- 한국(5)·미국(5)·일본(5)·중국(5)·대만(5)·홍콩(5) 총 30개 개별 종목 전수에 대해 현재가, 1D/1M/6M 수익률, PER, PBR, ROE, 배당수익률을 국가별 표로 제시하고, 각 종목의 핵심 투자 코멘트(1~2줄)를 작성하라.

## 4. [한·미 전 시장 미보유 신규 레이더 (일간 · 주간 · 월간 추천 포착)]
- 순수 신규 포착 종목(`section4_new_radar_kr`, `section4_new_radar_us`)을 **일간(24h) / 주간(7d) / 월간(30d)** 단위로 구분하여 공시 근거(`doc_id`)와 밸류에이션, AI 버크셔의 매수 검토 의견을 제시하라.
"""

    report_body = None
    used_model = "gemini-2.5-pro"
    for candidate_model in ("gemini-2.5-pro", "gemini-2.5-flash"):
        try:
            resp = client.models.generate_content(model=candidate_model, contents=prompt)
            if resp and getattr(resp, "text", None):
                report_body = resp.text
                used_model = candidate_model
                break
        except Exception as e:
            print(f"⚠️ 모델 {candidate_model} 호출 실패, 다음 모델 시도: {e}", flush=True)

    if not report_body:
        raise RuntimeError("❌ Gemini 브리핑 본문 생성에 실패했습니다. GEMINI_API_KEY 할당량을 확인하세요.")

    print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {used_model}", flush=True)

    session_tag = "아침(08:30) 미장마감·국장개장전" if NOW_DT.hour < 14 else "저녁(20:30) 국장·아시아마감"
    full_report = (
        f"# 📊 [AI 버크셔 통합 감사 리포트 | {mode.upper()}] {session_tag}\n"
        f"- **발송 시각:** {NOW_KST} | **생성 모델:** {used_model}\n\n"
        f"{report_body}"
    )

    md_path = os.path.join(REPORTS_DIR, f"berkshire_audit_{mode}_{ts_file}.md")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(full_report)

    update_google_doc(GOOGLE_DOC_ID, full_report)
    send_naver_email(f"[AI 버크셔 통합브리핑-{mode.upper()}] {NOW_DT.strftime('%m/%d %H:%M')} ({session_tag})", full_report)

    elapsed = round(time.time() - t0, 1)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {elapsed}초)", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Global Berkshire Audit Bot")
    parser.add_argument("--mode", default="daily", help="Execution mode: daily, weekly, or monthly")
    args, _ = parser.parse_known_args()
    run_audit(args.mode)


if __name__ == "__main__":
    main()
