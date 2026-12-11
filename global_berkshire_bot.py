#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Investment Committee Bot v7.2
- Fixes Naver SMTP env var mapping (NAVER_EMAIL / NAVER_USER & NAVER_APP_PASS / NAVER_APP_PW)
- Updates Gemini model router to active 3.5/3.8 models (eliminates 404 retries)
- Parallel data collection: 7 Macro indicators, 10 Regional ETFs, 8-country x 30-sector leaders (240 stocks),
  Core/Watchlist 8 stocks, Top 80 Dividend Growth universe, KR/US Daily/Weekly/Monthly Top 5 Special Situations
- Generates JSON ledger, Markdown report, Naver-compatible inline-HTML email, and optional Google Docs sync
"""

import os
import re
import io
import json
import time
import math
import zipfile
import smtplib
import sqlite3
import tempfile
import datetime
import xml.etree.ElementTree as ET
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.mime.application import MIMEApplication
from concurrent.futures import ThreadPoolExecutor, as_completed

import requests
import pandas as pd
import yfinance as yf

try:
    from google import genai
    from google.genai import types
except ImportError:
    genai = None

# ==============================================================================
# 1. CONFIGURATION & ENVIRONMENT VARIABLES (Dual-Key Fallback Support)
# ==============================================================================
KST = datetime.timezone(datetime.timedelta(hours=9))
NOW_KST = datetime.datetime.now(KST)
TODAY_STR = NOW_KST.strftime("%Y-%m-%d")
TODAY_COMPACT = NOW_KST.strftime("%Y%m%d")

DART_API_KEY = os.getenv("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "").strip()

# Support both workflow secret names (NAVER_EMAIL / NAVER_APP_PASS) and legacy names (NAVER_USER / NAVER_APP_PW)
NAVER_USER = (os.getenv("NAVER_EMAIL") or os.getenv("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PW = (os.getenv("NAVER_APP_PASS") or os.getenv("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = (os.getenv("RECEIVER_EMAIL") or NAVER_USER).strip()

GOOGLE_DOC_ID = os.getenv("GOOGLE_DOC_ID", "").strip()
GCP_SA_JSON = os.getenv("GCP_SA_JSON", "").strip()

REPORT_DIR = "reports"
CACHE_DIR = "cache"
os.makedirs(REPORT_DIR, exist_ok=True)
os.makedirs(CACHE_DIR, exist_ok=True)

# Prevent yfinance SQLite cache lock in multi-threaded GitHub Actions runners
try:
    yf_cache_dir = tempfile.mkdtemp(prefix="yf_cache_")
    yf.set_tz_cache_location(yf_cache_dir)
except Exception:
    pass

SEC_HEADERS = {
    "User-Agent": "AIBerkshireAuditBot/7.2 (contact: pakjuny@naver.com)",
    "Accept-Encoding": "gzip, deflate",
}

# ==============================================================================
# 2. DEFAULT UNIVERSE (Overridden if portfolio_config.json / watchlist exist)
# ==============================================================================
DEFAULT_CORE_WATCH = [
    {"ticker": "005930.KS", "dart_code": "00126380", "name": "삼성전자", "role": "CORE", "target_weight": 20.0},
    {"ticker": "005380.KS", "dart_code": "00164742", "name": "현대차", "role": "CORE", "target_weight": 15.0},
    {"ticker": "105560.KS", "dart_code": "00688996", "name": "KB금융", "role": "CORE", "target_weight": 15.0},
    {"ticker": "BRK-B", "cik": "0001067983", "name": "Berkshire Hathaway", "role": "CORE", "target_weight": 20.0},
    {"ticker": "AAPL", "cik": "0000320193", "name": "Apple Inc.", "role": "WATCH", "target_weight": 10.0},
    {"ticker": "GOOGL", "cik": "0001652044", "name": "Alphabet Inc.", "role": "WATCH", "target_weight": 10.0},
    {"ticker": "000660.KS", "dart_code": "00164779", "name": "SK하이닉스", "role": "WATCH", "target_weight": 5.0},
    {"ticker": "035420.KS", "dart_code": "00266961", "name": "NAVER", "role": "WATCH", "target_weight": 5.0},
]

REGION_ETFS = [
    ("EWY", "한국 (MSCI Korea)"),
    ("SPY", "미국 (S&P 500)"),
    ("EWJ", "일본 (MSCI Japan)"),
    ("MCHI", "중국 (MSCI China)"),
    ("EWT", "대만 (MSCI Taiwan)"),
    ("EWH", "홍콩 (MSCI Hong Kong)"),
    ("VNM", "베트남 (VanEck Vietnam)"),
    ("INDA", "인도 (MSCI India)"),
    ("ILF", "중남미 (S&P Latin America 40)"),
    ("ASEA", "아세안 (FTSE ASEAN 40)"),
]

FRED_SERIES = [
    ("BAMLH0A0HYM2", "미 하이일드 스프레드 (%)"),
    ("BAMLH0A0HYM2EY", "미 하이일드 유효수익률 (%)"),
    ("VIXCLS", "CBOE 변동성 지수 (VIX)"),
    ("T10Y2Y", "미 장단기 금리차 (10Y-2Y, %p)"),
    ("DGS10", "미 국채 10년물 명목금리 (%)"),
    ("DFII10", "미 국채 10년물 실질금리 (%)"),
    ("NFCI", "시카고 연은 금융상황지수"),
]

# Representative 8-country x 30-sector leaders (240 tickers)
COUNTRY_SECTOR_LEADERS = {
    "KR": [
        "005930.KS", "000660.KS", "373220.KS", "207940.KS", "005380.KS",
        "000270.KS", "068270.KS", "105560.KS", "055550.KS", "005490.KS",
        "035420.KS", "035720.KS", "051910.KS", "006400.KS", "012330.KS",
        "028260.KS", "066570.KS", "003550.KS", "032830.KS", "086790.KS",
        "015760.KS", "034020.KS", "009540.KS", "010130.KS", "017670.KS",
        "030200.KS", "033780.KS", "096770.KS", "011200.KS", "259960.KS"
    ],
    "US": [
        "AAPL", "MSFT", "NVDA", "AMZN", "GOOGL", "META", "BRK-B", "LLY", "AVGO", "JPM",
        "TSLA", "WMT", "XOM", "UNH", "V", "MA", "PG", "COST", "JNJ", "HD",
        "ORCL", "ABBV", "BAC", "KO", "CRM", "CVX", "MRK", "NFLX", "AMD", "PEP"
    ],
    "JP": [
        "7203.T", "6758.T", "8306.T", "6501.T", "6861.T", "9983.T", "8035.T", "9432.T", "8316.T", "4063.T",
        "6098.T", "8058.T", "8001.T", "7974.T", "4502.T", "4568.T", "6367.T", "9984.T", "7267.T", "8411.T",
        "8766.T", "2914.T", "6902.T", "6273.T", "7741.T", "9433.T", "8031.T", "5108.T", "6702.T", "4519.T"
    ],
    "CN": [
        "600519.SS", "601398.SS", "601857.SS", "601288.SS", "600941.SS", "601988.SS", "600036.SS", "601318.SS", "600900.SS", "601088.SS",
        "000858.SZ", "300750.SZ", "002594.SZ", "000333.SZ", "600276.SS", "601166.SS", "600030.SS", "601899.SS", "600309.SS", "002415.SZ",
        "601668.SS", "600887.SS", "601328.SS", "600028.SS", "601628.SS", "000001.SZ", "600585.SS", "601888.SS", "002714.SZ", "300760.SZ"
    ],
    "TW": [
        "2330.TW", "2317.TW", "2454.TW", "2308.TW", "2382.TW", "2881.TW", "2882.TW", "2412.TW", "3711.TW", "2303.TW",
        "2891.TW", "1301.TW", "1303.TW", "2002.TW", "1216.TW", "2886.TW", "3231.TW", "2357.TW", "2884.TW", "3008.TW",
        "2345.TW", "2379.TW", "3034.TW", "2327.TW", "5880.TW", "2885.TW", "2892.TW", "1101.TW", "2207.TW", "2603.TW"
    ],
    "HK": [
        "0700.HK", "9988.HK", "0939.HK", "0941.HK", "1299.HK", "3690.HK", "0005.HK", "0388.HK", "2318.HK", "0883.HK",
        "9618.HK", "1810.HK", "0016.HK", "0001.HK", "0002.HK", "0003.HK", "0011.HK", "0027.HK", "1928.HK", "2388.HK",
        "0066.HK", "0669.HK", "1109.HK", "0688.HK", "2020.HK", "9999.HK", "1024.HK", "9888.HK", "2269.HK", "1211.HK"
    ],
    "VN": [
        "VCB.VN", "VHM.VN", "VIC.VN", "BID.VN", "CTG.VN", "GAS.VN", "HPG.VN", "FPT.VN", "MSN.VN", "VNM.VN",
        "TCB.VN", "VPB.VN", "MBB.VN", "ACB.VN", "MWG.VN", "SAB.VN", "PLX.VN", "GVR.VN", "VJC.VN", "HDB.VN",
        "STB.VN", "SSI.VN", "VRE.VN", "BCM.VN", "POW.VN", "BVH.VN", "TPB.VN", "VIB.VN", "SHB.VN", "DGC.VN"
    ],
    "IN": [
        "RELIANCE.NS", "TCS.NS", "HDFCBANK.NS", "BHARTIARTL.NS", "ICICIBANK.NS", "INFY.NS", "SBIN.NS", "LICI.NS", "ITC.NS", "HINDUNILVR.NS",
        "LT.NS", "BAJFINANCE.NS", "HCLTECH.NS", "MARUTI.NS", "SUNPHARMA.NS", "ADANIENT.NS", "KOTAKBANK.NS", "TITAN.NS", "ONGC.NS", "TATAMOTORS.NS",
        "AXISBANK.NS", "NTPC.NS", "ULTRACEMCO.NS", "ADANIPORTS.NS", "ASIANPAINT.NS", "COALINDIA.NS", "WIPRO.NS", "POWERGRID.NS", "M&M.NS", "BAJAJFINSV.NS"
    ],
}

DEFAULT_DIVIDEND_WATCHLIST = [
    "005930.KS", "005935.KS", "005380.KS", "005385.KS", "005387.KS", "000270.KS", "105560.KS", "055550.KS",
    "086790.KS", "316140.KS", "138930.KS", "175330.KS", "024110.KS", "032830.KS", "000810.KS", "005830.KS",
    "017670.KS", "030200.KS", "032640.KS", "033780.KS", "003550.KS", "003555.KS", "051915.KS", "066575.KS",
    "000100.KS", "005490.KS", "010130.KS", "015760.KS", "036460.KS", "029780.KS", "071050.KS", "006800.KS",
    "005940.KS", "016360.KS", "039490.KS", "001040.KS", "004990.KS", "078930.KS", "000880.KS", "267250.KS",
    "KO", "PG", "JNJ", "PEP", "MCD", "WMT", "TGT", "LOW", "HD", "ABBV",
    "CVX", "XOM", "JPM", "BAC", "BLK", "TROW", "AFL", "CB", "TRV", "MMC",
    "ADP", "PAYX", "ITW", "EMR", "MMM", "CAT", "DE", "UNP", "NSC", "GD",
    "LMT", "RTX", "SO", "DUK", "NEE", "ED", "VZ", "T", "O", "MAIN"
]

# ==============================================================================
# 3. UTILITY & SAFE MATH HELPERS
# ==============================================================================
def safe_float(val, default=None):
    try:
        if val is None:
            return default
        f = float(val)
        if math.isnan(f) or math.isinf(f):
            return default
        return f
    except Exception:
        return default


def safe_round(val, digits=2, default=None):
    f = safe_float(val, default=None)
    return round(f, digits) if f is not None else default


def load_json_if_exists(path, default):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception as e:
            print(f"[경고] {path} 로드 실패 ({e}), 기본값 사용")
    return default


# ==============================================================================
# 4. STEP [1/5]: 7 MACRO INDICATORS & DART / SEC CIK MAPPING
# ==============================================================================
def fetch_single_fred(series_id, label):
    url = "https://" + f"fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    try:
        r = requests.get(url, timeout=15)
        r.raise_for_status()
        df = pd.read_csv(io.StringIO(r.text))
        df.columns = ["DATE", "VALUE"]
        df["VALUE"] = pd.to_numeric(df["VALUE"], errors="coerce")
        df = df.dropna().reset_index(drop=True)
        if df.empty:
            return {"id": series_id, "label": label, "latest": None}

        latest = float(df.iloc[-1]["VALUE"])
        latest_date = str(df.iloc[-1]["DATE"])

        def diff_n(n):
            if len(df) > n:
                return round(latest - float(df.iloc[-1 - n]["VALUE"]), 3)
            return None

        return {
            "id": series_id,
            "label": label,
            "date": latest_date,
            "latest": round(latest, 3),
            "d1": diff_n(1),
            "w1": diff_n(5),
            "m1": diff_n(21),
            "m6": diff_n(126),
        }
    except Exception as e:
        return {"id": series_id, "label": label, "latest": None, "error": str(e)}


def sync_dart_corp_codes():
    cache_file = os.path.join(CACHE_DIR, f"dart_corp_{TODAY_COMPACT}.json")
    if os.path.exists(cache_file):
        return load_json_if_exists(cache_file, {})
    if not DART_API_KEY:
        return {}
    url = "https://" + f"opendart.fss.or.kr/api/corpCode.xml?crtfc_key={DART_API_KEY}"
    try:
        r = requests.get(url, timeout=25)
        r.raise_for_status()
        with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
            xml_bytes = zf.read("CORPCODE.xml")
        root = ET.fromstring(xml_bytes)
        mapping = {}
        for item in root.findall("list"):
            stock_code = (item.findtext("stock_code") or "").strip()
            corp_code = (item.findtext("corp_code") or "").strip()
            corp_name = (item.findtext("corp_name") or "").strip()
            if stock_code:
                mapping[stock_code] = {"corp_code": corp_code, "corp_name": corp_name}
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(mapping, f, ensure_ascii=False)
        return mapping
    except Exception as e:
        print(f"[경고] DART 기업코드 동기화 실패: {e}")
        return {}


def sync_sec_cik_map():
    cache_file = os.path.join(CACHE_DIR, f"sec_cik_{TODAY_COMPACT}.json")
    if os.path.exists(cache_file):
        return load_json_if_exists(cache_file, {})
    url = "https://" + "www.sec.gov/files/company_tickers.json"
    try:
        r = requests.get(url, headers=SEC_HEADERS, timeout=20)
        r.raise_for_status()
        raw = r.json()
        mapping = {}
        for _, v in raw.items():
            ticker = str(v.get("ticker", "")).upper()
            cik = str(v.get("cik_str", "")).zfill(10)
            title = str(v.get("title", ""))
            if ticker:
                mapping[ticker] = {"cik": cik, "title": title}
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(mapping, f, ensure_ascii=False)
        return mapping
    except Exception as e:
        print(f"[경고] SEC CIK 매핑 동기화 실패: {e}")
        return {}


def step1_macro_and_mappings():
    print("[1/5] 7대 거시지표 & DART 기업코드 · SEC EDGAR CIK 매핑 병렬 수집 중...")
    macros = []
    dart_map = {}
    sec_map = {}
    with ThreadPoolExecutor(max_workers=9) as ex:
        macro_futures = {ex.submit(fetch_single_fred, sid, lbl): sid for sid, lbl in FRED_SERIES}
        f_dart = ex.submit(sync_dart_corp_codes)
        f_sec = ex.submit(sync_sec_cik_map)

        for fut in as_completed(macro_futures):
            macros.append(fut.result())
        dart_map = f_dart.result()
        sec_map = f_sec.result()

    order = {sid: idx for idx, (sid, _) in enumerate(FRED_SERIES)}
    macros.sort(key=lambda x: order.get(x["id"], 99))
    return macros, dart_map, sec_map


# ==============================================================================
# 5. BATCH PRICE & TREND ENGINE (STEPS [2/5] & [3/5])
# ==============================================================================
def download_batch_history(tickers, period="1y"):
    unique_tickers = sorted(list(set(t for t in tickers if t)))
    results = {}
    if not unique_tickers:
        return results

    chunk_size = 60
    for i in range(0, len(unique_tickers), chunk_size):
        chunk = unique_tickers[i : i + chunk_size]
        try:
            df = yf.download(
                chunk,
                period=period,
                interval="1d",
                group_by="ticker",
                progress=False,
                threads=False,  # SQLite lock-free
                auto_adjust=True,
            )
            if df is None or df.empty:
                continue

            if len(chunk) == 1:
                t = chunk[0]
                close_s = df["Close"].dropna() if "Close" in df else pd.Series(dtype=float)
                if not close_s.empty:
                    results[t] = close_s
            else:
                for t in chunk:
                    try:
                        if t in df.columns.get_level_values(0):
                            close_s = df[t]["Close"].dropna()
                            if not close_s.empty:
                                results[t] = close_s
                    except Exception:
                        continue
        except Exception as e:
            print(f"[경고] 배치 시세 일부 구간 지연 ({chunk[0]}..): {e}")
    return results


def compute_trend_metrics(close_s):
    if close_s is None or len(close_s) < 2:
        return None
    curr = float(close_s.iloc[-1])

    def ret_n(n):
        if len(close_s) > n:
            prev = float(close_s.iloc[-1 - n])
            if prev > 0:
                return round((curr / prev - 1.0) * 100.0, 2)
        return None

    ma20 = float(close_s.tail(20).mean()) if len(close_s) >= 20 else curr
    ma60 = float(close_s.tail(60).mean()) if len(close_s) >= 60 else ma20
    high_52w = float(close_s.max())
    dd_52w = round((curr / high_52w - 1.0) * 100.0, 2) if high_52w > 0 else 0.0

    if curr > ma20 > ma60:
        decision = "STRONG_HOLD"
    elif curr >= ma60:
        decision = "HOLD"
    elif dd_52w < -25.0 and curr < ma20 < ma60:
        decision = "AVOID"
    else:
        decision = "TRIM_OR_WATCH"

    return {
        "price": round(curr, 2),
        "r1d": ret_n(1),
        "r1w": ret_n(5),
        "r1m": ret_n(21),
        "r6m": ret_n(126),
        "ma20": round(ma20, 2),
        "ma60": round(ma60, 2),
        "dd_52w": dd_52w,
        "decision": decision,
    }


def step2_etfs_and_sector_leaders():
    print("[2/5] 글로벌 10개 권역 ETF & 8개국 30업종 시총 대표주(240종목) 수집 중...")
    all_tickers = [t for t, _ in REGION_ETFS]
    for lst in COUNTRY_SECTOR_LEADERS.values():
        all_tickers.extend(lst)

    hist_map = download_batch_history(all_tickers, period="1y")

    etf_rows = []
    for t, label in REGION_ETFS:
        m = compute_trend_metrics(hist_map.get(t))
        etf_rows.append({"ticker": t, "region": label, **(m or {"price": None, "decision": "N/A"})})

    country_summary = {}
    for country, t_list in COUNTRY_SECTOR_LEADERS.items():
        items = []
        counts = {"STRONG_HOLD": 0, "HOLD": 0, "TRIM_OR_WATCH": 0, "AVOID": 0}
        for t in t_list:
            m = compute_trend_metrics(hist_map.get(t))
            if m:
                counts[m["decision"]] = counts.get(m["decision"], 0) + 1
                items.append({"ticker": t, **m})
        items.sort(key=lambda x: (x.get("r1m") or -999), reverse=True)
        country_summary[country] = {
            "evaluated": len(items),
            "counts": counts,
            "top3": items[:3],
            "bottom2": items[-2:] if len(items) >= 2 else [],
        }

    return etf_rows, country_summary, hist_map


def fetch_stock_fundamentals(ticker):
    try:
        tk = yf.Ticker(ticker)
        info = tk.info or {}
        name = info.get("shortName") or info.get("longName") or ticker
        pbr = safe_round(info.get("priceToBook"), 2)
        per = safe_round(info.get("trailingPE") or info.get("forwardPE"), 2)
        roe = safe_round((info.get("returnOnEquity") or 0) * 100, 2) if info.get("returnOnEquity") is not None else None
        div_y = safe_round((info.get("dividendYield") or 0) * 100, 2) if info.get("dividendYield") is not None else 0.0
        if div_y and div_y > 25.0:  # Normalize already-percent values from yfinance
            div_y = round(div_y / 100.0, 2)
        return {
            "ticker": ticker,
            "name": name,
            "pbr": pbr,
            "per": per,
            "roe": roe,
            "div_yield": div_y,
        }
    except Exception:
        return {"ticker": ticker, "name": ticker, "pbr": None, "per": None, "roe": None, "div_yield": 0.0}


def score_dividend_stock(fund, trend):
    score = 0.0
    pbr = fund.get("pbr")
    per = fund.get("per")
    roe = fund.get("roe")
    div_y = fund.get("div_yield") or 0.0

    # 1. PBR margin of safety (max 20)
    if pbr is not None and pbr > 0:
        score += max(0.0, min(20.0, (2.0 - pbr) * 12.0))
    # 2. PER earnings yield (max 15)
    if per is not None and per > 0:
        ey = 100.0 / per
        score += max(0.0, min(15.0, ey * 1.5))
    # 3. Dividend yield (max 40)
    score += max(0.0, min(40.0, div_y * 6.5))
    # 4. ROE profitability (max 25)
    if roe is not None and roe > 0:
        score += max(0.0, min(25.0, roe * 1.25))
    # 5. Preferred share bonus (+5)
    if fund["ticker"].endswith(("5.KS", "7.KS", "9.KS")):
        score += 5.0

    return round(score, 1)


def step3_core_and_dividend_universe(hist_map):
    print("[3/5] 코어/관찰 8종목 & 배당성장주 Top 80 전 종목 평가 중...")
    cfg = load_json_if_exists("portfolio_config.json", {})
    core_list = cfg.get("core_watch", DEFAULT_CORE_WATCH)
    div_list = load_json_if_exists("dividend_growth_watchlist.json", DEFAULT_DIVIDEND_WATCHLIST)
    if isinstance(div_list, dict):
        div_list = div_list.get("tickers", DEFAULT_DIVIDEND_WATCHLIST)

    needed = [x["ticker"] for x in core_list] + list(div_list)
    missing = [t for t in needed if t not in hist_map]
    if missing:
        hist_map.update(download_batch_history(missing, period="1y"))

    unique_targets = sorted(list(set(needed)))
    fund_map = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_stock_fundamentals, t): t for t in unique_targets}
        for fut in as_completed(futs):
            res = fut.result()
            fund_map[res["ticker"]] = res

    core_results = []
    for item in core_list:
        t = item["ticker"]
        tr = compute_trend_metrics(hist_map.get(t)) or {}
        fn = fund_map.get(t, {})
        core_results.append({
            "ticker": t,
            "name": item.get("name") or fn.get("name", t),
            "role": item.get("role", "CORE"),
            "target_weight": item.get("target_weight", 0),
            **tr,
            "pbr": fn.get("pbr"),
            "per": fn.get("per"),
            "roe": fn.get("roe"),
            "div_yield": fn.get("div_yield"),
        })

    div_scored = []
    for t in div_list:
        fn = fund_map.get(t, {"ticker": t, "name": t, "div_yield": 0.0})
        tr = compute_trend_metrics(hist_map.get(t)) or {}
        total_score = score_dividend_stock(fn, tr)
        div_scored.append({
            **fn,
            "price": tr.get("price"),
            "r1m": tr.get("r1m"),
            "r6m": tr.get("r6m"),
            "decision": tr.get("decision", "N/A"),
            "score": total_score,
        })

    div_scored.sort(key=lambda x: x["score"], reverse=True)
    return core_results, div_scored[:30], len(div_scored)


# ==============================================================================
# 6. STEP [4/5]: KR (DART) & US (SEC EDGAR) SPECIAL SITUATION RADAR
# ==============================================================================
KR_PRIORITY_KEYWORDS = [
    ("공개매수", 100),
    ("주식소각", 95),
    ("자기주식취득", 90),
    ("기업가치제고", 88),
    ("주식등의대량보유", 82),
    ("임원ㆍ주요주주", 75),
    ("현금ㆍ현물배당", 72),
    ("단일판매ㆍ공급계약", 68),
    ("유상증자", 60),
    ("전환사채", 55),
]


def fetch_dart_disclosures(days_back):
    if not DART_API_KEY:
        return []
    bgn_de = (NOW_KST - datetime.timedelta(days=days_back)).strftime("%Y%m%d")
    end_de = TODAY_COMPACT
    url = (
        "https://"
        + f"opendart.fss.or.kr/api/list.json?crtfc_key={DART_API_KEY}"
        + f"&bgn_de={bgn_de}&end_de={end_de}&page_count=100"
    )
    try:
        r = requests.get(url, timeout=20)
        data = r.json()
        items = data.get("list") or []
        scored = []
        seen_corps = set()
        for it in items:
            corp_cls = it.get("corp_cls", "")
            if corp_cls not in ("Y", "K"):  # KOSPI & KOSDAQ only
                continue
            report_nm = it.get("report_nm", "")
            corp_name = it.get("corp_name", "")
            stock_code = it.get("stock_code", "")
            if not stock_code or stock_code in seen_corps:
                continue

            base_score = 30
            matched_tag = "일반주요공시"
            for kw, pts in KR_PRIORITY_KEYWORDS:
                if kw in report_nm.replace(" ", ""):
                    base_score = pts
                    matched_tag = kw
                    break

            seen_corps.add(stock_code)
            scored.append({
                "corp_name": corp_name,
                "stock_code": stock_code,
                "report_nm": report_nm,
                "rcept_dt": it.get("rcept_dt", ""),
                "tag": matched_tag,
                "score": base_score,
                "url": "https://" + f"dart.fss.or.kr/dsaf001/main.do?rcpNo={it.get('rcept_no', '')}",
            })
        scored.sort(key=lambda x: (x["score"], x["rcept_dt"]), reverse=True)
        return scored[:5]
    except Exception as e:
        print(f"[경고] DART {days_back}일 공시 스캔 실패: {e}")
        return []


def fetch_sec_atom_filings(form_type, count=20):
    url = (
        "https://"
        + f"www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type={form_type}"
        + f"&company=&dateb=&owner=include&start=0&count={count}&output=atom"
    )
    try:
        r = requests.get(url, headers=SEC_HEADERS, timeout=20)
        r.raise_for_status()
        root = ET.fromstring(r.text)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        entries = []
        for entry in root.findall("atom:entry", ns):
            title = entry.findtext("atom:title", default="", namespaces=ns).strip()
            updated = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
            link_el = entry.find("atom:link", ns)
            href = link_el.attrib.get("href", "") if link_el is not None else ""
            entries.append({
                "form": form_type,
                "title": title,
                "updated": updated,
                "url": href,
            })
        return entries
    except Exception:
        return []


def step4_special_situation_radar():
    print("[4/5] 한·미 신규 공시·특수상황 레이더 (일간 · 주간 · 월간 각 Top 5) 스캔 중...")
    with ThreadPoolExecutor(max_workers=6) as ex:
        f_kr_d = ex.submit(fetch_dart_disclosures, 1)
        f_kr_w = ex.submit(fetch_dart_disclosures, 7)
        f_kr_m = ex.submit(fetch_dart_disclosures, 30)
        f_us_13d = ex.submit(fetch_sec_atom_filings, "SC+13D", 25)
        f_us_tot = ex.submit(fetch_sec_atom_filings, "SC+TO-T", 15)
        f_us_8k = ex.submit(fetch_sec_atom_filings, "8-K", 30)

        kr_radar = {
            "daily": f_kr_d.result(),
            "weekly": f_kr_w.result(),
            "monthly": f_kr_m.result(),
        }
        us_raw = f_us_tot.result() + f_us_13d.result() + f_us_8k.result()

    # Deduplicate and partition US filings into Daily / Weekly / Monthly Top 5
    seen_titles = set()
    us_unique = []
    for item in us_raw:
        key = item["title"][:45]
        if key not in seen_titles:
            seen_titles.add(key)
            us_unique.append(item)

    d1_cut = (NOW_KST - datetime.timedelta(days=2)).strftime("%Y-%m-%d")
    w1_cut = (NOW_KST - datetime.timedelta(days=7)).strftime("%Y-%m-%d")

    us_daily = [x for x in us_unique if x["updated"] >= d1_cut][:5] or us_unique[:5]
    us_weekly = [x for x in us_unique if x["updated"] >= w1_cut][:5] or us_unique[:5]
    us_monthly = us_unique[:5]

    return kr_radar, {"daily": us_daily, "weekly": us_weekly, "monthly": us_monthly}


# ==============================================================================
# 7. STEP [5/5]: GEMINI REPORT GENERATION (ACTIVE 3.5 / 3.8 MODELS) + EMAIL
# ==============================================================================
def build_quantitative_fallback_markdown(payload):
    lines = [
        f"# [AI 버크셔 투자위원회 v7.2] 글로벌 정량 감사 리포트 ({TODAY_STR})",
        "",
        "## 1. 7대 거시경제 · 신용 스프레드 대시보드",
        "| 지표명 | 기준일 | 최신값 | 1D | 1W | 1M | 6M |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for m in payload["macros"]:
        lines.append(
            f"| {m['label']} | {m.get('date','-')} | {m.get('latest','-')} | "
            f"{m.get('d1','-')} | {m.get('w1','-')} | {m.get('m1','-')} | {m.get('m6','-')} |"
        )

    lines.extend([
        "",
        "## 2. 글로벌 10개 권역 ETF 자금 흐름",
        "| 티커 | 권역 | 현재가 | 1D(%) | 1W(%) | 1M(%) | 6M(%) | 추세 판정 |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for e in payload["etfs"]:
        lines.append(
            f"| **{e['ticker']}** | {e['region']} | {e.get('price','-')} | "
            f"{e.get('r1d','-')}% | {e.get('r1w','-')}% | {e.get('r1m','-')}% | {e.get('r6m','-')}% | **{e.get('decision','-')}** |"
        )

    lines.extend([
        "",
        "## 3. 코어 · 관찰 8종목 포트폴리오 점검",
        "| 종목명 (티커) | 구분 | 목표비중 | 현재가 | 1M(%) | 6M(%) | PBR | PER | 배당률 | 판정 |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for c in payload["core"]:
        lines.append(
            f"| **{c['name']}** ({c['ticker']}) | {c['role']} | {c['target_weight']}% | "
            f"{c.get('price','-')} | {c.get('r1m','-')}% | {c.get('r6m','-')}% | "
            f"{c.get('pbr','-')} | {c.get('per','-')} | {c.get('div_yield','-')}% | **{c.get('decision','-')}** |"
        )

    lines.extend([
        "",
        f"## 4. 배당성장주 유니버스 상위 15선 (총 {payload['div_total_count']}종목 평가)",
        "| 순위 | 종목명 (티커) | 종합점수 | 현재가 | PBR | PER | ROE(%) | 배당률(%) | 추세 |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for idx, d in enumerate(payload["div_top30"][:15], 1):
        lines.append(
            f"| {idx} | **{d['name']}** ({d['ticker']}) | **{d['score']}** | {d.get('price','-')} | "
            f"{d.get('pbr','-')} | {d.get('per','-')} | {d.get('roe','-')} | {d.get('div_yield','-')}% | {d.get('decision','-')} |"
        )

    lines.extend([
        "",
        "## 5. 한·미 공시 · 특수상황 레이더 (일간 · 주간 Top 5)",
        "### 한국 DART 주요 공시 (일간)",
    ])
    for k in payload["kr_radar"]["daily"]:
        lines.append(f"- **[{k['tag']}] {k['corp_name']} ({k['stock_code']})**: {k['report_nm']} ({k['rcept_dt']})")

    lines.extend(["", "### 미국 SEC EDGAR 주요 공시 (일간)"])
    for u in payload["us_radar"]["daily"]:
        lines.append(f"- **[{u['form']}]** {u['title']} ({u['updated']})")

    return "\n".join(lines)


def generate_ai_committee_report(payload):
    fallback_md = build_quantitative_fallback_markdown(payload)
    if not GEMINI_API_KEY or genai is None:
        print("[안내] GEMINI_API_KEY 미설정으로 정량 감사 리포트만 생성합니다.")
        return fallback_md, "QUANT_FALLBACK"

    client = genai.Client(api_key=GEMINI_API_KEY)

    # Updated to active Gemini 3.5 / 3.8 models (no retired gemini-2.5-flash calls)
    candidate_models = [
        "gemini-3.5-flash-lite",
        "gemini-3.8-flash",
        "gemini-3.8-pro",
    ]
    try:
        available = [
            m.name.replace("models/", "")
            for m in client.models.list()
            if "gemini" in m.name and "embedding" not in m.name
        ]
        for m in available:
            if m not in candidate_models and ("flash" in m or "pro" in m):
                candidate_models.append(m)
    except Exception:
        pass

    compact_context = {
        "date": TODAY_STR,
        "macros": payload["macros"],
        "etfs": payload["etfs"],
        "core": payload["core"],
        "div_top15": payload["div_top30"][:15],
        "country_summary": {
            k: {"counts": v["counts"], "top3": v["top3"]}
            for k, v in payload["country_summary"].items()
        },
        "kr_radar": payload["kr_radar"],
        "us_radar": payload["us_radar"],
    }

    prompt = f"""
당신은 'AI 버크셔 투자위원회(워렌 버핏, 찰리 멍거, 단융핑, 리루 + 증거기반 감사관)'입니다.
아래 수집된 실시간 정량 데이터를 바탕으로 한국어 투자위원회 감사 브리핑(Markdown)을 작성하십시오.

[작성 규칙]
1. 반드시 제공된 수치만 인용하고, 없는 수치를 지어내지 마십시오.
2. 구조:
   - ## 1. 거시경제 · 신용 스프레드 및 글로벌 10대 권역 자금 흐름 요약 (핵심 표 포함)
   - ## 2. 코어 · 관찰 8종목 포트폴리오 정밀 진단 (목표비중, 밸류에이션, 추세 판정)
   - ## 3. 배당성장주 Top 15 & 8개국 30업종 대표주(240종목) 국면 판정
   - ## 4. 한·미 특수상황 레이더 (일간 · 주간 · 월간 핵심 촉매)
   - ## 5. AI 버크셔 4인 거장(버핏·멍거·단융핑·리루) 종합 의견 및 최종 실행 액션 플랜
3. 핵심 판정어(STRONG_HOLD, HOLD, TRIM_OR_WATCH, AVOID)는 굵게(**...**) 표시하십시오.

[수집 데이터 JSON]
{json.dumps(compact_context, ensure_ascii=False)}
"""

    for model_name in candidate_models[:5]:
        try:
            resp = client.models.generate_content(
                model=model_name,
                contents=prompt,
                config=types.GenerateContentConfig(temperature=0.3),
            )
            if resp and resp.text and len(resp.text.strip()) > 300:
                print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                return resp.text.strip(), model_name
        except Exception as e:
            print(f"[경고] {model_name} 호출 실패, 다음 모델로 전환: {e}")

    print("[경고] 모든 Gemini 모델 호출 실패 -> 정량 폴백 리포트 사용")
    return fallback_md, "QUANT_FALLBACK"


def apply_four_color_highlights(html_text):
    """Apply 4-color semantic styling (Blue, Green, Red, Purple) for Naver Mail."""
    rules = [
        (r"\b(STRONG_HOLD|적극보유)\b", r'<span style="color:#15803d;font-weight:700;">\1</span>'),
        (r"\b(HOLD|보유유지)\b", r'<span style="color:#1d4ed8;font-weight:700;">\1</span>'),
        (r"\b(AVOID|매도|위험회피)\b", r'<span style="color:#dc2626;font-weight:700;">\1</span>'),
        (r"\b(TRIM_OR_WATCH|비중축소|관망|공개매수|주식소각|기업가치제고|SC 13D)\b", r'<span style="color:#7e22ce;font-weight:700;">\1</span>'),
    ]
    for pat, repl in rules:
        html_text = re.sub(pat, repl, html_text)
    return html_text


def markdown_to_naver_html(md_text):
    """Convert Markdown to clean inline-CSS HTML optimized for Naver Mail."""
    lines = md_text.splitlines()
    html_parts = [
        '<div style="font-family:-apple-system,BlinkMacSystemFont,\'Malgun Gothic\',sans-serif;'
        'max-width:920px;margin:0 auto;padding:24px;color:#111827;line-height:1.65;font-size:14px;">'
    ]
    in_table = False
    in_list = False

    for line in lines:
        s = line.strip()
        if not s:
            if in_table:
                html_parts.append("</tbody></table>")
                in_table = False
            if in_list:
                html_parts.append("</ul>")
                in_list = False
            continue

        # Tables
        if s.startswith("|") and s.endswith("|"):
            cells = [c.strip() for c in s.strip("|").split("|")]
            if all(set(c) <= set("-: ") for c in cells):
                continue
            if not in_table:
                html_parts.append(
                    '<table style="width:100%;border-collapse:collapse;margin:14px 0;font-size:13px;">'
                    '<thead><tr style="background:#f3f4f6;border-bottom:2px solid #d1d5db;">'
                )
                for c in cells:
                    c_fmt = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", c)
                    html_parts.append(f'<th style="padding:8px 10px;text-align:left;border:1px solid #e5e7eb;">{c_fmt}</th>')
                html_parts.append("</tr></thead><tbody>")
                in_table = True
            else:
                html_parts.append('<tr style="border-bottom:1px solid #e5e7eb;">')
                for c in cells:
                    c_fmt = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", c)
                    html_parts.append(f'<td style="padding:7px 10px;border:1px solid #e5e7eb;">{c_fmt}</td>')
                html_parts.append("</tr>")
            continue

        if in_table:
            html_parts.append("</tbody></table>")
            in_table = False

        # Headings
        if s.startswith("# "):
            html_parts.append(f'<h1 style="font-size:20px;color:#1e3a8a;border-bottom:2px solid #1e3a8a;padding-bottom:8px;">{s[2:]}</h1>')
        elif s.startswith("## "):
            html_parts.append(f'<h2 style="font-size:16px;color:#1f2937;margin-top:24px;border-left:4px solid #1d4ed8;padding-left:10px;">{s[3:]}</h2>')
        elif s.startswith("### "):
            html_parts.append(f'<h3 style="font-size:14px;color:#374151;margin-top:16px;">{s[4:]}</h3>')
        elif s.startswith(("- ", "* ")):
            if not in_list:
                html_parts.append('<ul style="margin:8px 0;padding-left:20px;">')
                in_list = True
            item_fmt = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s[2:])
            html_parts.append(f'<li style="margin-bottom:4px;">{item_fmt}</li>')
        else:
            if in_list:
                html_parts.append("</ul>")
                in_list = False
            p_fmt = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
            html_parts.append(f'<p style="margin:8px 0;">{p_fmt}</p>')

    if in_table:
        html_parts.append("</tbody></table>")
    if in_list:
        html_parts.append("</ul>")
    html_parts.append("</div>")

    raw_html = "\n".join(html_parts)
    return apply_four_color_highlights(raw_html)


def send_naver_email(subject, md_text, html_text, attachments=None):
    if not NAVER_USER or not NAVER_APP_PW:
        print("[안내] NAVER_EMAIL(NAVER_USER) 또는 NAVER_APP_PASS(NAVER_APP_PW) 미설정으로 이메일 발송 생략")
        return False

    msg = MIMEMultipart("mixed")
    msg["Subject"] = subject
    msg["From"] = NAVER_USER
    msg["To"] = RECEIVER_EMAIL

    alt_part = MIMEMultipart("alternative")
    alt_part.attach(MIMEText(md_text, "plain", "utf-8"))
    alt_part.attach(MIMEText(html_text, "html", "utf-8"))
    msg.attach(alt_part)

    for filepath in attachments or []:
        if os.path.exists(filepath):
            with open(filepath, "rb") as f:
                part = MIMEApplication(f.read(), Name=os.path.basename(filepath))
            part["Content-Disposition"] = f'attachment; filename="{os.path.basename(filepath)}"'
            msg.attach(part)

    try:
        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=25) as server:
            server.login(NAVER_USER, NAVER_APP_PW)
            server.sendmail(NAVER_USER, [RECEIVER_EMAIL], msg.as_string())
        print(f"✅ [네이버 메일 발송 완료] {NAVER_USER} -> {RECEIVER_EMAIL}")
        return True
    except Exception as e:
        print(f"❌ [네이버 메일 발송 실패] {type(e).__name__}: {e}")
        return False


def sync_google_doc_if_configured(md_text):
    if not GOOGLE_DOC_ID or not GCP_SA_JSON:
        return
    try:
        from google.oauth2 import service_account
        from googleapiclient.discovery import build

        sa_info = json.loads(GCP_SA_JSON)
        creds = service_account.Credentials.from_service_account_info(
            sa_info, scopes=["https://www.googleapis.com/auth/documents"]
        )
        service = build("docs", "v1", credentials=creds)
        doc = service.documents().get(documentId=GOOGLE_DOC_ID).execute()
        content = doc.get("body", {}).get("content", [])
        end_idx = content[-1].get("endIndex", 1) if content else 1

        requests_body = []
        if end_idx > 2:
            requests_body.append({
                "deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}
            })
        requests_body.append({"insertText": {"location": {"index": 1}, "text": md_text}})

        service.documents().batchUpdate(
            documentId=GOOGLE_DOC_ID, body={"requests": requests_body}
        ).execute()
        print("✅ [Google Docs 동기화 완료]")
    except Exception as e:
        print(f"[경고] Google Docs 동기화 생략/오류: {e}")


# ==============================================================================
# 8. MAIN PIPELINE ENTRYPOINT
# ==============================================================================
def main():
    t0 = time.time()
    print(f"=== [AI 버크셔 투자위원회 v7.2] 글로벌 데이터 수집 시작 ({TODAY_STR}) ===")

    macros, dart_map, sec_map = step1_macro_and_mappings()
    etfs, country_summary, hist_map = step2_etfs_and_sector_leaders()
    core_results, div_top30, div_total_count = step3_core_and_dividend_universe(hist_map)
    kr_radar, us_radar = step4_special_situation_radar()

    print("[5/5] AI 버크셔 투자위원회 리포트 생성 · 문서 동기화 · 이메일 발송 중...")
    payload = {
        "generated_at_kst": NOW_KST.strftime("%Y-%m-%d %H:%M:%S KST"),
        "macros": macros,
        "etfs": etfs,
        "country_summary": country_summary,
        "core": core_results,
        "div_top30": div_top30,
        "div_total_count": div_total_count,
        "kr_radar": kr_radar,
        "us_radar": us_radar,
        "mapping_stats": {"dart_corps": len(dart_map), "sec_ciks": len(sec_map)},
    }

    report_md, used_model = generate_ai_committee_report(payload)
    report_html = markdown_to_naver_html(report_md)

    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{TODAY_COMPACT}.json")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{TODAY_COMPACT}.md")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{TODAY_COMPACT}.html")

    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(report_html)

    print(f"-> 산출물 저장 완료: {json_path}, {md_path}, {html_path}")

    sync_google_doc_if_configured(report_md)

    email_subject = f"[AI 버크셔 투자위원회] 글로벌 감사 및 공시 브리핑 ({TODAY_STR} | {used_model})"
    send_naver_email(email_subject, report_md, report_html, attachments=[html_path])

    print(f"=== [완료] 전체 파이프라인 정상 종료 ({round(time.time() - t0, 1)}초) ===")


if __name__ == "__main__":
    main()
