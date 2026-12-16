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

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/9.2 (pakjuny@naver.com)"}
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
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
    "gemini-2.5-flash",
    "gemini-2.5-flash-lite",
]

# ==============================================================================
# 2. 마스터 유니버스 정의 (코어·관찰 8종목 + 글로벌 10개 권역 ETF)
# ==============================================================================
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
    clean = str(ticker).strip()
    if clean.isdigit() and len(clean) == 6:
        return f"[{label}](https://finance.naver.com/item/main.naver?code={clean})"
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
# 4. 실시간 시세 & OpenDART 재무제표 정밀 감사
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
# 5. 코어/관찰 + 10개 권역 대표 ETF + 배당성장 Top 10 + 한·미 신규 레이더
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

        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "per": rt["per"] or yf_m["per"],
            "pbr": rt["pbr"] or yf_m["pbr"],
            "roe_pct": fin["roe_pct"] if fin["roe_pct"] is not None else yf_m["roe_pct"],
            "opm_pct": fin["opm_pct"],
            "debt_ratio_pct": fin["debt_ratio_pct"],
            "audit_basis": fin["audit_basis"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "has_red_flag": len(red_flags) > 0,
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
        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "ret_1y_pct": m["ret_1y_pct"],
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
        }
    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))

def build_dividend_top10(watchlist, code_to_corp):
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
            "exchange": it.get("exchange", ""),
            "sector": it.get("sector", ""),
            "eval_profile": it.get("eval_profile", "") if not is_pref else "KR_OPERATING",
            "layer": it.get("layer", "L3"),
            "is_held": bool(it.get("is_held", False)),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "flags": []
        })

        if it.get("layer") == "L2+L3":
            grp["layer"] = "L2+L3"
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
                    "chg_1d_pct": prt.get("chg_pct") if prt.get("chg_pct") is not None else pyf.get("chg_1d_pct"),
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
        else:
            grp["common_metrics"] = global_cache.get(tkr, {})

    scored = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr, per, dy, roe = cm.get("pbr"), cm.get("per"), cm.get("div_yield_pct"), cm.get("roe_pct")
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
            g["flags"].append("코어·관찰보유(L2+L3)")
        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")

        g["base_score"] = base_score
        g["pref_bonus"] = pref_bonus
        g["final_score"] = round(base_score + pref_bonus, 1)
        g["flags"] = list(dict.fromkeys(g["flags"]))
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    return scored[:10], len(watchlist), len(grouped)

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
    top_candidates = sorted(hits, key=lambda x: (x["score"], x["weekly_cnt"]), reverse=True)[:5]
    for it in top_candidates:
        sc = it["ticker"]
        it["metrics"] = fetch_kr_realtime(sc)
        it["fin_audit"] = fetch_dart_financial_audit(code_to_corp.get(sc, ""))
        it["events"].sort(key=lambda e: e["date"], reverse=True)
        it["events"] = it["events"][:3]
        top_ev = it["events"][0] if it["events"] else None
        it["disclosure_link"] = f"[{top_ev['title'][:22]}]({top_ev['url']})" if top_ev else "N/A"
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
            us_hits[tkr] = {
                "ticker": tkr,
                "name": str(names[0]).split("(")[0].strip(),
                "form": src.get("form", ""),
                "filed_at": src.get("file_date", ""),
                "doc_id": adsh,
                "url": f"https://www.sec.gov/edgar/searchedgar/companysearch?q={tkr}",
                "metrics": {
                    "price": yf_m["price"],
                    "per": yf_m["per"],
                    "pbr": yf_m["pbr"],
                    "roe_pct": yf_m["roe_pct"],
                    "div_yield_pct": yf_m["div_yield_pct"],
                }
            }
    except Exception:
        pass
    return list(us_hits.values())

# ==============================================================================
# 6. 4대 구루 의사결정 코멘트 (다중 모델 폴백) & 정량 리포트 빌더
# ==============================================================================
def generate_guru_commentary(payload):
    fallback = {
        "core_comments": {},
        "kr_radar_comments": {},
        "us_radar_comments": {},
        "horizon_summary": {
            "1M": "공시 트리거 임박·배당기준일 전후 수급 모멘텀 집중 및 단기 과열 경계",
            "1Q": "정기주총·분기 실적 발표에 따른 주주환원(소각·배당) 실행력 확인 구간",
            "6M": "글로벌 10개 권역 금리·환율 스프레드 및 자사주 소각 정책 반영 리레이팅",
            "1Y": "저PBR·고ROE 복리 누적 및 지배구조 정상화에 따른 내재가치 수렴 완성"
        },
        "chief_auditor_note": "실측 DART 재무·공시 원장 기준으로 저PBR·무차입 고배당 핵심주 비중을 유지하고 Red Flag 발생 여부를 상시 통제합니다."
    }
    if not GEMINI_API_KEY:
        return fallback

    compact_payload = {
        "core_watch": [
            {
                "ticker": c["ticker"], "name": c["name"], "group": c["group"],
                "price": c["price"], "per": c["per"], "pbr": c["pbr"],
                "roe": c["roe_pct"], "opm": c["opm_pct"], "debt": c["debt_ratio_pct"],
                "dy": c["div_yield_pct"], "latest_disc": (c["latest_disclosure"] or {}).get("title")
            }
            for c in payload["core_and_watch_8"]
        ],
        "kr_radar": [
            {
                "ticker": k["ticker"], "name": k["name"], "metrics": k["metrics"],
                "fin": k["fin_audit"], "events": [e["title"] for e in k["events"]]
            }
            for k in payload["new_radar"]["kr"]
        ],
        "us_radar": payload["new_radar"]["us"],
        "region_etfs": payload["region_etfs_10"],
    }

    prompt = f"""
너는 가치투자 4대 구루(워렌 버핏, 찰리 멍거, 단융핑, 리루) 위원회이자 증거기반 감사관이다.
제공된 실시간 정량 원장(JSON)만 근거로 아래 JSON 스키마에 맞춰 한국어 분석 코멘트를 생성하라. (금액·주수 표기 금지, 원장 외 수치 추정 금지)

[실시간 원장]:
{json.dumps(compact_payload, ensure_ascii=False)}

출력 JSON 스키마 (반드시 유효한 JSON만 출력):
{{
  "core_comments": {{
    "016590": "버핏·멍거·단융핑·리루 관점을 통합한 1~2문장 핵심 의사결정 근거",
    "111710": "...",
    "028100": "...",
    "007700": "...",
    "078000": "...",
    "036560": "...",
    "015360": "...",
    "036530": "..."
  }},
  "kr_radar_comments": {{
    "티커6자리": "공시 트리거 및 재무 건전성 기반 4대 구루 매수/관망 판단 1~2문장"
  }},
  "us_radar_comments": {{
    "미국티커": "SEC 공시 및 밸류에이션 기반 4대 구루 판단 1~2문장"
  }},
  "horizon_summary": {{
    "1M": "1개월 단기 전술 핵심 전략 (1문장)",
    "1Q": "1분기(3개월) 실적·주총 대응 전략 (1문장)",
    "6M": "반기(6개월) 글로벌 ETF·리밸런싱 전략 (1문장)",
    "1Y": "1년 장기 복리·지배구조 수렴 전략 (1문장)"
  }},
  "chief_auditor_note": "깐깐한 김이사 종합 감사 총평 (2~3문장)"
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
                    print(f"✅ [4대 구루 코멘트 생성 완료] 사용 모델: {model_name}", flush=True)
                    return parsed
        except Exception as e:
            print(f"⚠️ 모델 {model_name} 폴백 전환: {e}", flush=True)
            time.sleep(1.5)
    return fallback

def build_reports(payload, guru_data):
    core_watch = payload["core_and_watch_8"]
    region_etfs = payload["region_etfs_10"]
    div_top10 = payload["dividend_top10"]
    kr_radar = payload["new_radar"]["kr"]
    us_radar = payload["new_radar"]["us"]

    core_comments = guru_data.get("core_comments") or {}
    kr_comments = guru_data.get("kr_radar_comments") or {}
    us_comments = guru_data.get("us_radar_comments") or {}
    horizons = guru_data.get("horizon_summary") or {}

    md = [
        "# 📊 [AI 버크셔 v9.2 정밀감사] 코어·관찰 8종목 · 10개 권역 ETF · 배당성장 Top 10 · 공시 레이더",
        f"- **갱신 시각:** {NOW_KST} | **감사 기준:** OpenDART 실측 재무·공시 + 실시간 시세",
        "",
        "## 1. 코어 보유 4종목 & 지정 관찰 4종목 정밀 점검표",
        "| 구분 | 종목명(티커) | 목표 비중 밴드 | 현재가(등락) | PER / PBR | ROE / OPM / 부채비율 | 배당률 | 최신 공시 / Red Flag |",
        "| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |",
    ]

    for c in core_watch:
        stk = make_stock_link(c["name"], c["ticker"])
        p_str = f"{fmt_num(c['price'], '원', 0)} ({fmt_num(c['chg_1d_pct'], '%', 2, signed=True)})"
        val_str = f"{fmt_num(c['per'], 'x')} / {fmt_num(c['pbr'], 'x')}"
        fin_str = f"{fmt_num(c['roe_pct'], '%', 1)} / {fmt_num(c['opm_pct'], '%', 1)} / {fmt_num(c['debt_ratio_pct'], '%', 1)}"
        rf_tag = "🚨 **RedFlag 감지**" if c["has_red_flag"] else "✅ 정상"
        md.append(
            f"| {c['group']} | {stk} (`{c['ticker']}`) | {c['weight_band']} | {p_str} | "
            f"{val_str} | {fin_str} | {fmt_num(c['div_yield_pct'], '%')} | {c['disclosure_link']} ({rf_tag}) |"
        )

    md.append("")
    md.append("### 🧭 코어·관찰 8종목 4대 구루(버핏·멍거·단융핑·리루) 감사 코멘트")
    for c in core_watch:
        bold_name = f"**{c['name']}**"
        comment = core_comments.get(c["ticker"]) or f"{c['track']} 트랙 유효. PBR {fmt_num(c['pbr'], 'x')}, 배당률 {fmt_num(c['div_yield_pct'], '%')} 기준 밴드 내 유지."
        md.append(f"- {make_stock_link(bold_name, c['ticker'])} | 공시근거: {c['disclosure_link']} | **Comment (구루 감사):** {comment}")

    md.extend([
        "",
        "## 2. 글로벌 10개 권역 대표 ETF 매크로 대시보드",
        "| 권역 | ETF (티커) | 현재가($) | 1D | 1W | 1M | 6M | 1Y | PER / 배당률 |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for e in region_etfs:
        etf_link = make_stock_link(e["ticker"], e["ticker"])
        md.append(
            f"| {e['region']} | {etf_link} ({e['name']}) | {fmt_num(e['price'], '', 2)} | "
            f"{fmt_num(e['chg_1d_pct'], '%', 2, signed=True)} | {fmt_num(e['ret_1w_pct'], '%', 2, signed=True)} | "
            f"{fmt_num(e['ret_1m_pct'], '%', 2, signed=True)} | {fmt_num(e['ret_6m_pct'], '%', 2, signed=True)} | "
            f"{fmt_num(e['ret_1y_pct'], '%', 2, signed=True)} | {fmt_num(e['per'], 'x')} / {fmt_num(e['div_yield_pct'], '%')} |"
        )

    md.extend([
        "",
        "## 3. 배당성장주 통합 스코어 Top 10 (보통주·우선주 스프레드 반영)",
        "| 순위 | 시장 | 종목명(티커) | 섹터 | PER / PBR | ROE / 부채비율 | 배당률(우선주 가산) | 최종점수 | 특이 플래그 |",
        "| :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :--- |",
    ])
    for idx, g in enumerate(div_top10, 1):
        cm = g["common_metrics"]
        stk = make_stock_link(g["parent_name"], g["parent_ticker"])
        pref_txt = f" (+{g['pref_bonus']}p)" if g["pref_bonus"] > 0 else ""
        flags_txt = ", ".join(g["flags"]) if g["flags"] else "-"
        md.append(
            f"| {idx} | {g['market']} | {stk} (`{g['parent_ticker']}`) | {g['sector']} | "
            f"{fmt_num(cm.get('per'), 'x')} / {fmt_num(cm.get('pbr'), 'x')} | "
            f"{fmt_num(cm.get('roe_pct'), '%', 1)} / {fmt_num(cm.get('debt_ratio_pct'), '%', 1)} | "
            f"{fmt_num(cm.get('div_yield_pct'), '%')}{pref_txt} | **{g['final_score']}점** | {flags_txt} |"
        )

    md.extend([
        "",
        "## 4. 미편입 신규 특이공시 레이더 (기존 유니버스 중복 차단)",
        "### 🇰🇷 한국 OpenDART 최근 7일 주주가치 트리거 Top 5",
    ])
    if kr_radar:
        md.extend([
            "| 종목명(티커) | 현재가(등락) | PER / PBR | ROE / 부채비율 | 배당률 | 최신 트리거 공시 |",
            "| :--- | :---: | :---: | :---: | :---: | :--- |",
        ])
        for k in kr_radar:
            m = k["metrics"]
            fa = k["fin_audit"]
            stk = make_stock_link(k["name"], k["ticker"])
            md.append(
                f"| {stk} (`{k['ticker']}`) | {fmt_num(m.get('price'), '원', 0)} ({fmt_num(m.get('chg_pct'), '%', 2, signed=True)}) | "
                f"{fmt_num(m.get('per'), 'x')} / {fmt_num(m.get('pbr'), 'x')} | "
                f"{fmt_num(fa.get('roe_pct'), '%', 1)} / {fmt_num(fa.get('debt_ratio_pct'), '%', 1)} | "
                f"{fmt_num(m.get('div_yield'), '%')} | {k['disclosure_link']} |"
            )
        md.append("")
        for k in kr_radar:
            bold_name = f"**{k['name']}**"
            k_comm = kr_comments.get(k["ticker"]) or "주주가치 제고 공시 포착. PBR 및 부채비율 안전마진 확인 후 분할 접근 검토."
            md.append(f"- {make_stock_link(bold_name, k['ticker'])} | 공시원문: {k['disclosure_link']} | **Comment (4대 구루 의사결정 근거):** {k_comm}")
    else:
        md.append("- 최근 7일 내 기존 유니버스 외 신규 주주가치 트리거 포착 종목이 없습니다.")

    if us_radar:
        md.extend([
            "",
            "### 🇺🇸 미국 SEC EDGAR 최근 7일 행동주의·공개매수 레이더",
            "| 티커 | 기업명 | 공시 양식 (일자) | 현재가($) | PER / PBR | ROE / 배당률 |",
            "| :--- | :--- | :---: | :---: | :---: | :---: |",
        ])
        for u in us_radar:
            um = u["metrics"]
            stk = make_stock_link(u["ticker"], u["ticker"])
            md.append(
                f"| {stk} | {u['name']} | {u['form']} ({u['filed_at']}) | {fmt_num(um.get('price'), '', 2)} | "
                f"{fmt_num(um.get('per'), 'x')} / {fmt_num(um.get('pbr'), 'x')} | "
                f"{fmt_num(um.get('roe_pct'), '%', 1)} / {fmt_num(um.get('div_yield_pct'), '%')} |"
            )
        md.append("")
        for u in us_radar:
            bold_tkr = f"**{u['ticker']}**"
            u_comm = us_comments.get(u["ticker"]) or f"SEC {u['form']} 공시 포착. 밸류에이션 멀티플 및 현금흐름 검증 후 편입 여부 판단."
            md.append(f"- {make_stock_link(bold_tkr, u['ticker'])} ({u['name']}) | **Comment (4대 구루 의사결정 근거):** {u_comm}")

    md.extend([
        "",
        "## 5. 시계열 통합 대응 전략표 (1개월 · 1분기 · 반기 · 1년)",
        "| 투자 시계 | 핵심 전술 및 리밸런싱 실행 기준 |",
        "| :---: | :--- |",
        f"| **1개월 (1M)** | {horizons.get('1M', '공시 트리거 임박 종목 집중 및 단기 급등 시 밴드 상단 리밸런싱')} |",
        f"| **1분기 (1Q)** | {horizons.get('1Q', '정기주총·분기 실적 발표에 따른 배당·자사주 소각 실행 여부 검증')} |",
        f"| **반기 (6M)** | {horizons.get('6M', '글로벌 10개 권역 ETF 수익률 격차 및 저PBR 핵심주 비중 재조정')} |",
        f"| **1년 (1Y)** | {horizons.get('1Y', '저PBR·고ROE 복리 누적 및 지배구조 개선에 따른 내재가치 수렴 완성')} |",
        "",
        f"> **🔍 깐깐한 김이사 종합 감사 총평:** {guru_data.get('chief_auditor_note', '')}",
    ])

    return "\n".join(md)

# ==============================================================================
# 7. 4색 시맨틱 HTML 렌더러, 상태 원장(latest_state.json), Docs & 메일 발송
# ==============================================================================
def apply_four_color_html(escaped_text):
    s = re.sub(r"\*\*(.+?)\*\*", r'<strong style="color:#1d4ed8;">\1</strong>', escaped_text)
    s = re.sub(
        r"\[([^\]]+)\]\((https?://[^\)]+)\)",
        r'<a href="\2" target="_blank" style="color:#1d4ed8;text-decoration:underline;font-weight:600;">\1</a>',
        s,
    )
    s = re.sub(
        r"`([^`]+)`",
        r'<code style="color:#7e22ce;background:#f3e8ff;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>',
        s,
    )
    s = s.replace("✅ 정상", '<span style="color:#15803d;font-weight:600;">✅ 정상</span>')
    s = s.replace("RedFlag", '<span style="color:#dc2626;font-weight:700;">RedFlag</span>')
    s = re.sub(
        r"([+-]?\d+(?:\.\d+)?(?:점|%))",
        r'<span style="color:#1d4ed8;font-weight:600;">\1</span>',
        s,
    )
    return s

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.6; max-width: 980px; margin: 0 auto; padding: 16px;">'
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
                c_html = apply_four_color_html(html.escape(c))
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 7px 9px; text-align: left;">{c_html}</{tag}>')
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
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #0f172a;padding-bottom:6px;margin-top:18px;">{apply_four_color_html(html.escape(stripped[2:]))}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;margin-bottom:8px;">{apply_four_color_html(html.escape(stripped[3:]))}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h4 style="color:#334155;margin-top:14px;margin-bottom:6px;">{apply_four_color_html(html.escape(stripped[4:]))}</h4>')
        elif stripped.startswith("> "):
            html_parts.append(f'<blockquote style="border-left:4px solid #7e22ce;background:#faf5ff;padding:10px 14px;margin:12px 0;">{apply_four_color_html(html.escape(stripped[2:]))}</blockquote>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<div style="margin:4px 0 4px 12px;">• {apply_four_color_html(html.escape(stripped[2:]))}</div>')
        elif stripped == "":
            html_parts.append('<div style="height:6px;"></div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;">{apply_four_color_html(html.escape(stripped))}</p>')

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
# 8. 메인 실행 파이프라인
# ==============================================================================
def main(dry_run=None):
    global DRY_RUN
    if dry_run is not None:
        DRY_RUN = bool(dry_run)

    t0 = time.time()
    print(f"🚀 [BOOT] AI Berkshire v9.2 파이프라인 시작 (run_id={GITHUB_RUN_ID}, dry_run={DRY_RUN}, time={NOW_KST})", flush=True)
    if not DART_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY를 먼저 등록하세요.")

    print("⏳ [1/4] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중...", flush=True)
    code_to_corp = get_corp_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    watchlist, schema_ver = load_dividend_watchlist()
    print(f"⏳ [2/4] 배당성장주 유니버스 v{schema_ver} ({len(watchlist)}개 티커) 스코어링 중...", flush=True)
    div_top10, total_tickers, total_groups = build_dividend_top10(watchlist, code_to_corp)

    print("⏳ [3/4] 미편입 한·미 신규 특이공시 레이더 스캔 중...", flush=True)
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
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "dividend_universe_meta": {
            "schema_version": schema_ver,
            "total_tickers": total_tickers,
            "total_groups": total_groups,
        },
        "dividend_top10": div_top10,
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    print("🧠 [4/4] 4대 구루 의사결정 분석 및 통합 감사 리포트 생성·발송 중...", flush=True)
    guru_data = generate_guru_commentary(payload)
    final_report = build_reports(payload, guru_data)

    docs_written = update_google_doc(GOOGLE_DOC_ID, final_report)
    email_sent = send_naver_email(
        f"[AI 버크셔 v9.2 정밀감사] {NOW_DT.strftime('%m/%d %H:%M')} 포트폴리오·ETF·공시 브리핑",
        final_report,
    )
    save_local_artifacts(final_report, payload, email_sent=email_sent, docs_written=docs_written)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {time.time() - t0:.1f}초)", flush=True)

if __name__ == "__main__":
    main()
