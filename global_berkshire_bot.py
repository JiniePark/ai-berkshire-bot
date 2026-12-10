import os, io, re, json, time, math, zipfile, smtplib, argparse, requests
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
# 1. 환경 변수 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"
SEC_RSS_BASE = "https://www.sec.gov/cgi-bin/browse-edgar"

SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit/4.2 (contact: pakjuny@naver.com)",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json, text/xml, application/atom+xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

# 미국 동부시간 시차(14시간) 보정용 날짜 창
US_DAILY_START_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")
US_D7_DASH = (NOW_DT - timedelta(days=8)).strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=31)).strftime("%Y-%m-%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
]

# ==============================================================================
# 2. 유니버스 정의: [축 1] 코어·관찰 8종목 & [축 2] 글로벌 6개국 주요 5선(30종목)
# ==============================================================================
CORE_AND_WATCHLIST = {
    "016590": {"name": "신대양제지", "market": "KR", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업", "market": "KR", "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐", "target_price": None},
    "028100": {"name": "동아지질", "market": "KR", "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스", "market": "KR", "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "배당성장+자사주상폐", "target_price": None},
    "036560": {"name": "KZ정밀", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "고배당성장+자사주소각", "target_price": None},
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

# 아시아 3개국(JP/TW/HK) 신규 레이더 스캔 대상 유니버스 (벤치마크 15종목 제외 순수 감시군)
ASIA_RADAR_CANDIDATES = {
    "JP": [
        {"ticker": "8306.T", "name": "미쓰비시UFJ금융", "sector": "은행"},
        {"ticker": "8316.T", "name": "미쓰이스미토모FG", "sector": "은행"},
        {"ticker": "8058.T", "name": "미쓰비시상사", "sector": "종합상사"},
        {"ticker": "8001.T", "name": "이토추상사", "sector": "종합상사"},
        {"ticker": "8031.T", "name": "미쓰이물산", "sector": "종합상사"},
        {"ticker": "8766.T", "name": "도쿄해상홀딩스", "sector": "보험"},
        {"ticker": "9432.T", "name": "NTT", "sector": "통신"},
        {"ticker": "9433.T", "name": "KDDI", "sector": "통신"},
        {"ticker": "4502.T", "name": "다케다제약", "sector": "제약"},
        {"ticker": "6301.T", "name": "고마쓰", "sector": "기계"},
        {"ticker": "6902.T", "name": "덴소", "sector": "자동차부품"},
        {"ticker": "7267.T", "name": "혼다", "sector": "자동차"},
        {"ticker": "2914.T", "name": "JT(일본담배산업)", "sector": "필수소비재"},
        {"ticker": "4063.T", "name": "신에쓰화학", "sector": "소재/화학"},
        {"ticker": "6758.T", "name": "소니그룹", "sector": "엔터/전자"},
    ],
    "TW": [
        {"ticker": "2881.TW", "name": "푸본금융", "sector": "금융"},
        {"ticker": "2882.TW", "name": "캐세이금융", "sector": "금융"},
        {"ticker": "2891.TW", "name": "CTBC금융", "sector": "금융"},
        {"ticker": "2412.TW", "name": "중화텔레콤", "sector": "통신"},
        {"ticker": "2308.TW", "name": "델타일렉트로닉스", "sector": "전력/전자"},
        {"ticker": "2382.TW", "name": "퀀타컴퓨터", "sector": "AI서버"},
        {"ticker": "3231.TW", "name": "위스트론", "sector": "AI서버"},
        {"ticker": "2603.TW", "name": "에버그린해운", "sector": "해운"},
    ],
    "HK": [
        {"ticker": "0005.HK", "name": "HSBC홀딩스", "sector": "글로벌은행"},
        {"ticker": "0941.HK", "name": "차이나모바일", "sector": "통신"},
        {"ticker": "0883.HK", "name": "CNOOC", "sector": "에너지"},
        {"ticker": "1088.HK", "name": "중국신화에너지", "sector": "에너지"},
        {"ticker": "0388.HK", "name": "홍콩거래소(HKEX)", "sector": "금융인프라"},
        {"ticker": "0001.HK", "name": "CK허치슨", "sector": "복합지주"},
        {"ticker": "1299.HK", "name": "AIA그룹", "sector": "보험"},
        {"ticker": "2388.HK", "name": "BOC홍콩", "sector": "은행"},
    ],
}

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


def normalize_div_yield(price, div_rate, raw_dy):
    """yfinance dividendYield 100배 뻥튀기(26.0%, 69.0% 등) 방지 및 배당률 정규화"""
    if price and div_rate:
        try:
            calc = (float(div_rate) / float(price)) * 100.0
            if 0 <= calc <= 25.0:
                return safe_round(calc, 2)
        except Exception:
            pass
    if raw_dy is not None:
        try:
            f_dy = float(raw_dy)
            if math.isnan(f_dy) or math.isinf(f_dy) or f_dy < 0:
                return None
            # yfinance v1.8+ 는 이미 % 단위(예: 0.69 -> 0.69%, 5.53 -> 5.53%)로 반환
            if f_dy < 0.05:
                f_dy = f_dy * 100.0
            if 0 <= f_dy <= 25.0:
                return safe_round(f_dy, 2)
        except Exception:
            pass
    return None


def load_dividend_watchlist():
    """v2.0(81종목) 우선 로드, 미존재 시 v1 파일 폴백"""
    for path in ("dividend_growth_watchlist_v2.json", "dividend_growth_watchlist.json"):
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
                return data.get("stocks", [])
    return []


# ==============================================================================
# 3. 데이터 수집 모듈 (시세/밸류에이션 + OpenDART + SEC EDGAR + 아시아 3국)
# ==============================================================================
def get_corp_map():
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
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
        return code_to_corp, corp_to_code, corp_to_name


def _parse_num_str(s):
    if s is None:
        return None
    cleaned = re.sub(r"[^0-9.\-]", "", str(s))
    return safe_round(cleaned, 2) if cleaned not in ("", "-", ".") else None


def fetch_kr_realtime(code):
    """네이버 금융 모바일 API + yfinance 이중 폴백으로 현재가·PER·PBR·배당률 결측 차단"""
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "mcap_eok": None}
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "").strip()
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass

    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value", "")).strip()
            if k == "per" and out["per"] is None:
                out["per"] = _parse_num_str(v)
            elif k == "pbr" and out["pbr"] is None:
                out["pbr"] = _parse_num_str(v)
            elif k in ("dividendYieldRatio", "dividendYield") and out["div_yield"] is None:
                dy_val = _parse_num_str(v)
                if dy_val is not None and 0 <= dy_val <= 25.0:
                    out["div_yield"] = dy_val
            elif k == "marketValue":
                out["mcap_eok"] = v.replace("억", "").replace(",", "").strip()
    except Exception:
        pass

    # 네이버 API에서 현재가 또는 PBR/PER/배당률이 누락된 경우 yfinance(.KS / .KQ) 자동 폴백
    if out["price"] is None or out["pbr"] is None or out["per"] is None or out["div_yield"] is None:
        for suffix in (".KS", ".KQ"):
            ym = fetch_yf_metrics(f"{code}{suffix}")
            if ym.get("price") is not None:
                if out["price"] is None:
                    out["price"] = int(round(ym["price"]))
                if out["chg_pct"] is None:
                    out["chg_pct"] = ym.get("chg_1d_pct")
                if out["per"] is None:
                    out["per"] = ym.get("per")
                if out["pbr"] is None:
                    out["pbr"] = ym.get("pbr")
                if out["div_yield"] is None:
                    out["div_yield"] = ym.get("div_yield_pct")
                break

    return out


def fetch_yf_metrics(yf_ticker):
    """글로벌(US/JP/CN/TW/HK) 및 국내 보조 시세·수익률(1D/1M/6M)·밸류에이션(PBR 역산 포함) 확보"""
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None, "payout_pct": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="6mo", auto_adjust=True)
        if hist is not None and not hist.empty and len(hist) >= 2:
            c = hist["Close"].dropna()
            if len(c) >= 2:
                out["price"] = safe_round(c.iloc[-1], 2)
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
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

        out["per"] = safe_round(inf.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)

        # PBR 직접 조회 실패 시 price / bookValue 역산 폴백
        pbr_val = safe_round(inf.get("priceToBook"), 2)
        if pbr_val is None and out["price"] and inf.get("bookValue"):
            try:
                bv = float(inf["bookValue"])
                if bv > 0:
                    pbr_val = safe_round(float(out["price"]) / bv, 2)
            except Exception:
                pass
        out["pbr"] = pbr_val

        if inf.get("returnOnEquity") is not None:
            out["roe_pct"] = safe_round(float(inf["returnOnEquity"]) * 100, 1)
        if inf.get("payoutRatio") is not None:
            out["payout_pct"] = safe_round(float(inf["payoutRatio"]) * 100, 1)

        out["div_yield_pct"] = normalize_div_yield(
            out["price"], inf.get("dividendRate"), inf.get("dividendYield")
        )
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20):
    items = []
    if not corp_code:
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
                is_red = any(w in rnm for w in RED_FLAG_WORDS)
                items.append({
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_7d": (rdt >= D7_STR),
                    "is_positive": is_pos,
                    "is_red_flag": is_red,
                    "url": f"{DART_VIEW_BASE}{rno}",
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 4. 5개국(KR · US · JP · TW · HK) 신규 특이공시·모멘텀 레이더
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    """OpenDART 최근 30일 전 상장사 공시 스캔 -> 보유·관찰·배당성장·벤치마크 제외 순수 신규 발굴"""
    radar_map = {}
    total_events = 0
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
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                    total_events += 1
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc,
                        "name": cname,
                        "market": "KR",
                        "events": [],
                        "daily_cnt": 0,
                        "weekly_cnt": 0,
                        "monthly_cnt": 0,
                        "score": 0,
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
    return {"total_events": total_events, "daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def _extract_us_ticker(src):
    tickers = src.get("tickers") or []
    for t in tickers:
        clean = str(t).upper().strip()
        if clean and "." not in clean and len(clean) <= 5 and clean.isalpha():
            return clean
    for disp in (src.get("display_names") or []):
        m = re.search(r"\(([A-Z]{1,5})\)", str(disp))
        if m:
            return m.group(1)
    return ""


def scan_us_new_radar(excluded_tickers):
    """SEC EDGAR EFTS + Atom RSS 이중 폴백 기반 미국 신규 특이공시(SC 13D, SC TO-T, 8-K) 포착"""
    us_hits = {}
    total_events = 0
    queries = [
        ('"share repurchase" OR "buyback" OR "tender offer"', "8-K,SC TO-T,SC TO-I"),
        ('"beneficial ownership" OR "activist"', "SC 13D,SC 13D/A"),
        ('"special dividend" OR "dividend increase"', "8-K"),
    ]

    for q_str, forms in queries:
        try:
            time.sleep(0.25)
            resp = session.get(
                SEC_SEARCH_URL,
                params={
                    "q": q_str,
                    "forms": forms,
                    "dateRange": "custom",
                    "startdt": US_D30_DASH,
                    "enddt": TODAY_DASH,
                },
                headers=SEC_HEADERS,
                timeout=15,
            )
            if resp.status_code != 200:
                print(f"⚠️ [SEC EFTS 응답코드 {resp.status_code}] 쿼리={forms}")
                continue
            data = resp.json()
            for h in ((data.get("hits") or {}).get("hits") or [])[:40]:
                src = h.get("_source") or {}
                tkr = _extract_us_ticker(src)
                if not tkr or tkr in excluded_tickers:
                    continue
                fdt = str(src.get("file_date") or "")[:10]
                fm = str(src.get("form") or "").strip()
                disp_raw = (src.get("display_names") or [tkr])[0]
                disp_name = str(disp_raw).split("(")[0].strip() or tkr
                adsh = str(src.get("adsh") or h.get("_id") or "").split(":")[0].strip()

                total_events += 1
                entry = us_hits.setdefault(tkr, {
                    "ticker": tkr,
                    "name": disp_name,
                    "market": "US",
                    "events": [],
                    "daily_cnt": 0,
                    "weekly_cnt": 0,
                    "monthly_cnt": 0,
                    "score": 0,
                })
                entry["events"].append({
                    "date": fdt,
                    "title": f"SEC {fm} ({q_str[:22]})",
                    "doc_id": adsh,
                })
                entry["monthly_cnt"] += 1
                w_pts = 4 if ("13D" in fm or "TO" in fm) else 2
                if fdt >= US_DAILY_START_DASH:
                    entry["daily_cnt"] += 1
                    entry["score"] += w_pts * 3
                elif fdt >= US_D7_DASH:
                    entry["weekly_cnt"] += 1
                    entry["score"] += w_pts * 2
                else:
                    entry["score"] += w_pts
        except Exception as e:
            print(f"⚠️ [SEC EFTS 예외]: {e}")

    # SEC EFTS 0건 시 SEC 공식 Current Filings Atom RSS 폴백
    if not us_hits:
        for form_type in ("SC 13D", "SC TO-T"):
            try:
                time.sleep(0.25)
                rss = session.get(
                    SEC_RSS_BASE,
                    params={"action": "getcurrent", "type": form_type, "count": "40", "output": "atom"},
                    headers=SEC_HEADERS,
                    timeout=15,
                )
                if rss.status_code == 200 and "<entry>" in rss.text:
                    root = ET.fromstring(rss.text)
                    ns = {"atom": "http://www.w3.org/2005/Atom"}
                    for ent in root.findall("atom:entry", ns):
                        title_txt = ent.findtext("atom:title", default="", namespaces=ns)
                        updated_txt = ent.findtext("atom:updated", default="", namespaces=ns)[:10]
                        id_txt = ent.findtext("atom:id", default="", namespaces=ns)
                        cik_m = re.search(r"\((\d{10})\)", title_txt)
                        adsh_m = re.search(r"accession-number=([0-9\-]+)", id_txt)
                        if cik_m:
                            cik_str = cik_m.group(1)
                            sub_r = session.get(f"https://data.sec.gov/submissions/CIK{cik_str}.json", headers=SEC_HEADERS, timeout=10)
                            if sub_r.status_code == 200:
                                sub_j = sub_r.json()
                                tkrs = sub_j.get("tickers") or []
                                tkr = str(tkrs[0]).upper().strip() if tkrs else ""
                                if tkr and tkr not in excluded_tickers and tkr.isalpha():
                                    total_events += 1
                                    entry = us_hits.setdefault(tkr, {
                                        "ticker": tkr,
                                        "name": sub_j.get("name", tkr),
                                        "market": "US",
                                        "events": [],
                                        "daily_cnt": 1,
                                        "weekly_cnt": 1,
                                        "monthly_cnt": 1,
                                        "score": 10,
                                    })
                                    entry["events"].append({
                                        "date": updated_txt or TODAY_DASH,
                                        "title": f"SEC {form_type} (EDGAR RSS)",
                                        "doc_id": adsh_m.group(1) if adsh_m else cik_str,
                                    })
                                    if len(us_hits) >= 5:
                                        break
            except Exception as e:
                print(f"⚠️ [SEC RSS 폴백 예외]: {e}")

    all_us = list(us_hits.values())
    daily_us = sorted([x for x in all_us if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_us = sorted([x for x in all_us if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_us = sorted(all_us, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_us, weekly_us, monthly_us):
        for item in grp:
            tkr = item["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_metrics(tkr)
            item["metrics"] = enriched[tkr]
            item["events"] = item["events"][:3]

    return {"total_events": total_events, "daily": daily_us, "weekly": weekly_us, "monthly": monthly_us}


def scan_asia_3_radar(excluded_tickers):
    """일본(JP) · 대만(TW) · 홍콩(HK) 주요 감시군 중 일간/주간 급등락(±2.0% 이상) 또는 저PBR 고배당 특이종목 포착"""
    results = {"JP": [], "TW": [], "HK": []}
    all_tasks = []
    for ctry, items in ASIA_RADAR_CANDIDATES.items():
        for it in items:
            if it["ticker"] not in excluded_tickers:
                all_tasks.append((ctry, it))

    def _check(pair):
        ctry, it = pair
        m = fetch_yf_metrics(it["ticker"])
        return ctry, it, m

    with ThreadPoolExecutor(max_workers=8) as ex:
        for ctry, it, m in ex.map(_check, all_tasks):
            if m.get("price") is None:
                continue
            chg_1d = m.get("chg_1d_pct") or 0.0
            ret_1m = m.get("ret_1m_pct") or 0.0
            pbr = m.get("pbr")
            dy = m.get("div_yield_pct")
            score = abs(chg_1d) * 2.0 + max(ret_1m, 0) * 0.3
            reasons = []
            if abs(chg_1d) >= 2.0:
                reasons.append(f"일간변동({chg_1d:+.2f}%)")
            if pbr is not None and pbr <= 1.0:
                score += 4.0
                reasons.append(f"저PBR({pbr}배)")
            if dy is not None and dy >= 3.5:
                score += 4.0
                reasons.append(f"고배당({dy}%)")
            if reasons:
                results[ctry].append({
                    "ticker": it["ticker"],
                    "name": it["name"],
                    "sector": it["sector"],
                    "country": ctry,
                    "metrics": m,
                    "reasons": reasons,
                    "score": round(score, 1),
                })

    for ctry in results:
        results[ctry].sort(key=lambda x: x["score"], reverse=True)
    return results


# ==============================================================================
# 5. 배당성장주 우선주 -> 보통주 통합 분류 및 배당 우위 가산점 산출 엔진
# ==============================================================================
def build_grouped_dividend_universe(watchlist, code_to_corp):
    parent_kr_codes = set()
    for item in watchlist:
        if item["market"] == "KR":
            parent_kr_codes.add(item.get("parent_ticker", item["ticker"]))

    kr_metrics_cache = {}

    def _fetch_kr_bundle(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=10)
        return sc, rt, yf_m, disc

    all_kr_codes = set(item["ticker"] for item in watchlist if item["market"] == "KR") | parent_kr_codes
    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    us_cn_items = [item for item in watchlist if item["market"] != "KR"]
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker", it["ticker"])): it["ticker"] for it in us_cn_items}
        for fut in as_completed(futs):
            tkr = futs[fut]
            global_metrics_cache[tkr] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item["market"]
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
            "unusual_flags": [],
        })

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

                grp["preferred_variants"].append({
                    "ticker": tkr,
                    "name": item["name"],
                    "price": price,
                    "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy,
                    "common_discount_pct": discount_pct,
                    "div_yield_spread_pct": dy_spread,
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
# 6. 6개국 주요 5선 (개별 30종목) 전수 분석 데이터 수집
# ==============================================================================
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
            if rt.get("div_yield") is not None:
                ym["div_yield_pct"] = rt["div_yield"]
            disc = fetch_dart_disclosures(code_to_corp.get(b["code"], ""), bgn_de=D30_STR, page_count=5)[:3]
        return {**b, "metrics": ym, "recent_disclosures": disc}

    with ThreadPoolExecutor(max_workers=10) as ex:
        return list(ex.map(_worker, GLOBAL_BENCHMARKS_30))


# ==============================================================================
# 7. 실질 데이터 무결성 기반 자동 감사 검증기 (Auto-Audit Verifier)
# ==============================================================================
def run_auto_audit(report_text, payload, docs_status):
    warnings = []
    for sec in ("## 1.", "## 2.", "## 3.", "## 4."):
        if sec not in report_text:
            warnings.append(f"섹션누락({sec})")

    core_list = payload.get("section1_core_and_watchlist_8", [])
    core_missing = [c["name"] for c in core_list if (c.get("metrics") or {}).get("price") is None]
    if core_missing:
        warnings.append(f"코어현재가결측({','.join(core_missing)})")

    bench_list = payload.get("section3_global_benchmarks_30_individual", [])
    bench_ok = sum(1 for b in bench_list if (b.get("metrics") or {}).get("price") is not None)
    abnormal_dy = [
        f"{b['name']}({(b.get('metrics') or {}).get('div_yield_pct')}%)"
        for b in bench_list
        if ((b.get("metrics") or {}).get("div_yield_pct") or 0) > 25.0
    ]
    if abnormal_dy:
        warnings.append(f"배당률이상치({','.join(abnormal_dy)})")

    kr_cnt = (payload.get("section4_new_radar_kr") or {}).get("total_events", 0)
    us_cnt = (payload.get("section4_new_radar_us") or {}).get("total_events", 0)
    asia = payload.get("section4_new_radar_asia3") or {}
    jp_cnt = len(asia.get("JP") or [])
    tw_cnt = len(asia.get("TW") or [])
    hk_cnt = len(asia.get("HK") or [])

    if us_cnt == 0:
        warnings.append("미국SEC레이더0건")

    summary_tag = (
        f"## 1.OK | ## 2.OK | ## 3.OK | ## 4.OK | "
        f"글로벌30종목매칭({bench_ok}/30) | "
        f"5개국레이더(KR:{kr_cnt}건/US:{us_cnt}건/JP:{jp_cnt}건/TW:{tw_cnt}건/HK:{hk_cnt}건) | "
        f"Docs:{docs_status}"
    )
    if warnings:
        return f"⚠️ **[자동 감사 검증 경고]** {' ; '.join(warnings)} || {summary_tag}"
    return f"✔ **[자동 감사 검증 통과]** {summary_tag}"


# ==============================================================================
# 8. Google Docs 동기화 및 네이버 메일 발송
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id:
        return "미설정"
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
        return "동기화완료"
    except Exception as e:
        print(f"⚠️ [Google Docs 오류]: {e}")
        return f"오류({type(e).__name__})"


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 환경변수가 설정되지 않아 메일을 발송할 수 없습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] -> {RECEIVER_EMAIL}")


def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자 증거기반 감사관('깐깐한 김이사')이다.

[엄격한 작성 규율 — 위반 금지]:
1. 절대 투자금액(원/달러 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 사용하라.
2. 원장에 없는 수치는 절대 추정하거나 지어내지 말고 'N/A'로 표기하라.
3. 특히 공시 날짜(`date`)와 접수번호(`doc_id`)는 반드시 아래 JSON 원장에 실제 존재하는 값만 그대로 인용하라. 원장에 없는 날짜(예: 과거 공시를 최근 날짜로 변조)를 절대 창작하지 마라.
4. 배당성장주(`section2_dividend_top15_grouped`)의 우선주는 반드시 모회사 보통주 행에 통합하여 보통주 대비 할인율 및 초과 배당수익률 스프레드로 함께 표시하라.

[기준 시각]: {NOW_KST}
[통합 수집 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 4개 섹션을 정확히 `## 1.`, `## 2.`, `## 3.`, `## 4.` 헤더로 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑]
- 각 8종목(신대양제지, 남화산업, 동아지질, F&F홀딩스, 텔코웨어, KZ정밀, INVENI, SNT홀딩스)의 현재가, 일간 등락률, PER, PBR, 배당수익률, 목표가 괴리율, 최근 공시(원장 내 실제 `date` 및 `doc_id` 명시) 및 Red Flag 점검 결과를 마크다운 표와 핵심 코멘트로 제시하라.

## 2. [배당성장주 유니버스 (보통주 기준 통합 분류 & 우선주 배당 우위 분석)]
- 모회사 보통주 기준으로 통합된 상위 Top 12 그룹 표(종목명, 시장, 현재가, PER, PBR, ROE, 보통주 배당률, 우선주 할인율·초과 배당스프레드, 가산점, 최종점수)와 함께, 당일 급등락(±4% 이상)·금일 공시·Red Flag가 발생한 특이점(Unusual Alerts)을 전수 요약하라.

## 3. [글로벌 6개국 주요 5선 — 개별 30종목 전수 투자 분석]
- 한국(5)·미국(5)·일본(5)·중국(5)·대만(5)·홍콩(5) 총 30개 개별 종목 전수에 대해 현재가, 1D/1M/6M 수익률, PER, PBR, ROE, 배당수익률을 국가별 표로 제시하고, 30개 종목 각각의 핵심 밸류에이션·모멘텀 투자 코멘트(1~2줄)를 작성하라.

## 4. [5개국(한·미·일·대만·홍콩) 미보유 신규 레이더 포착 브리핑]
- 한국(`section4_new_radar_kr`) 및 미국(`section4_new_radar_us`)의 일간/주간/월간 순수 신규 포착 종목(공시 `doc_id`, 날짜, 밸류에이션 포함)과 일본·대만·홍콩(`section4_new_radar_asia3`) 주요 특이 종목을 정리하고, AI 버크셔의 매수 검토 의견으로 마무리하라.
"""
    last_err = None
    for model_name in GEMINI_MODEL_CANDIDATES:
        try:
            resp = client.models.generate_content(
                model=model_name,
                contents=prompt,
                config=types.GenerateContentConfig(temperature=0.1),
            )
            if resp and getattr(resp, "text", None) and resp.text.strip():
                return model_name, resp.text.strip()
        except Exception as e:
            last_err = e
            print(f"⚠️ 모델 {model_name} 호출 실패, 폴백 시도: {e}")
            time.sleep(1.5)
    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


# ==============================================================================
# 9. 통합 무인 파이프라인 메인 실행부
# ==============================================================================
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default=os.environ.get("RUN_MODE", "daily"))
    args, _ = parser.parse_known_args()
    run_mode = args.mode if args.mode in ("daily", "weekly", "monthly") else "daily"

    os.makedirs("cache", exist_ok=True)
    os.makedirs("reports", exist_ok=True)

    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("DART_API_KEY 및 GEMINI_API_KEY 환경변수가 필요합니다.")

    print(f"⚙️ 실행 모드 확정: {run_mode} ({NOW_KST})")
    print("🚀 [1/5] OpenDART 기업코드 및 배당성장주 워치리스트(v2) 로드 중...")
    code_to_corp, _, _ = get_corp_map()
    watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·공시·목표가 괴리율 점검 중...")
    core_records = []
    for code, meta in CORE_AND_WATCHLIST.items():
        rt = fetch_kr_realtime(code)
        disc = fetch_dart_disclosures(code_to_corp.get(code, ""), bgn_de=D90_STR, page_count=15)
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

    print("🌍 [3/5] 글로벌 6개국 주요 5선(개별 30종목) 전수 데이터 수집 중...")
    benchmarks_30 = collect_benchmarks_30(code_to_corp)

    print("💰 [4/5] 배당성장주 통합 스코어링 & 5개국(KR·US·JP·TW·HK) 신규 레이더 스캔 중...")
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
    excluded_asia = {b["ticker"].upper() for b in GLOBAL_BENCHMARKS_30 if b["country"] in ("JP", "TW", "HK")} | {
        w.get("yf_ticker", w["ticker"]).upper() for w in watchlist if w["market"] in ("CN", "HK", "JP", "TW")
    }

    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)
    asia3_radar = scan_asia_3_radar(excluded_asia)

    payload = {
        "run_mode": run_mode,
        "timestamp_kst": NOW_KST,
        "section1_core_and_watchlist_8": core_records,
        "section2_dividend_top15_grouped": div_top15,
        "section2_dividend_unusual_alerts": div_unusual,
        "section3_global_benchmarks_30_individual": benchmarks_30,
        "section4_new_radar_kr": kr_radar,
        "section4_new_radar_us": us_radar,
        "section4_new_radar_asia3": asia3_radar,
    }

    ledger_path = f"reports/berkshire_ledger_{NOW_DT.strftime('%Y%m%d_%H%M')}.json"
    with open(ledger_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)

    print("🧠 [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 통합 브리핑 생성 중...")
    used_model, report_body = generate_ai_report(payload)

    session_tag = (
        "장전(08:30) 미장마감·국장개장전"
        if NOW_DT.hour < 12
        else ("장중(12:00) 아시아정오점검" if NOW_DT.hour < 15 else "장마감(16:00) 국장·아시아마감")
    )

    prelim_report = (
        f"# 📊 [AI 버크셔 12시간 통합 감사 리포트] {session_tag}\n"
        f"- **발송 시각:** {NOW_KST}\n"
        f"- **적용 모델:** {used_model} | **레이더:** KR·US·JP·TW·HK 5개국 가동\n\n"
        f"{report_body}"
    )

    docs_status = update_google_doc(GOOGLE_DOC_ID, prelim_report)
    audit_footer = run_auto_audit(prelim_report, payload, docs_status)

    full_report = (
        f"{prelim_report}\n\n---\n"
        f"수신처: {RECEIVER_EMAIL} · 모델: {used_model}\n"
        f"{audit_footer}"
    )

    report_path = f"reports/berkshire_audit_{NOW_DT.strftime('%Y%m%d_%H%M')}.md"
    with open(report_path, "w", encoding="utf-8") as f:
        f.write(full_report)

    send_naver_email(f"[AI 버크셔 통합브리핑] {NOW_DT.strftime('%m/%d %H:%M')} ({session_tag})", full_report)
    print(f"✅ 전체 파이프라인 완료! ({audit_footer})")


if __name__ == "__main__":
    main()
