import os
import io
import re
import json
import time
import math
import random
import zipfile
import smtplib
import argparse
import threading
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from concurrent.futures import ThreadPoolExecutor, as_completed

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import yfinance as yf
from googleapiclient.discovery import build
from google import genai
from google.genai import types


# ==============================================================================
# 1. 환경 변수, 디렉터리 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", "pakjuny@naver.com").strip()
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

CACHE_DIR = "cache"
REPORT_DIR = "reports"

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"

SEC_RSS_BASE = "https://www.sec.gov/cgi-bin/browse-edgar"
SEC_DAILY_IDX_BASE = "https://www.sec.gov/Archives/edgar/daily-index"
SEC_SUBMISSIONS_BASE = "https://data.sec.gov/submissions"
SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"

SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireResearch/5.0 (pakjuny@naver.com)",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json, text/xml, application/atom+xml, text/plain, */*",
}

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "application/json, application/xml, text/xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
US_DAILY_START_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")
US_D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")

# 종료된 구버전(gemini-2.5-flash 등) 제거 및 최신 활성 모델 우선순위 지정
GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
    "gemini-3.8-pro",
]


def get_session_label(dt_kst: datetime) -> str:
    h = dt_kst.hour
    if 5 <= h < 11:
        return "1회차·07:30 미장마감/국장개장전"
    if 11 <= h < 17:
        return "2회차·13:30 아시아장중/DART중간점검"
    if 17 <= h < 23:
        return "3회차·19:30 국장마감/장후공시집중"
    return "4회차·01:30 미장장중/SEC실시간"


SESSION_LABEL = get_session_label(NOW_DT)


# ==============================================================================
# 2. 스레드 안전 HTTP 세션 및 공통 유틸리티
# ==============================================================================
_thread_local = threading.local()


def get_session() -> requests.Session:
    sess = getattr(_thread_local, "session", None)
    if sess is None:
        sess = requests.Session()
        retry = Retry(
            total=2,
            backoff_factor=0.5,
            status_forcelist=[429, 500, 502, 503, 504],
            allowed_methods=["GET"],
        )
        adapter = HTTPAdapter(max_retries=retry, pool_connections=16, pool_maxsize=16)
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


def normalize_div_yield(price, div_rate, raw_dy, trailing_dy=None):
    """yfinance 1.8+ dividendYield(% 단위)와 소수 비율 분리 및 100배 왜곡 차단"""
    if price and div_rate:
        try:
            calc = (float(div_rate) / float(price)) * 100.0
            if 0.0 <= calc <= 25.0:
                return safe_round(calc, 2)
        except Exception:
            pass

    if trailing_dy is not None:
        try:
            td = float(trailing_dy)
            if not math.isnan(td) and not math.isinf(td) and td >= 0:
                pct = td * 100.0 if td < 0.35 else td
                if 0.0 <= pct <= 25.0:
                    return safe_round(pct, 2)
        except Exception:
            pass

    if raw_dy is not None:
        try:
            f_dy = float(raw_dy)
            if math.isnan(f_dy) or math.isinf(f_dy) or f_dy < 0:
                return None
            # yfinance v1.8+ dividendYield는 이미 백분율(예: 0.69 -> 0.69%, 5.53 -> 5.53%)
            if f_dy < 0.05:
                f_dy = f_dy * 100.0
            if 0.0 <= f_dy <= 25.0:
                return safe_round(f_dy, 2)
        except Exception:
            pass
    return None


# ==============================================================================
# 3. 마스터 유니버스 정의 (코어·관찰 8종목 / 10개 권역 ETF / 8개국 30개 업종)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {
        "name": "신대양제지",
        "yf_ticker": "016590.KS",
        "group": "코어 보유",
        "weight_band": "28.8% (목표 25~29%)",
        "track": "저PBR자산+소각잠재",
        "target_price": None,
    },
    "111710": {
        "name": "남화산업",
        "yf_ticker": "111710.KQ",
        "group": "코어 1순위",
        "weight_band": "29.7% (목표 24~30%)",
        "track": "고배당+무차입순현금",
        "target_price": None,
    },
    "028100": {
        "name": "동아지질",
        "yf_ticker": "028100.KS",
        "group": "코어 2순위",
        "weight_band": "23.7% (목표 21~24%)",
        "track": "PEF회수+자사주소각",
        "target_price": None,
    },
    "007700": {
        "name": "F&F홀딩스",
        "yf_ticker": "007700.KS",
        "group": "코어 3순위",
        "weight_band": "17.8% (목표 18~20%)",
        "track": "주주환원60%+저평가",
        "target_price": 17290,
    },
    "078000": {
        "name": "텔코웨어",
        "yf_ticker": "078000.KS",
        "group": "지정 관찰",
        "weight_band": "0.0% (목표 0~5%)",
        "track": "배당성장+자사주상폐",
        "target_price": None,
    },
    "036560": {
        "name": "KZ정밀",
        "yf_ticker": "036560.KQ",
        "group": "지정 관찰",
        "weight_band": "0.0% (목표 0~5%)",
        "track": "고배당8%+배당성향40%",
        "target_price": None,
    },
    "015360": {
        "name": "INVENI",
        "yf_ticker": "015360.KS",
        "group": "지정 관찰",
        "weight_band": "0.0% (목표 0~5%)",
        "track": "고배당8%+지배구조개선",
        "target_price": None,
    },
    "036530": {
        "name": "SNT홀딩스",
        "yf_ticker": "036530.KS",
        "group": "지정 관찰",
        "weight_band": "0.0% (목표 0~5%)",
        "track": "배당성장+자사주신탁",
        "target_price": None,
    },
}

REGION_ETFS = [
    {"region": "한국 (KR)", "ticker": "EWY", "name": "iShares MSCI South Korea"},
    {"region": "미국 (US)", "ticker": "SPY", "name": "SPDR S&P 500"},
    {"region": "일본 (JP)", "ticker": "EWJ", "name": "iShares MSCI Japan"},
    {"region": "중국 본토 (CN)", "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만 (TW)", "ticker": "EWT", "name": "iShares MSCI Taiwan"},
    {"region": "홍콩 (HK)", "ticker": "EWH", "name": "iShares MSCI Hong Kong"},
    {"region": "신흥-베트남 (VN)", "ticker": "VNM", "name": "VanEck Vietnam"},
    {"region": "신흥-인도 (IN)", "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "신흥-남미 (LATAM)", "ticker": "ILF", "name": "iShares Latin America 40"},
    {"region": "신흥-동남아 (ASEAN)", "ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
]

COUNTRY_SECTOR_LEADERS = {
    "KR": [
        ("반도체", "005930.KS", "삼성전자"),
        ("AI·소프트웨어", "035420.KS", "NAVER"),
        ("자동차·모빌리티", "005380.KS", "현대차"),
        ("2차전지·배터리", "373220.KS", "LG에너지솔루션"),
        ("조선·해양", "329180.KS", "HD현대중공업"),
        ("방위산업", "012450.KS", "한화에어로스페이스"),
        ("전력기기·원전", "267260.KS", "HD현대일렉트릭"),
        ("철강·비철금속", "005490.KS", "POSCO홀딩스"),
        ("화학·정유", "051910.KS", "LG화학"),
        ("바이오·헬스케어", "207940.KS", "삼성바이오로직스"),
        ("은행·금융지주", "105560.KS", "KB금융"),
        ("증권·보험", "032830.KS", "삼성생명"),
        ("통신서비스", "017670.KS", "SK텔레콤"),
        ("유틸리티·전력", "015760.KS", "한국전력"),
        ("음식료·필수소비", "097950.KS", "CJ제일제당"),
        ("화장품·뷰티", "090430.KS", "아모레퍼시픽"),
        ("엔터·미디어", "352820.KS", "하이브"),
        ("해운·물류", "011200.KS", "HMM"),
        ("건설·인프라", "000720.KS", "현대건설"),
        ("기계·로봇", "277810.KQ", "레인보우로보틱스"),
        ("지주회사", "003550.KS", "LG"),
        ("소매·유통", "139480.KS", "이마트"),
        ("제약·CDMO", "068270.KS", "셀트리온"),
        ("IT하드웨어·전자", "009150.KS", "삼성전기"),
        ("게임", "259960.KS", "크래프톤"),
        ("항공·여행", "003490.KS", "대한항공"),
        ("섬유·의류", "383220.KS", "F&F"),
        ("제지·포장", "016590.KS", "신대양제지"),
        ("가전·디스플레이", "066570.KS", "LG전자"),
        ("인프라·리츠", "088980.KS", "맥쿼리인프라"),
    ],
    "US": [
        ("반도체", "NVDA", "NVIDIA"),
        ("AI·소프트웨어", "MSFT", "Microsoft"),
        ("자동차·모빌리티", "TSLA", "Tesla"),
        ("2차전지·배터리", "ALB", "Albemarle"),
        ("조선·해양", "HII", "Huntington Ingalls"),
        ("방위산업", "RTX", "RTX Corp"),
        ("전력기기·원전", "GEV", "GE Vernova"),
        ("철강·비철금속", "FCX", "Freeport-McMoRan"),
        ("화학·정유", "XOM", "Exxon Mobil"),
        ("바이오·헬스케어", "LLY", "Eli Lilly"),
        ("은행·금융지주", "JPM", "JPMorgan Chase"),
        ("증권·보험", "BRK-B", "Berkshire Hathaway"),
        ("통신서비스", "TMUS", "T-Mobile US"),
        ("유틸리티·전력", "NEE", "NextEra Energy"),
        ("음식료·필수소비", "PG", "Procter & Gamble"),
        ("화장품·뷰티", "EL", "Estee Lauder"),
        ("엔터·미디어", "NFLX", "Netflix"),
        ("해운·물류", "UPS", "United Parcel Service"),
        ("건설·인프라", "URI", "United Rentals"),
        ("기계·로봇", "CAT", "Caterpillar"),
        ("지주회사", "HON", "Honeywell"),
        ("소매·유통", "WMT", "Walmart"),
        ("제약·CDMO", "JNJ", "Johnson & Johnson"),
        ("IT하드웨어·전자", "AAPL", "Apple"),
        ("게임", "EA", "Electronic Arts"),
        ("항공·여행", "DAL", "Delta Air Lines"),
        ("섬유·의류", "NKE", "Nike"),
        ("제지·포장", "IP", "International Paper"),
        ("가전·디스플레이", "AMZN", "Amazon"),
        ("인프라·리츠", "PLD", "Prologis"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC"),
        ("AI·소프트웨어", "002230.SZ", "iFlytek"),
        ("자동차·모빌리티", "002594.SZ", "BYD"),
        ("2차전지·배터리", "300750.SZ", "CATL"),
        ("조선·해양", "600150.SS", "China CSSC Holdings"),
        ("방위산업", "600760.SS", "AVIC Shenyang"),
        ("전력기기·원전", "601985.SS", "China National Nuclear"),
        ("철강·비철금속", "601899.SS", "Zijin Mining"),
        ("화학·정유", "600938.SS", "CNOOC"),
        ("바이오·헬스케어", "603259.SS", "WuXi AppTec"),
        ("은행·금융지주", "601398.SS", "ICBC"),
        ("증권·보험", "601318.SS", "Ping An Insurance"),
        ("통신서비스", "600941.SS", "China Mobile"),
        ("유틸리티·전력", "600900.SS", "China Yangtze Power"),
        ("음식료·필수소비", "600519.SS", "Kweichow Moutai"),
        ("화장품·뷰티", "603605.SS", "Proya Cosmetics"),
        ("엔터·미디어", "300413.SZ", "Mango Excellent"),
        ("해운·물류", "601919.SS", "COSCO Shipping"),
        ("건설·인프라", "601668.SS", "China State Const"),
        ("기계·로봇", "300124.SZ", "Shenzhen Inovance"),
        ("지주회사", "600690.SS", "Haier Smart Home"),
        ("소매·유통", "601888.SS", "China Tourism Duty Free"),
        ("제약·CDMO", "600276.SS", "Jiangsu Hengrui"),
        ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision"),
        ("게임", "002602.SZ", "Zhejiang Century Huatong"),
        ("항공·여행", "601111.SS", "Air China"),
        ("섬유·의류", "603877.SS", "Peacebird"),
        ("제지·포장", "002078.SZ", "Shandong Sun Paper"),
        ("가전·디스플레이", "000333.SZ", "Midea Group"),
        ("인프라·리츠", "600048.SS", "Poly Developments"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron"),
        ("AI·소프트웨어", "9984.T", "SoftBank Group"),
        ("자동차·모빌리티", "7203.T", "Toyota Motor"),
        ("2차전지·배터리", "6752.T", "Panasonic Holdings"),
        ("조선·해양", "7011.T", "Mitsubishi Heavy Ind"),
        ("방위산업", "7012.T", "Kawasaki Heavy Ind"),
        ("전력기기·원전", "6501.T", "Hitachi"),
        ("철강·비철금속", "5401.T", "Nippon Steel"),
        ("화학·정유", "4063.T", "Shin-Etsu Chemical"),
        ("바이오·헬스케어", "4568.T", "Daiichi Sankyo"),
        ("은행·금융지주", "8306.T", "Mitsubishi UFJ"),
        ("증권·보험", "8766.T", "Tokio Marine"),
        ("통신서비스", "9432.T", "NTT"),
        ("유틸리티·전력", "9501.T", "Tokyo Electric Power"),
        ("음식료·필수소비", "2914.T", "Japan Tobacco"),
        ("화장품·뷰티", "4911.T", "Shiseido"),
        ("엔터·미디어", "6758.T", "Sony Group"),
        ("해운·물류", "9101.T", "Nippon Yusen"),
        ("건설·인프라", "1801.T", "Taisei Corp"),
        ("기계·로봇", "6861.T", "Keyence"),
        ("지주회사", "8058.T", "Mitsubishi Corp"),
        ("소매·유통", "9983.T", "Fast Retailing"),
        ("제약·CDMO", "4502.T", "Takeda Pharma"),
        ("IT하드웨어·전자", "6981.T", "Murata Manufacturing"),
        ("게임", "7974.T", "Nintendo"),
        ("항공·여행", "9202.T", "ANA Holdings"),
        ("섬유·의류", "3402.T", "Toray Industries"),
        ("제지·포장", "3861.T", "Oji Holdings"),
        ("가전·디스플레이", "6503.T", "Mitsubishi Electric"),
        ("인프라·리츠", "8801.T", "Mitsui Fudosan"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC"),
        ("AI·소프트웨어", "2382.TW", "Quanta Computer"),
        ("자동차·모빌리티", "2207.TW", "Hotai Motor"),
        ("2차전지·배터리", "2308.TW", "Delta Electronics"),
        ("조선·해양", "2208.TW", "CSBC Corp"),
        ("방위산업", "2634.TW", "Aerospace Ind Dev"),
        ("전력기기·원전", "1519.TW", "Fortune Electric"),
        ("철강·비철금속", "2002.TW", "China Steel"),
        ("화학·정유", "6505.TW", "Formosa Petrochemical"),
        ("바이오·헬스케어", "6446.TW", "PharmaEssentia"),
        ("은행·금융지주", "2881.TW", "Fubon Financial"),
        ("증권·보험", "2882.TW", "Cathay Financial"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom"),
        ("유틸리티·전력", "9921.TW", "Giant Manufacturing"),
        ("음식료·필수소비", "1216.TW", "Uni-President"),
        ("화장품·뷰티", "4137.TW", "Chlitina Holding"),
        ("엔터·미디어", "3045.TW", "Taiwan Mobile"),
        ("해운·물류", "2603.TW", "Evergreen Marine"),
        ("건설·인프라", "2542.TW", "Highwealth Const"),
        ("기계·로봇", "2049.TW", "Hiwin Technologies"),
        ("지주회사", "1301.TW", "Formosa Plastics"),
        ("소매·유통", "2912.TW", "President Chain Store"),
        ("제약·CDMO", "4743.TWO", "Oneness Biotech"),
        ("IT하드웨어·전자", "2317.TW", "Hon Hai Precision"),
        ("게임", "3293.TWO", "International Games"),
        ("항공·여행", "2618.TW", "EVA Airways"),
        ("섬유·의류", "1476.TW", "Eclat Textile"),
        ("제지·포장", "1907.TW", "YFY Inc"),
        ("가전·디스플레이", "2357.TW", "ASUSTeK Computer"),
        ("인프라·리츠", "5522.TW", "Farglory Land"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)"),
        ("AI·소프트웨어", "0700.HK", "Tencent Holdings"),
        ("자동차·모빌리티", "1211.HK", "BYD Co (HK)"),
        ("2차전지·배터리", "1772.HK", "Ganfeng Lithium"),
        ("조선·해양", "0317.HK", "CSSC Offshore"),
        ("방위산업", "2357.HK", "AviChina Industry"),
        ("전력기기·원전", "1816.HK", "CGN Power"),
        ("철강·비철금속", "2899.HK", "Zijin Mining (HK)"),
        ("화학·정유", "0883.HK", "CNOOC (HK)"),
        ("바이오·헬스케어", "2269.HK", "WuXi Biologics"),
        ("은행·금융지주", "0005.HK", "HSBC Holdings"),
        ("증권·보험", "1299.HK", "AIA Group"),
        ("통신서비스", "0941.HK", "China Mobile (HK)"),
        ("유틸리티·전력", "0002.HK", "CLP Holdings"),
        ("음식료·필수소비", "0291.HK", "China Resources Beer"),
        ("화장품·뷰티", "1910.HK", "Samsonite"),
        ("엔터·미디어", "1024.HK", "Kuaishou Technology"),
        ("해운·물류", "0316.HK", "Orient Overseas"),
        ("건설·인프라", "0688.HK", "China Overseas Land"),
        ("기계·로봇", "0669.HK", "Techtronic Industries"),
        ("지주회사", "0001.HK", "CK Hutchison"),
        ("소매·유통", "9988.HK", "Alibaba Group"),
        ("제약·CDMO", "1177.HK", "Sino Biopharm"),
        ("IT하드웨어·전자", "1810.HK", "Xiaomi Corp"),
        ("게임", "9999.HK", "NetEase"),
        ("항공·여행", "0293.HK", "Cathay Pacific"),
        ("섬유·의류", "2020.HK", "ANTA Sports"),
        ("제지·포장", "2689.HK", "Nine Dragons Paper"),
        ("가전·디스플레이", "6690.HK", "Haier Smart Home (HK)"),
        ("인프라·리츠", "0823.HK", "Link REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp"),
        ("AI·소프트웨어", "CMG.VN", "CMC Corp"),
        ("자동차·모빌리티", "HHS.VN", "Hoang Huy Investment"),
        ("2차전지·배터리", "PAC.VN", "Dry Cell & Storage Battery"),
        ("조선·해양", "HAH.VN", "Hai An Transport"),
        ("방위산업", "PC1.VN", "PC1 Group"),
        ("전력기기·원전", "GEX.VN", "GELEX Group"),
        ("철강·비철금속", "HPG.VN", "Hoa Phat Group"),
        ("화학·정유", "GAS.VN", "PetroVietnam Gas"),
        ("바이오·헬스케어", "DHG.VN", "DHG Pharmaceutical"),
        ("은행·금융지주", "VCB.VN", "Vietcombank"),
        ("증권·보험", "SSI.VN", "SSI Securities"),
        ("통신서비스", "CTR.VN", "Viettel Construction"),
        ("유틸리티·전력", "POW.VN", "PetroVietnam Power"),
        ("음식료·필수소비", "VNM.VN", "Vinamilk"),
        ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry"),
        ("엔터·미디어", "YEG.VN", "Yeah1 Group"),
        ("해운·물류", "GMD.VN", "Gemadept Corp"),
        ("건설·인프라", "VCG.VN", "Vinaconex"),
        ("기계·로봇", "REE.VN", "REE Corp"),
        ("지주회사", "VIC.VN", "Vingroup"),
        ("소매·유통", "MWG.VN", "Mobile World Inv"),
        ("제약·CDMO", "IMP.VN", "Imexpharm"),
        ("IT하드웨어·전자", "DGW.VN", "Digiworld Corp"),
        ("게임", "ELC.VN", "ELCOM Corp"),
        ("항공·여행", "HVN.VN", "Vietnam Airlines"),
        ("섬유·의류", "TCM.VN", "Thanh Cong Textile"),
        ("제지·포장", "DHC.VN", "Dong Hai Ben Tre"),
        ("가전·디스플레이", "RAL.VN", "Rang Dong Light Source"),
        ("인프라·리츠", "VHM.VN", "Vinhomes"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi"),
        ("AI·소프트웨어", "TCS.NS", "Tata Consultancy"),
        ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra"),
        ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries"),
        ("조선·해양", "MAZDOCK.NS", "Mazagon Dock Shipbuilders"),
        ("방위산업", "HAL.NS", "Hindustan Aeronautics"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India"),
        ("철강·비철금속", "TATASTEEL.NS", "Tata Steel"),
        ("화학·정유", "RELIANCE.NS", "Reliance Industries"),
        ("바이오·헬스케어", "SUNPHARMA.NS", "Sun Pharma"),
        ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank"),
        ("증권·보험", "LICI.NS", "Life Insurance Corp"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel"),
        ("유틸리티·전력", "NTPC.NS", "NTPC Ltd"),
        ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever"),
        ("화장품·뷰티", "TITAN.NS", "Titan Company"),
        ("엔터·미디어", "ZEEL.NS", "Zee Entertainment"),
        ("해운·물류", "ADANIPORTS.NS", "Adani Ports"),
        ("건설·인프라", "LT.NS", "Larsen & Toubro"),
        ("기계·로봇", "ABB.NS", "ABB India"),
        ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv"),
        ("소매·유통", "DMART.NS", "Avenue Supermarts"),
        ("제약·CDMO", "DIVISLAB.NS", "Divi's Laboratories"),
        ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies"),
        ("게임", "NAZARA.NS", "Nazara Technologies"),
        ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"),
        ("섬유·의류", "PAGEIND.NS", "Page Industries"),
        ("제지·포장", "JKPAPER.NS", "JK Paper"),
        ("가전·디스플레이", "HAVELLS.NS", "Havells India"),
        ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

POSITIVE_TRIGGERS = (
    "배당", "공개매수", "소각", "자기주식", "기업가치제고",
    "대량보유", "최대주주변경", "단일판매", "공급계약", "무상증자",
)
RED_FLAG_WORDS = (
    "유상증자", "전환사채", "신주인수권부사채", "교환사채",
    "감자", "상장폐지", "관리종목", "회생", "파산", "자기주식처분",
)


def load_dividend_watchlist():
    """v2.0(81종목) 우선 로드 -> v1 -> 내장 기본 리스트 폴백"""
    for filepath in ("dividend_growth_watchlist_v2.json", "dividend_growth_watchlist.json"):
        if os.path.exists(filepath):
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict):
                if "stocks" in data:
                    return data["stocks"]
                if "watchlist" in data:
                    return data["watchlist"]
            if isinstance(data, list):
                return data
    return [
        {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
        {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
        {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "가전·전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": False},
        {"ticker": "066575", "name": "LG전자우", "market": "KR", "sector": "가전·전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": True},
        {"ticker": "CLX", "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
        {"ticker": "MO", "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
    ]


# ==============================================================================
# 4. 데이터 수집 모듈 (OpenDART 일일 캐싱 + 네이버/yfinance 이중 폴백)
# ==============================================================================
def get_corp_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"dart_corp_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    sess = get_session()
    for _ in range(3):
        try:
            res = sess.get(
                f"{DART_API_BASE}/corpCode.xml",
                params={"crtfc_key": DART_API_KEY},
                timeout=25,
            )
            if res.content[:2] != b"PK":
                time.sleep(1.5)
                continue
            with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
                root = ET.fromstring(zf.read("CORPCODE.xml"))
            code_to_corp = {}
            for x in root.findall("list"):
                sc = (x.findtext("stock_code") or "").strip()
                cc = (x.findtext("corp_code") or "").strip()
                if len(sc) == 6 and cc:
                    code_to_corp[sc] = cc
            if code_to_corp:
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(code_to_corp, f, ensure_ascii=False)
                return code_to_corp
        except Exception:
            time.sleep(1.5)
    return {}


def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {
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
        "market_cap": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="7mo", auto_adjust=True)
        if hist is not None and not hist.empty:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                out["price"] = safe_round(closes.iloc[-1], 2)
            if len(closes) >= 2:
                out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1.0) * 100.0, 2)
            if len(closes) >= 21:
                out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-21] - 1.0) * 100.0, 2)
            if len(closes) >= 2:
                idx_6m = -126 if len(closes) >= 126 else 0
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[idx_6m] - 1.0) * 100.0, 2)

        inf = {}
        try:
            inf = tk.info or {}
        except Exception:
            inf = {}

        if out["price"] is None:
            out["price"] = safe_round(
                inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"),
                2,
            )

        out["market_cap"] = inf.get("marketCap")
        out["per"] = safe_round(inf.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)

        if not is_etf:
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
                out["roe_pct"] = safe_round(float(inf["returnOnEquity"]) * 100.0, 1)
            if inf.get("payoutRatio") is not None:
                out["payout_pct"] = safe_round(float(inf["payoutRatio"]) * 100.0, 1)

        out["div_yield_pct"] = normalize_div_yield(
            out["price"],
            inf.get("dividendRate"),
            inf.get("dividendYield") if not is_etf else (inf.get("yield") or inf.get("dividendYield")),
            inf.get("trailingAnnualDividendYield"),
        )
    except Exception:
        pass
    return out


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "mcap_eok": None}
    sess = get_session()
    try:
        r1 = sess.get(f"{NAVER_M_BASE}/{code}/basic", headers=WEB_HEADERS, timeout=8).json()
        p_raw = parse_num(r1.get("closePrice"))
        if p_raw:
            out["price"] = int(round(p_raw))
        out["chg_pct"] = safe_round(parse_num(r1.get("fluctuationsRatio")), 2)
    except Exception:
        pass

    try:
        r2 = sess.get(f"{NAVER_M_BASE}/{code}/integration", headers=WEB_HEADERS, timeout=8).json()
        dps_val = None
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value", "")).strip()
            if k == "per" and out["per"] is None:
                out["per"] = safe_round(parse_num(v), 2)
            elif k == "pbr" and out["pbr"] is None:
                out["pbr"] = safe_round(parse_num(v), 2)
            elif k in ("dividendYieldRatio", "dividendYield") and out["div_yield"] is None:
                dy = safe_round(parse_num(v), 2)
                if dy is not None and 0.0 <= dy <= 25.0:
                    out["div_yield"] = dy
            elif k in ("dividend", "perShareDividend"):
                dps_val = parse_num(v)
            elif k == "marketValue":
                out["mcap_eok"] = v.replace("억", "").replace(",", "").strip()

        if out["div_yield"] is None and dps_val and out["price"]:
            calc_dy = (dps_val / out["price"]) * 100.0
            if 0.0 <= calc_dy <= 25.0:
                out["div_yield"] = safe_round(calc_dy, 2)
    except Exception:
        pass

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


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15):
    items = []
    if not corp_code:
        return items
    sess = get_session()
    try:
        dl = sess.get(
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
                items.append({
                    "date": rdt,
                    "title": rnm,
                    "doc_id": rno,
                    "is_today": (rdt == TODAY_STR),
                    "is_7d": (rdt >= D7_STR),
                    "is_positive": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                    "url": f"{DART_VIEW_BASE}{rno}",
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 5. [1/5]~[3/5] 코어·관찰 8종목 / 10개 권역 ETF / 8개국 30업종 & 16선 / 배당성장주
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        price = rt["price"] or yf_m["price"]
        tp = meta.get("target_price")
        upside = safe_round((tp / price - 1.0) * 100.0, 1) if (tp and price) else None
        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": price,
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "per": rt["per"] or yf_m["per"],
            "pbr": rt["pbr"] or yf_m["pbr"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "target_price": tp,
            "upside_to_target_pct": upside,
            "has_red_flag": len(red_flags) > 0,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": disc[0] if disc else None,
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
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))


def collect_country_sectors_and_16_picks():
    """8개 핵심국 x 30업종 시총 대표주 수집 + 국가별 추세 + 국가별 유망주 16선(국별 2종목) 선별"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _fetch_one(t):
        country, sector, yf_tkr, name = t
        m = fetch_yf_metrics(yf_tkr)
        if country == "KR":
            code = yf_tkr.split(".")[0]
            rt = fetch_kr_realtime(code)
            if rt.get("price"):
                m["price"] = rt["price"]
            if rt.get("chg_pct") is not None:
                m["chg_1d_pct"] = rt["chg_pct"]
            if rt.get("per"):
                m["per"] = rt["per"]
            if rt.get("pbr"):
                m["pbr"] = rt["pbr"]
            if rt.get("div_yield") is not None:
                m["div_yield_pct"] = rt["div_yield"]

        pbr = m.get("pbr")
        per = m.get("per")
        roe = m.get("roe_pct")
        dy = m.get("div_yield_pct")
        r1m = m.get("ret_1m_pct")
        score = 0.0
        reasons = []
        if pbr is not None and 0 < pbr <= 1.2:
            score += 25.0
            reasons.append(f"저PBR({pbr}x)")
        elif pbr is not None and 0 < pbr <= 2.2:
            score += 15.0
        if per is not None and 0 < per <= 14.0:
            score += 25.0
            reasons.append(f"저PER({per}x)")
        elif per is not None and 0 < per <= 22.0:
            score += 15.0
        if roe is not None and roe >= 15.0:
            score += 25.0
            reasons.append(f"고ROE({roe}%)")
        elif roe is not None and roe >= 10.0:
            score += 15.0
        if dy is not None and dy >= 3.0:
            score += 15.0
            reasons.append(f"배당({dy}%)")
        if r1m is not None and r1m > 0:
            score += min(10.0, r1m * 0.5)
            reasons.append(f"1M강세({r1m:+.1f}%)")

        return {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": m["ret_6m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "pick_score": round(score, 1),
            "pick_reasons": ", ".join(reasons) if reasons else "업종대표안정성",
        }

    records = []
    with ThreadPoolExecutor(max_workers=12) as ex:
        for row in ex.map(_fetch_one, tasks):
            records.append(row)

    by_country = {c: [] for c in COUNTRY_SECTOR_LEADERS}
    by_sector = {}
    for r in records:
        by_country[r["country"]].append(r)
        by_sector.setdefault(r["sector"], []).append(r)

    country_summaries = []
    country_picks_16 = []
    for c, items in by_country.items():
        valid_1m = [x["ret_1m_pct"] for x in items if x["ret_1m_pct"] is not None]
        valid_6m = [x["ret_6m_pct"] for x in items if x["ret_6m_pct"] is not None]
        up_1m = sum(1 for v in valid_1m if v > 0)
        sorted_1m = sorted([x for x in items if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries.append({
            "country": c,
            "up_1m_count": up_1m,
            "total_sectors": len(items),
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3": [{"sector": x["sector"], "name": x["name"], "ret_1m": x["ret_1m_pct"]} for x in sorted_1m[:3]],
            "bottom3": [{"sector": x["sector"], "name": x["name"], "ret_1m": x["ret_1m_pct"]} for x in sorted_1m[-3:]],
        })
        valid_picks = [x for x in items if x["price"] is not None]
        top2 = sorted(valid_picks, key=lambda x: x["pick_score"], reverse=True)[:2]
        country_picks_16.extend(top2)

    sector_matrix = []
    for sec_name, items in by_sector.items():
        v1m = [x["ret_1m_pct"] for x in items if x["ret_1m_pct"] is not None]
        v6m = [x["ret_6m_pct"] for x in items if x["ret_6m_pct"] is not None]
        best = max([x for x in items if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], default=None)
        kr_item = next((x for x in items if x["country"] == "KR"), {})
        us_item = next((x for x in items if x["country"] == "US"), {})
        asia_notes = [
            f"{x['country']}:{x['name']}({x['ret_1m_pct']:+.1f}%)"
            for x in items
            if x["country"] not in ("KR", "US") and x["ret_1m_pct"] is not None
        ]
        sector_matrix.append({
            "sector": sec_name,
            "avg_1m_pct": safe_round(sum(v1m) / len(v1m), 2) if v1m else None,
            "avg_6m_pct": safe_round(sum(v6m) / len(v6m), 2) if v6m else None,
            "strongest": f"{best['country']} {best['name']} ({best['ret_1m_pct']:+.1f}%)" if best else "N/A",
            "kr_rep": f"{kr_item.get('name', 'N/A')} ({kr_item.get('ret_1m_pct')}% / PBR {kr_item.get('pbr')})",
            "us_rep": f"{us_item.get('name', 'N/A')} ({us_item.get('ret_1m_pct')}% / PER {us_item.get('per')})",
            "asia_summary": ", ".join(asia_notes[:4]),
        })

    return {
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix,
        "country_picks_16": country_picks_16,
    }


def build_dividend_universe_and_guru_picks(watchlist, code_to_corp):
    """배당성장주 우선주->보통주 통합 그룹핑 + Top 10 + 주간·월간 4대 구루 추천"""
    kr_codes = set()
    for it in watchlist:
        if it["market"] == "KR":
            kr_codes.add(it["ticker"])
            kr_codes.add(it.get("parent_ticker", it["ticker"]))

    kr_cache = {}

    def _fetch_kr_div(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=10)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=10) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_div, kr_codes):
            kr_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    non_kr = [it for it in watchlist if it["market"] != "KR"]
    global_cache = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker", it["ticker"])): it["ticker"] for it in non_kr}
        for fut in as_completed(futs):
            global_cache[futs[fut]] = fut.result()

    grouped = {}
    for it in watchlist:
        mkt = it["market"]
        tkr = it["ticker"]
        p_tkr = it.get("parent_ticker", tkr)
        p_name = it.get("parent_name", it["name"])
        is_pref = bool(it.get("is_preferred", False))

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": it.get("sector", ""),
            "eval_profile": it.get("eval_profile", ""),
            "common": {},
            "preferred": [],
            "disclosures_30d": [],
            "flags": [],
        })

        if mkt == "KR":
            b = kr_cache.get(tkr, {})
            rt, yf_m = b.get("rt", {}), b.get("yf", {})
            price = rt.get("price") or yf_m.get("price")
            dy = rt.get("div_yield") if rt.get("div_yield") is not None else yf_m.get("div_yield_pct")
            chg_1d = rt.get("chg_pct") if rt.get("chg_pct") is not None else yf_m.get("chg_1d_pct")

            if not grp["common"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pyf = pb.get("rt", {}), pb.get("yf", {})
                grp["common"] = {
                    "price": prt.get("price") or pyf.get("price"),
                    "chg_1d_pct": prt.get("chg_pct") if prt.get("chg_pct") is not None else pyf.get("chg_1d_pct"),
                    "ret_1m_pct": pyf.get("ret_1m_pct"),
                    "per": prt.get("per") or pyf.get("per"),
                    "pbr": prt.get("pbr") or pyf.get("pbr"),
                    "roe_pct": pyf.get("roe_pct"),
                    "div_yield_pct": prt.get("div_yield") if prt.get("div_yield") is not None else pyf.get("div_yield_pct"),
                }
                grp["disclosures_30d"] = pb.get("disc", [])[:3]

            if is_pref:
                c_p = grp["common"].get("price")
                c_dy = grp["common"].get("div_yield_pct")
                disc_pct = safe_round((1.0 - price / c_p) * 100.0, 1) if (price and c_p) else None
                dy_sp = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None
                bonus = 0.0
                if dy_sp and dy_sp > 0:
                    bonus += dy_sp * 3.0
                if disc_pct and disc_pct > 0:
                    bonus += disc_pct * 0.1
                bonus = min(10.0, round(bonus, 1))
                grp["preferred"].append({
                    "ticker": tkr,
                    "name": it["name"],
                    "price": price,
                    "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy,
                    "discount_pct": disc_pct,
                    "dy_spread_pct": dy_sp,
                    "bonus": bonus,
                })
        else:
            grp["common"] = global_cache.get(tkr, {})

    scored = []
    for p_tkr, g in grouped.items():
        cm = g["common"]
        pbr = cm.get("pbr")
        per = cm.get("per")
        dy = cm.get("div_yield_pct")
        roe = cm.get("roe_pct")
        r1m = cm.get("ret_1m_pct")

        s_val = 30.0 if (pbr and pbr <= 0.8) else (22.0 if (pbr and pbr <= 1.2) else (16.0 if (per and per <= 12.0) else 10.0))
        s_div = 35.0 if (dy and dy >= 5.0) else (28.0 if (dy and dy >= 3.5) else (20.0 if (dy and dy >= 2.0) else 10.0))
        s_roe = 25.0 if (roe and roe >= 12.0) else (18.0 if (roe and roe >= 8.0) else (13.0 if roe is None else 10.0))
        base = s_val + s_div + s_roe
        pref_bonus = max([p["bonus"] for p in g["preferred"]], default=0.0)

        gurus = []
        if roe is not None and roe >= 12.0:
            gurus.append("버핏(고ROE·해자)")
        if (per is not None and per <= 12.0) and (roe is None or roe >= 9.0):
            gurus.append("멍거(합리적가격·우량)")
        if (dy is not None and dy >= 4.0) or (pbr is not None and pbr <= 0.65):
            gurus.append("단융핑(주주환원·안전마진)")
        if (g["market"] != "US") and (pbr is not None and pbr <= 0.85):
            gurus.append("리루(아시아저PBR·가치개선)")
        if not gurus:
            gurus.append("단융핑(배당지속성)")

        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            g["flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                g["flags"].append(f"RedFlag:{d['title']}")

        g["base_score"] = round(base, 1)
        g["pref_bonus"] = pref_bonus
        g["final_score"] = round(base + pref_bonus, 1)
        g["guru_matches"] = gurus
        g["ret_1m_pct"] = r1m
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    top10 = scored[:10]
    weekly_guru_5 = sorted(
        scored[:25],
        key=lambda x: x["final_score"] - max(x.get("ret_1m_pct") or 0.0, 0.0) * 0.4,
        reverse=True,
    )[:5]
    monthly_guru_5 = sorted(
        scored[:20],
        key=lambda x: (len(x["guru_matches"]), x["final_score"]),
        reverse=True,
    )[:5]
    unusual = [g for g in scored if g["flags"]][:15]
    return {
        "total_tickers": len(watchlist),
        "total_groups": len(scored),
        "top10": top10,
        "weekly_guru_top5": weekly_guru_5,
        "monthly_guru_top5": monthly_guru_5,
        "unusual_alerts": unusual,
    }


# ==============================================================================
# 6. [4/5] 한·미 신규 레이더 (한국 OpenDART + 미국 SEC/WireRSS/YF_News 3중 엔진)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
    sess = get_session()
    for page in range(1, 7):
        try:
            res = sess.get(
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
                    w_pts = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3 if "대량보유" in rnm else 2)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["score"] += w_pts * 3
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["score"] += w_pts * 2
                    else:
                        entry["score"] += w_pts
        except Exception:
            break

    all_hits = list(radar_map.values())
    daily_top = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_top = sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            sc = it["ticker"]
            if sc not in enriched:
                enriched[sc] = fetch_kr_realtime(sc)
            it["metrics"] = enriched[sc]
            it["events"] = it["events"][:3]
            it["rationale"] = f"최근30일 공시 {it['monthly_cnt']}건(당일 {it['daily_cnt']}건) / 가중점수 {it['score']}점"
    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def _load_sec_cik_ticker_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"sec_cik_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    sess = get_session()
    cik_map = {}
    try:
        r = sess.get(SEC_TICKERS_URL, headers=SEC_HEADERS, timeout=12)
        if r.status_code == 200:
            data = r.json()
            for _, row in data.items():
                cik10 = str(row.get("cik_str", "")).zfill(10)
                tkr = str(row.get("ticker", "")).upper().strip()
                title = str(row.get("title", "")).strip()
                if cik10 and tkr and tkr.isalpha() and len(tkr) <= 5:
                    cik_map[cik10] = {"ticker": tkr, "name": title}
            if cik_map:
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(cik_map, f, ensure_ascii=False)
    except Exception:
        pass
    return cik_map


def resolve_sec_issuer(cik10, cik_map):
    cik10 = str(cik10).zfill(10)
    if cik10 in cik_map:
        return cik_map[cik10]["ticker"], cik_map[cik10]["name"]
    sess = get_session()
    try:
        time.sleep(0.15)
        r = sess.get(f"{SEC_SUBMISSIONS_BASE}/CIK{cik10}.json", headers=SEC_HEADERS, timeout=10)
        if r.status_code == 200:
            j = r.json()
            tkrs = j.get("tickers") or []
            tkr = str(tkrs[0]).upper().strip() if tkrs else ""
            name = str(j.get("name") or tkr).strip()
            if tkr and tkr.isalpha() and len(tkr) <= 5:
                cik_map[cik10] = {"ticker": tkr, "name": name}
                return tkr, name
    except Exception:
        pass
    return "", ""


def _parse_yf_news_item(item):
    """yfinance 1.8.0(content 중첩 구조) 및 0.2.x(평면 구조) 동시 호환 파서"""
    if not isinstance(item, dict):
        return "", ""
    content = item.get("content") if isinstance(item.get("content"), dict) else item
    title = str(content.get("title") or "").strip()
    pub_raw = str(content.get("pubDate") or content.get("displayTime") or "").strip()
    pub_date = pub_raw[:10] if len(pub_raw) >= 10 else TODAY_DASH
    return title, pub_date


def scan_us_new_radar(excluded_tickers):
    """SEC 공식 피드/인덱스 + 보도자료 Wire RSS + yfinance 1.8 호환 뉴스 3중 레이더"""
    sess = get_session()
    cik_map = _load_sec_cik_ticker_map()
    candidates = {}
    sec_cnt = 0
    wire_cnt = 0
    yf_news_cnt = 0

    def _add_candidate(tkr, name, fdt, source_tag, title, doc_id, pts):
        tkr = str(tkr).upper().strip()
        if not tkr or not tkr.isalpha() or len(tkr) > 5 or tkr in excluded_tickers:
            return
        up_name = str(name).upper()
        if any(bad in up_name for bad in ("ACQUISITION CORP", "SPAC", "ETF", "TRUST", "FUND")):
            return
        ent = candidates.setdefault(tkr, {
            "ticker": tkr,
            "name": name or tkr,
            "market": "US",
            "events": [],
            "daily_cnt": 0,
            "weekly_cnt": 0,
            "monthly_cnt": 0,
            "score": 0,
        })
        if len(ent["events"]) < 4:
            ent["events"].append({
                "date": fdt or TODAY_DASH,
                "title": f"[{source_tag}] {title[:90]}",
                "doc_id": doc_id or f"{source_tag}-{fdt}",
            })
        ent["monthly_cnt"] += 1
        if fdt >= US_DAILY_START_DASH:
            ent["daily_cnt"] += 1
            ent["score"] += pts * 3
        elif fdt >= US_D7_DASH:
            ent["weekly_cnt"] += 1
            ent["score"] += pts * 2
        else:
            ent["score"] += pts

    # 1-A) SEC 공식 실시간 Atom 피드 (SC 13D, SC 13D/A, SC TO-T, SC 13E3)
    sec_forms = [
        ("SC 13D", 4),
        ("SC 13D/A", 3),
        ("SC TO-T", 5),
        ("SC 13E3", 5),
    ]
    for form_type, pts in sec_forms:
        try:
            time.sleep(0.2)
            resp = sess.get(
                SEC_RSS_BASE,
                params={"action": "getcurrent", "type": form_type, "count": "40", "output": "atom"},
                headers=SEC_HEADERS,
                timeout=12,
            )
            if resp.status_code == 200 and "<entry>" in resp.text:
                root = ET.fromstring(resp.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for ent in root.findall("atom:entry", ns):
                    title_txt = ent.findtext("atom:title", default="", namespaces=ns)
                    updated_txt = ent.findtext("atom:updated", default="", namespaces=ns)[:10] or TODAY_DASH
                    id_txt = ent.findtext("atom:id", default="", namespaces=ns)
                    ciks = re.findall(r"\((\d{10})\)", title_txt)
                    adsh_m = re.search(r"accession-number=([0-9\-]+)", id_txt)
                    target_cik = ciks[-1] if ciks else ""
                    if target_cik:
                        tkr, nm = resolve_sec_issuer(target_cik, cik_map)
                        if tkr:
                            sec_cnt += 1
                            _add_candidate(
                                tkr,
                                nm,
                                updated_txt,
                                f"SEC {form_type}",
                                title_txt,
                                adsh_m.group(1) if adsh_m else target_cik,
                                pts,
                            )
        except Exception:
            pass

    # 1-B) SEC 일일 마스터 인덱스 (최근 평일 2일분, 로컬 캐싱)
    qtr = (NOW_DT.month - 1) // 3 + 1
    for day_offset in range(0, 4):
        dt_check = NOW_DT - timedelta(days=day_offset)
        if dt_check.weekday() >= 5:
            continue
        ymd = dt_check.strftime("%Y%m%d")
        dash_d = dt_check.strftime("%Y-%m-%d")
        idx_cache = os.path.join(CACHE_DIR, f"sec_master_{ymd}.idx")
        idx_text = ""
        if os.path.exists(idx_cache):
            try:
                with open(idx_cache, "r", encoding="utf-8", errors="ignore") as f:
                    idx_text = f.read()
            except Exception:
                idx_text = ""
        else:
            try:
                time.sleep(0.2)
                r_idx = sess.get(
                    f"{SEC_DAILY_IDX_BASE}/{dt_check.year}/QTR{qtr}/master.{ymd}.idx",
                    headers=SEC_HEADERS,
                    timeout=12,
                )
                if r_idx.status_code == 200 and "CIK|Company Name" in r_idx.text:
                    idx_text = r_idx.text
                    with open(idx_cache, "w", encoding="utf-8") as f:
                        f.write(idx_text)
            except Exception:
                pass

        if idx_text:
            matched_rows = 0
            for line in idx_text.splitlines():
                parts = line.split("|")
                if len(parts) < 5:
                    continue
                cik_raw, comp_name, form_nm, fdate, fname = (
                    parts[0],
                    parts[1],
                    parts[2].strip(),
                    parts[3].strip(),
                    parts[4].strip(),
                )
                if form_nm in ("SC 13D", "SC TO-T", "SC 13E3"):
                    tkr, nm = resolve_sec_issuer(cik_raw, cik_map)
                    if tkr:
                        sec_cnt += 1
                        adsh = fname.split("/")[-1].replace(".txt", "")
                        _add_candidate(tkr, nm or comp_name, fdate or dash_d, f"SEC {form_nm}", f"{form_nm} Filing", adsh, 4)
                        matched_rows += 1
                        if matched_rows >= 15:
                            break

    # 2) 보도자료 Wire RSS (GlobeNewswire 기업행동·배당·M&A / PR Newswire)
    wire_feeds = [
        ("GlobeNewswire-M&A", "https://www.globenewswire.com/RssFeed/subjectcode/13-Mergers%20and%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20and%20Acquisitions"),
        ("GlobeNewswire-Div", "https://www.globenewswire.com/RssFeed/subjectcode/25-Dividends/feedTitle/GlobeNewswire%20-%20Dividends"),
        ("GlobeNewswire-Corp", "https://www.globenewswire.com/RssFeed/subjectcode/12-Corporate%20Actions/feedTitle/GlobeNewswire%20-%20Corporate%20Actions"),
        ("PRNewswire-Fin", "https://www.prnewswire.com/rss/financial-services-latest-news.rss"),
    ]
    wire_kw = (
        "repurchase", "buyback", "tender offer", "special dividend",
        "dividend increase", "raises dividend", "strategic alternatives", "going private",
    )
    for feed_name, feed_url in wire_feeds:
        try:
            r_rss = sess.get(feed_url, headers=WEB_HEADERS, timeout=10)
            if r_rss.status_code != 200 or "<item>" not in r_rss.text:
                continue
            root = ET.fromstring(r_rss.text)
            for item in root.findall(".//item")[:35]:
                title = (item.findtext("title") or "").strip()
                desc = (item.findtext("description") or "").strip()
                blob = f"{title} {desc}"
                low_blob = blob.lower()
                if not any(k in low_blob for k in wire_kw):
                    continue
                m_ex = re.search(r"(?:NYSE|NASDAQ|Nasdaq|NYSE American|OTCQX)\s*:\s*([A-Z]{1,5})\b", blob)
                if not m_ex:
                    m_ex = re.search(r"\(([A-Z]{2,5})\)", title)
                if m_ex:
                    tkr = m_ex.group(1)
                    wire_cnt += 1
                    _add_candidate(tkr, tkr, TODAY_DASH, feed_name, title, f"{feed_name}:{tkr}", 3)
        except Exception:
            pass

    # 3) yfinance 1.8 호환 뉴스 레이더 (주요 벤치마크·섹터 ETF 헤드라인 내 기업이벤트 티커 포착)
    for seed_tkr in ("SPY", "IWM", "DIA", "XLF", "XLI"):
        try:
            news_list = yf.Ticker(seed_tkr).news or []
            for n_item in news_list[:15]:
                title, pub_dt = _parse_yf_news_item(n_item)
                if not title:
                    continue
                low_t = title.lower()
                if any(k in low_t for k in ("buyback", "repurchase", "tender offer", "special dividend", "activist", "stake")):
                    m_t = re.search(r"\(([A-Z]{2,5})\)", title)
                    if m_t:
                        yf_news_cnt += 1
                        _add_candidate(m_t.group(1), m_t.group(1), pub_dt, "YF_News", title, f"YF-{pub_dt}", 2)
        except Exception:
            pass

    # 4) yfinance 정량 교차 검증 (동전주 $3 미만 & 초소형주 $200M 미만 노이즈 제외)
    top_raw = sorted(candidates.values(), key=lambda x: x["score"], reverse=True)[:18]
    verified = []
    for item in top_raw:
        m = fetch_yf_metrics(item["ticker"])
        price = m.get("price")
        mcap = m.get("market_cap")
        if price is None or price < 3.0:
            continue
        if mcap is not None and mcap < 200_000_000:
            continue
        pbr = m.get("pbr")
        per = m.get("per")
        dy = m.get("div_yield_pct")
        if pbr is not None and 0 < pbr <= 1.2:
            item["score"] += 3
        if per is not None and 0 < per <= 15.0:
            item["score"] += 3
        if dy is not None and dy >= 3.0:
            item["score"] += 3
        item["metrics"] = m
        item["rationale"] = f"누적 이벤트 {item['monthly_cnt']}건 / 정량검증 통과 (점수 {item['score']}점)"
        verified.append(item)

    daily_us = sorted([x for x in verified if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_us = sorted([x for x in verified if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_us = sorted(verified, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    print(
        f"📡 미국 레이더 통합 수집 완료: SEC={sec_cnt}건, WireRSS={wire_cnt}건, YF_News={yf_news_cnt}건 | "
        f"검증상장사={len(verified)}개 -> 일간={len(daily_us)}, 주간={len(weekly_us)}, 월간={len(monthly_us)}"
    )
    return {
        "counts": {"sec": sec_cnt, "wire_rss": wire_cnt, "yf_news": yf_news_cnt, "verified": len(verified)},
        "daily": daily_us,
        "weekly": weekly_us,
        "monthly": monthly_us,
    }


# ==============================================================================
# 7. AI 리포트 생성 (503 지수 백오프 + 동적 모델 탐색 + 전면 장애 시 정량 자동 폴백)
# ==============================================================================
def build_deterministic_fallback_report(payload, last_err):
    """Gemini API 전면 503/장애 시에도 실행 실패 없이 정량 원장 기반 완결 브리핑을 생성"""
    lines = [
        f"> ⚠️ **[안내]** Gemini API 일시 과부하(`{type(last_err).__name__}`)로 인해 파이썬 정량 엔진 직출 감사 리포트로 자동 전환되었습니다.\n",
        "## 1. [코어 4종목 & 지정 관찰 4종목 정밀 점검표]",
        "| 종목명 (티커) | 구분 | 현재 비중 (목표 밴드) | 현재가 | PER | PBR | 배당률(%) | 최신 공시(doc_id / 일자) | Red Flag |",
        "|---|---|---|---:|---:|---:|---:|---|---|",
    ]
    for c in payload.get("core_and_watch_8", []):
        ld = c.get("latest_disclosure") or {}
        disc_txt = f"{ld.get('title', 'N/A')} (`{ld.get('doc_id', 'N/A')}`, {ld.get('date', 'N/A')})" if ld else "N/A"
        rf_txt = "🚨 감지됨" if c.get("has_red_flag") else "정상(0건)"
        lines.append(
            f"| **{c['name']}** ({c['ticker']}) | {c['group']} | {c['weight_band']} | "
            f"{c.get('price', 'N/A')} | {c.get('per', 'N/A')} | {c.get('pbr', 'N/A')} | "
            f"{c.get('div_yield_pct', 'N/A')} | {disc_txt} | {rf_txt} |"
        )

    lines.extend([
        "\n## 2. [글로벌 10개 권역 ETF & 8개국 유망주 16선]",
        "| 권역 | 티커 | 현재가 | 1D(%) | 1M(%) | 6M(%) | PER | 배당률(%) |",
        "|---|---|---:|---:|---:|---:|---:|---:|",
    ])
    for e in payload.get("region_etfs_10", []):
        lines.append(
            f"| {e['region']} | {e['ticker']} | {e.get('price', 'N/A')} | {e.get('chg_1d_pct', 'N/A')} | "
            f"{e.get('ret_1m_pct', 'N/A')} | {e.get('ret_6m_pct', 'N/A')} | {e.get('per', 'N/A')} | {e.get('div_yield_pct', 'N/A')} |"
        )

    lines.extend([
        "\n### 국가별 30업종 대표주 중 유망주 16선 (국별 Top 2)",
        "| 국가 | 업종 | 종목명 (티커) | 현재가 | 1M(%) | PER | PBR | ROE(%) | 선정 사유 |",
        "|---|---|---|---:|---:|---:|---:|---:|---|",
    ])
    for p in payload.get("country_picks_16", []):
        lines.append(
            f"| {p['country']} | {p['sector']} | **{p['name']}** ({p['ticker']}) | {p.get('price', 'N/A')} | "
            f"{p.get('ret_1m_pct', 'N/A')} | {p.get('per', 'N/A')} | {p.get('pbr', 'N/A')} | {p.get('roe_pct', 'N/A')} | {p.get('pick_reasons', '')} |"
        )

    div_meta = payload.get("dividend_universe", {})
    lines.extend([
        "\n## 3. [배당성장주 유니버스 통합 Top 10]",
        "| 모회사 (티커) | 시장 | 현재가 | PER | PBR | ROE(%) | 보통주 배당(%) | 우선주 가산점 | 최종점수 | 구루 매칭 |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---|",
    ])
    for d in div_meta.get("top10", []):
        cm = d.get("common") or {}
        lines.append(
            f"| **{d['parent_name']}** ({d['parent_ticker']}) | {d['market']} | {cm.get('price', 'N/A')} | "
            f"{cm.get('per', 'N/A')} | {cm.get('pbr', 'N/A')} | {cm.get('roe_pct', 'N/A')} | "
            f"{cm.get('div_yield_pct', 'N/A')} | +{d.get('pref_bonus', 0)} | **{d.get('final_score', 0)}** | {', '.join(d.get('guru_matches', []))} |"
        )

    lines.append("\n## 4. [한·미 신규 레이더 포착 요약]")
    for label, key in [("한국 일간 Top 5", "kr"), ("미국 일간/주간 Top 5", "us")]:
        radar_obj = payload.get(f"new_radar_{key}", {})
        items = radar_obj.get("daily") or radar_obj.get("weekly") or []
        lines.append(f"### {label}")
        if not items:
            lines.append("- 포착된 신규 특이공시 없음 (N/A)")
        for it in items:
            ev = (it.get("events") or [{}])[0]
            m = it.get("metrics") or {}
            lines.append(
                f"- **{it['name']} ({it['ticker']})**: 현재가 {m.get('price', 'N/A')}, PER {m.get('per', 'N/A')}, "
                f"PBR {m.get('pbr', 'N/A')}, 배당 {m.get('div_yield_pct', m.get('div_yield', 'N/A'))}% | "
                f"근거: {it.get('rationale', '')} | 공시: {ev.get('title', 'N/A')} (`{ev.get('doc_id', 'N/A')}`, {ev.get('date', 'N/A')})"
            )

    return "\n".join(lines)


def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 원장에 없는 수치는 절대 추정하지 말고 'N/A'로 표기하라.
3. 섹션 1(기존 유니버스 내부 특이사항)과 섹션 4(미편입 신규 레이더) 종목이 서로 중복되지 않도록 역할을 엄격히 분리하라.
4. 모든 신규 레이더 종목은 반드시 **도출 근거(rationale)**와 **공시 레퍼런스(doc_id, 일자, 공시명/서식명)**를 빠짐없이 명시하라.

[기준 시각]: {NOW_KST} ({SESSION_LABEL})
[실시간 정제 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 4개 섹션 구조로 정밀하고 체계적인 감사 브리핑을 작성하라:
## 1. [코어 4종목 & 지정 관찰 4종목 일간·주간 정밀 점검]
- 금일(`{TODAY_STR}`) 신규 공시 및 Red Flag 긴급 점검 요약 + 8종목 정밀 점검 마크다운 표(종목명/티커, 구분, 현재 비중/목표 밴드, 현재가·PER·PBR·배당률, 최신 공시 `doc_id` 및 일자, 실행 의견).

## 2. [글로벌 10개 권역 ETF & 8개국 30업종 추세 · 국가별 유망주 16선]
- (2-1) 10개 권역 대표 ETF(EWY, SPY, EWJ, MCHI, EWT, EWH, VNM, INDA, ILF, ASEA) 비교표.
- (2-2) 8개 핵심국(KR, US, CN, JP, TW, HK, VN, IN) 30업종 강세/약세 요약표 및 30개 업종 전체 매트릭스.
- (2-3) 국가별 유망주 16선(`country_picks_16`) 정밀 비교표 및 한국 저PBR 가치주 대비 시사점.

## 3. [배당성장주 유니버스 통합 Top 10 & 주간·월간 4대 구루 추천]
- 우선주를 모회사 보통주에 통합한 상위 Top 10 표(보통주·우선주 배당률 및 스프레드, 가산점, 최종점수, 특이사항)와 주간 추천 Top 5(`weekly_guru_top5`)·월간 추천 Top 5(`monthly_guru_top5`)의 4대 구루(버핏·멍거·단융핑·리루) 추천 근거.

## 4. [한·미 미보유 신규 특이공시·이벤트 레이더 & 깐깐한 김이사 감사 총평]
- 한국(일간/주간/월간 Top 5) 및 미국(일간/주간/월간) 신규 포착 종목(현재가·PER·PBR·배당률, 도출 근거, 공시 `doc_id`·일자 명시).
- 마지막에 **[깐깐한 김이사 감사 총평]** 으로 주목해야 할 핵심 종목 vs 회피해야 할 위험 종목을 명확히 구분해 마무리하라.
"""
    last_err = None
    tried = set()

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = str(m_name).replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.add(clean_name)
            for attempt in range(1, 4):
                try:
                    resp = client.models.generate_content(
                        model=clean_name,
                        contents=prompt,
                        config=types.GenerateContentConfig(temperature=0.1),
                    )
                    if resp and getattr(resp, "text", None) and resp.text.strip():
                        print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name})")
                        return clean_name, resp.text.strip()
                except Exception as e:
                    last_err = e
                    err_str = str(e)
                    print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백 ({attempt}/3): {err_str[:180]}")
                    # 404 NOT_FOUND(종료된 모델)는 재시도 없이 즉시 다음 모델로 전환
                    if "404" in err_str or "NOT_FOUND" in err_str:
                        break
                    # 503 UNAVAILABLE / 429 RESOURCE_EXHAUSTED는 지수 백오프 + 지터 대기
                    backoff = (3.0 * (2 ** (attempt - 1))) + random.uniform(0.3, 1.5)
                    time.sleep(backoff)
        return None, None

    used_model, text = _try_models(GEMINI_MODEL_CANDIDATES)
    if text:
        return used_model, text

    # 후보 모델이 모두 실패한 경우 현재 API 키에서 사용 가능한 최신 Gemini 모델 자동 탐색
    try:
        discovered = []
        for m in client.models.list():
            m_id = getattr(m, "name", "")
            actions = getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or []
            if "gemini" in m_id.lower() and "generateContent" in actions:
                if "embedding" not in m_id.lower() and "2.5" not in m_id.lower():
                    discovered.append(m_id)
        used_model, text = _try_models(discovered[:4])
        if text:
            return used_model, text
    except Exception as e:
        last_err = e

    # 모든 Gemini 모델이 일시 과부하(503) 상태일 때도 파이프라인이 중단되지 않도록 정량 폴백 리포트 반환
    print(f"⚠️ 모든 Gemini 모델 일시 과부하 -> 정량 원장 직출 폴백 리포트로 전환합니다: {last_err}")
    return "deterministic-quant-fallback", build_deterministic_fallback_report(payload, last_err)


# ==============================================================================
# 8. HTML 메일 변환, Google Docs 동기화, 로컬 백업 및 네이버 메일 발송
# ==============================================================================
def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.6; max-width: 1020px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
        s = re.sub(r"`([^`]+)`", r"<code style='background:#f3f4f6;padding:1px 4px;border-radius:3px;'>\1</code>", s)
        return s

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append(
            '<table style="border-collapse:collapse;width:100%;margin:12px 0;font-size:13px;">'
        )
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(set(c) <= set("-: ") for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f8fafc" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f9fafb")
            html_parts.append("<tr>")
            for c in cells:
                html_parts.append(
                    f'<{tag} style="border:1px solid #d1d5db;padding:6px 8px;background:{bg};text-align:left;">'
                    f"{_inline_fmt(c)}</{tag}>"
                )
            html_parts.append("</tr>")
        html_parts.append("</table>")
        table_rows = []
        in_table = False

    for line in lines:
        stripped = line.strip()
        if stripped.startswith("|") and stripped.endswith("|"):
            in_table = True
            table_rows.append(stripped)
            continue
        if in_table:
            _flush_table()

        if stripped.startswith("### "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:18px;">{_inline_fmt(stripped[4:])}</h3>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h2 style="color:#111827;border-bottom:2px solid #2563eb;padding-bottom:4px;margin-top:24px;">{_inline_fmt(stripped[3:])}</h2>')
        elif stripped.startswith("# "):
            html_parts.append(f'<h1 style="color:#0f172a;font-size:20px;">{_inline_fmt(stripped[2:])}</h1>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<li style="margin:4px 0;">{_inline_fmt(stripped[2:])}</li>')
        elif stripped == "---":
            html_parts.append('<hr style="border:none;border-top:1px solid #e5e7eb;margin:18px 0;">')
        elif stripped:
            html_parts.append(f'<p style="margin:6px 0;">{_inline_fmt(stripped)}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)


def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON or "여기에_" in doc_id:
        return "건너뜀"
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON),
            scopes=["https://www.googleapis.com/auth/documents"],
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
        return "동기화완료"
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}")
        return f"오류({type(e).__name__})"


def save_local_artifacts(report_text, payload):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    print(f"✅ [아티팩트 백업 저장 완료] {md_path}, {json_path}")


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 시크릿이 등록되지 않았습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    msg.attach(MIMEText(markdown_to_email_html(body_text), "html", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


# ==============================================================================
# 9. 메인 실행 파이프라인 (5단계 통합 무인 실행)
# ==============================================================================
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default=os.environ.get("RUN_MODE", "full"))
    args, _ = parser.parse_known_args()

    os.makedirs(CACHE_DIR, exist_ok=True)
    os.makedirs(REPORT_DIR, exist_ok=True)

    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/5] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중 ({NOW_KST} | {SESSION_LABEL})...")
    code_to_corp = get_corp_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("⏳ [2/5] 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 30개 업종(업종+대표종목 매칭) 및 국가별 유망주 16선 선별 중...")
    sector_bundle = collect_country_sectors_and_16_picks()

    watchlist = load_dividend_watchlist()
    print(f"⏳ [3/5] 배당성장주 유니버스 v2.0 ({len(watchlist)}개 티커) 통합 Top 10 및 주간·월간 4대 구루 추천 산출 중...")
    div_bundle = build_dividend_universe_and_guru_picks(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시·기업이벤트 레이더(DART + SEC/월가 3중 엔진) 스캔 중...")
    excluded_kr = (
        set(CORE_WATCH_UNIVERSE.keys())
        | {it["ticker"] for it in watchlist if it["market"] == "KR"}
        | {it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"}
        | {tkr.split(".")[0] for _, tkr, _ in COUNTRY_SECTOR_LEADERS["KR"]}
    )
    excluded_us = (
        {it["ticker"].upper() for it in watchlist if it["market"] != "KR"}
        | {etf["ticker"].upper() for etf in REGION_ETFS}
        | {tkr.upper() for _, tkr, _ in COUNTRY_SECTOR_LEADERS["US"]}
    )
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    prompt_payload = {
        "mode": args.mode,
        "timestamp_kst": NOW_KST,
        "session_label": SESSION_LABEL,
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "country_sector_summaries": sector_bundle["country_summaries"],
        "sector_matrix_30": sector_bundle["sector_matrix_30"],
        "country_picks_16": sector_bundle["country_picks_16"],
        "dividend_universe": div_bundle,
        "new_radar_kr": kr_radar,
        "new_radar_us": us_radar,
    }

    print("🧠 [5/5] AI 버크셔 & 깐깐한 김이사 정밀 감사 리포트 생성 및 발송...")
    used_model, report_body = generate_ai_report(prompt_payload)

    final_report = (
        f"# 📊 [AI 버크셔 정밀 감사 브리핑] {SESSION_LABEL}\n"
        f"- **갱신 시각:** {NOW_KST}\n"
        f"- **적용 엔진:** `{used_model}` | **수신처:** {RECEIVER_EMAIL}\n\n"
        f"{report_body}"
    )

    update_google_doc(GOOGLE_DOC_ID, final_report)
    save_local_artifacts(final_report, prompt_payload)
    send_naver_email(
        f"[AI 버크셔 정밀감사] {NOW_DT.strftime('%m/%d %H:%M')} ({SESSION_LABEL})",
        final_report,
    )
    print("\n" + "=" * 60 + "\n" + final_report[:1200] + "\n...")


if __name__ == "__main__":
    main()
