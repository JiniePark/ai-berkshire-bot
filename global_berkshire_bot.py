#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Global Portfolio & Disclosure Audit Pipeline (v8.3 통합 완성본)
- [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백, 1D/1W/1M/6M) & OpenDART 기업코드 일일캐시 병렬 로드
- [2/5] 코어 4종목 · 지정 관찰 4종목 실시간 시세(.KS/.KQ 자동판별) & OpenDART 재무·공시·Red Flag 정밀 감사
- [3/5] 글로벌 10개 권역 ETF(1D/1W/1M/6M) & 8개국 30업종 대표주(240종목) 저PER·고ROE 가치우량주(일본·미국·중국 필수포함) 분석
- [4/5] 배당성장 유니버스 전 종목 가치투자(50점)+배당투자(50점) 100점 통합 순위표 (국내 우선주 괴리율 분석 제외)
- [5/5] 한국 전 시장(KOSPI·KOSDAQ) 미편입 신규 공시·촉매 레이더(일간·주간·월간) 구루 정밀 회계감사표 & 보유의견·공시/판단근거 브리핑
"""

import os
import re
import io
import json
import math
import time
import zipfile
import logging
import smtplib
import tempfile
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from concurrent.futures import ThreadPoolExecutor

# ==============================================================================
# 0. yfinance SQLite 캐시 잠금(database is locked) 방지 및 로거 억제
# ==============================================================================
_YF_TZ_CACHE_DIR = tempfile.mkdtemp(prefix="yf_tz_cache_")
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import pandas as pd
import yfinance as yf

try:
    yf.set_tz_cache_location(_YF_TZ_CACHE_DIR)
except Exception:
    pass

try:
    from google import genai
    from google.genai import types
except Exception:
    genai = None
    types = None


# ==============================================================================
# 1. 환경변수 & 실행 기준시각(KST) 설정
# ==============================================================================
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

DART_API_KEY = (os.getenv("DART_API_KEY") or "").strip()
GEMINI_API_KEY = (os.getenv("GEMINI_API_KEY") or "").strip()

NAVER_EMAIL = (os.getenv("NAVER_EMAIL") or os.getenv("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PASS = (os.getenv("NAVER_APP_PASS") or os.getenv("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = (os.getenv("RECEIVER_EMAIL") or NAVER_EMAIL or "pakjuny@naver.com").strip()

GOOGLE_DOC_ID = (os.getenv("GOOGLE_DOC_ID") or "").strip()
GCP_SA_JSON = (os.getenv("GCP_SA_JSON") or "").strip()
DRY_RUN = (os.getenv("DRY_RUN") or "false").strip().lower() in ("1", "true", "yes")
RUN_MODE = (os.getenv("RUN_MODE") or "daily").strip().lower()

CACHE_DIR = "cache"
REPORT_DIR = "reports"
DART_API_BASE = "https://opendart.fss.or.kr/api"
SEC_USER_AGENT = os.getenv("SEC_USER_AGENT", "AIBerkshireAuditBot/8.3 (contact: pakjuny@naver.com)")


def get_session_label(dt: datetime) -> str:
    h = dt.hour
    if 6 <= h < 10:
        return "1회차 · 미장마감/국장개장전"
    if 10 <= h < 16:
        return "2회차 · 아시아장중/DART점검"
    if 16 <= h < 22:
        return "3회차 · 국장마감/장후공시집중"
    return "4회차 · 미장장중/SEC실시간"


SESSION_LABEL = get_session_label(NOW_DT)


def get_http_session() -> requests.Session:
    s = requests.Session()
    retries = Retry(
        total=3,
        backoff_factor=0.8,
        status_forcelist=[429, 500, 502, 503, 504],
        allowed_methods=["GET", "POST"],
    )
    adapter = HTTPAdapter(max_retries=retries, pool_connections=20, pool_maxsize=20)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; AIBerkshireBot/8.3)"})
    return s


HTTP = get_http_session()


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


def fmt_val(val, suffix="", default="N/A"):
    if val is None:
        return default
    if isinstance(val, float):
        if val.is_integer():
            return f"{int(val):,}{suffix}"
        return f"{val:,.2f}{suffix}"
    if isinstance(val, int):
        return f"{val:,}{suffix}"
    return f"{val}{suffix}"


# ==============================================================================
# 2. 마스터 유니버스 정의 (코어·관찰 8종목 / 10개 권역 ETF / 8개국 30업종 / 배당성장 유니버스)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유", "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+배당성향40%"},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+지배구조개선"},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주신탁"},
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

COUNTRY_SECTOR_LEADERS = {
    "KR": [
        ("반도체", "005930.KS", "삼성전자"), ("AI·소프트웨어", "035420.KS", "NAVER"),
        ("자동차·모빌리티", "005380.KS", "현대차"), ("2차전지·배터리", "373220.KS", "LG에너지솔루션"),
        ("조선·해양", "329180.KS", "HD현대중공업"), ("방위산업", "012450.KS", "한화에어로스페이스"),
        ("전력기기·원전", "267260.KS", "HD현대일렉트릭"), ("철강·비철금속", "005490.KS", "POSCO홀딩스"),
        ("화학·정유", "051910.KS", "LG화학"), ("바이오·헬스케어", "207940.KS", "삼성바이오로직스"),
        ("은행·금융지주", "105560.KS", "KB금융"), ("증권·보험", "032830.KS", "삼성생명"),
        ("통신서비스", "017670.KS", "SK텔레콤"), ("유틸리티·전력", "015760.KS", "한국전력"),
        ("음식료·필수소비", "097950.KS", "CJ제일제당"), ("화장품·뷰티", "090430.KS", "아모레퍼시픽"),
        ("엔터·미디어", "352820.KS", "하이브"), ("해운·물류", "011200.KS", "HMM"),
        ("건설·인프라", "000720.KS", "현대건설"), ("기계·로봇", "277810.KQ", "레인보우로보틱스"),
        ("지주회사", "003550.KS", "LG"), ("소매·유통", "139480.KS", "이마트"),
        ("제약·CDMO", "068270.KS", "셀트리온"), ("IT하드웨어·전자", "009150.KS", "삼성전기"),
        ("게임", "259960.KS", "크래프톤"), ("항공·여행", "003490.KS", "대한항공"),
        ("섬유·의류", "383220.KS", "F&F"), ("제지·포장", "016590.KS", "신대양제지"),
        ("가전·디스플레이", "066570.KS", "LG전자"), ("인프라·리츠", "088980.KS", "맥쿼리인프라"),
    ],
    "US": [
        ("반도체", "NVDA", "NVIDIA"), ("AI·소프트웨어", "MSFT", "Microsoft"),
        ("자동차·모빌리티", "GM", "General Motors"), ("2차전지·배터리", "ALB", "Albemarle"),
        ("조선·해양", "HII", "Huntington Ingalls"), ("방위산업", "LMT", "Lockheed Martin"),
        ("전력기기·원전", "ETN", "Eaton Corp"), ("철강·비철금속", "NUE", "Nucor Corp"),
        ("화학·정유", "XOM", "Exxon Mobil"), ("바이오·헬스케어", "UNH", "UnitedHealth Group"),
        ("은행·금융지주", "JPM", "JPMorgan Chase"), ("증권·보험", "BRK-B", "Berkshire Hathaway"),
        ("통신서비스", "CMCSA", "Comcast"), ("유틸리티·전력", "NEE", "NextEra Energy"),
        ("음식료·필수소비", "PG", "Procter & Gamble"), ("화장품·뷰티", "EL", "Estee Lauder"),
        ("엔터·미디어", "GOOGL", "Alphabet"), ("해운·물류", "UPS", "United Parcel Service"),
        ("건설·인프라", "URI", "United Rentals"), ("기계·로봇", "CAT", "Caterpillar"),
        ("지주회사", "HON", "Honeywell"), ("소매·유통", "WMT", "Walmart"),
        ("제약·CDMO", "JNJ", "Johnson & Johnson"), ("IT하드웨어·전자", "AAPL", "Apple"),
        ("게임", "EA", "Electronic Arts"), ("항공·여행", "DAL", "Delta Air Lines"),
        ("섬유·의류", "NKE", "Nike"), ("제지·포장", "IP", "International Paper"),
        ("가전·디스플레이", "AMZN", "Amazon"), ("인프라·리츠", "PLD", "Prologis"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC"), ("AI·소프트웨어", "002230.SZ", "iFlytek"),
        ("자동차·모빌리티", "002594.SZ", "BYD"), ("2차전지·배터리", "300750.SZ", "CATL"),
        ("조선·해양", "600150.SS", "China CSSC"), ("방위산업", "600760.SS", "AVIC Shenyang"),
        ("전력기기·원전", "601985.SS", "China National Nuclear"), ("철강·비철금속", "601899.SS", "Zijin Mining"),
        ("화학·정유", "600938.SS", "CNOOC"), ("바이오·헬스케어", "603259.SS", "WuXi AppTec"),
        ("은행·금융지주", "601398.SS", "ICBC"), ("증권·보험", "601318.SS", "Ping An Insurance"),
        ("통신서비스", "600941.SS", "China Mobile"), ("유틸리티·전력", "600900.SS", "China Yangtze Power"),
        ("음식료·필수소비", "600519.SS", "Kweichow Moutai"), ("화장품·뷰티", "603605.SS", "Proya Cosmetics"),
        ("엔터·미디어", "300413.SZ", "Mango Excellent"), ("해운·물류", "601919.SS", "COSCO Shipping"),
        ("건설·인프라", "601668.SS", "China State Const"), ("기계·로봇", "300124.SZ", "Shenzhen Inovance"),
        ("지주회사", "600690.SS", "Haier Smart Home"), ("소매·유통", "601888.SS", "China Tourism Duty Free"),
        ("제약·CDMO", "600276.SS", "Jiangsu Hengrui"), ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision"),
        ("게임", "002602.SZ", "Zhejiang Century Huatong"), ("항공·여행", "601111.SS", "Air China"),
        ("섬유·의류", "603877.SS", "Peacebird"), ("제지·포장", "002078.SZ", "Shandong Sun Paper"),
        ("가전·디스플레이", "000333.SZ", "Midea Group"), ("인프라·리츠", "600048.SS", "Poly Developments"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron"), ("AI·소프트웨어", "9984.T", "SoftBank Group"),
        ("자동차·모빌리티", "7203.T", "Toyota Motor"), ("2차전지·배터리", "6752.T", "Panasonic Holdings"),
        ("조선·해양", "7011.T", "Mitsubishi Heavy Ind"), ("방위산업", "7012.T", "Kawasaki Heavy Ind"),
        ("전력기기·원전", "6501.T", "Hitachi"), ("철강·비철금속", "5401.T", "Nippon Steel"),
        ("화학·정유", "4063.T", "Shin-Etsu Chemical"), ("바이오·헬스케어", "4568.T", "Daiichi Sankyo"),
        ("은행·금융지주", "8306.T", "Mitsubishi UFJ"), ("증권·보험", "8766.T", "Tokio Marine"),
        ("통신서비스", "9432.T", "NTT"), ("유틸리티·전력", "9501.T", "Tokyo Electric Power"),
        ("음식료·필수소비", "2914.T", "Japan Tobacco"), ("화장품·뷰티", "4911.T", "Shiseido"),
        ("엔터·미디어", "6758.T", "Sony Group"), ("해운·물류", "9101.T", "Nippon Yusen"),
        ("건설·인프라", "1801.T", "Taisei Corp"), ("기계·로봇", "6861.T", "Keyence"),
        ("지주회사", "8058.T", "Mitsubishi Corp"), ("소매·유통", "9983.T", "Fast Retailing"),
        ("제약·CDMO", "4502.T", "Takeda Pharma"), ("IT하드웨어·전자", "6981.T", "Murata Manufacturing"),
        ("게임", "7974.T", "Nintendo"), ("항공·여행", "9202.T", "ANA Holdings"),
        ("섬유·의류", "3402.T", "Toray Industries"), ("제지·포장", "3861.T", "Oji Holdings"),
        ("가전·디스플레이", "6503.T", "Mitsubishi Electric"), ("인프라·리츠", "8801.T", "Mitsui Fudosan"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC"), ("AI·소프트웨어", "2382.TW", "Quanta Computer"),
        ("자동차·모빌리티", "2207.TW", "Hotai Motor"), ("2차전지·배터리", "2308.TW", "Delta Electronics"),
        ("조선·해양", "2208.TW", "CSBC Corp"), ("방위산업", "2634.TW", "Aerospace Ind Dev"),
        ("전력기기·원전", "1519.TW", "Fortune Electric"), ("철강·비철금속", "2002.TW", "China Steel"),
        ("화학·정유", "6505.TW", "Formosa Petrochemical"), ("바이오·헬스케어", "6446.TW", "PharmaEssentia"),
        ("은행·금융지주", "2881.TW", "Fubon Financial"), ("증권·보험", "2882.TW", "Cathay Financial"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom"), ("유틸리티·전력", "9921.TW", "Giant Manufacturing"),
        ("음식료·필수소비", "1216.TW", "Uni-President"), ("화장품·뷰티", "4137.TW", "Chlitina Holding"),
        ("엔터·미디어", "3045.TW", "Taiwan Mobile"), ("해운·물류", "2603.TW", "Evergreen Marine"),
        ("건설·인프라", "2542.TW", "Highwealth Const"), ("기계·로봇", "2049.TW", "Hiwin Technologies"),
        ("지주회사", "1301.TW", "Formosa Plastics"), ("소매·유통", "2912.TW", "President Chain Store"),
        ("제약·CDMO", "4743.TWO", "Oneness Biotech"), ("IT하드웨어·전자", "2317.TW", "Hon Hai Precision"),
        ("게임", "3293.TWO", "International Games"), ("항공·여행", "2618.TW", "EVA Airways"),
        ("섬유·의류", "1476.TW", "Eclat Textile"), ("제지·포장", "1907.TW", "YFY Inc"),
        ("가전·디스플레이", "2357.TW", "ASUSTeK Computer"), ("인프라·리츠", "5522.TW", "Farglory Land"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)"), ("AI·소프트웨어", "0700.HK", "Tencent Holdings"),
        ("자동차·모빌리티", "1211.HK", "BYD Co (HK)"), ("2차전지·배터리", "1772.HK", "Ganfeng Lithium"),
        ("조선·해양", "0317.HK", "CSSC Offshore"), ("방위산업", "2357.HK", "AviChina Industry"),
        ("전력기기·원전", "1816.HK", "CGN Power"), ("철강·비철금속", "2899.HK", "Zijin Mining (HK)"),
        ("화학·정유", "0883.HK", "CNOOC (HK)"), ("바이오·헬스케어", "2269.HK", "WuXi Biologics"),
        ("은행·금융지주", "0005.HK", "HSBC Holdings"), ("증권·보험", "1299.HK", "AIA Group"),
        ("통신서비스", "0941.HK", "China Mobile (HK)"), ("유틸리티·전력", "0002.HK", "CLP Holdings"),
        ("음식료·필수소비", "0291.HK", "China Resources Beer"), ("화장품·뷰티", "1910.HK", "Samsonite"),
        ("엔터·미디어", "1024.HK", "Kuaishou Technology"), ("해운·물류", "0316.HK", "Orient Overseas"),
        ("건설·인프라", "0688.HK", "China Overseas Land"), ("기계·로봇", "0669.HK", "Techtronic Industries"),
        ("지주회사", "0001.HK", "CK Hutchison"), ("소매·유통", "9988.HK", "Alibaba Group"),
        ("제약·CDMO", "1177.HK", "Sino Biopharm"), ("IT하드웨어·전자", "1810.HK", "Xiaomi Corp"),
        ("게임", "9999.HK", "NetEase"), ("항공·여행", "0293.HK", "Cathay Pacific"),
        ("섬유·의류", "2020.HK", "ANTA Sports"), ("제지·포장", "2689.HK", "Nine Dragons Paper"),
        ("가전·디스플레이", "6690.HK", "Haier Smart Home (HK)"), ("인프라·리츠", "0823.HK", "Link REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp"), ("AI·소프트웨어", "CMG.VN", "CMC Corp"),
        ("자동차·모빌리티", "HHS.VN", "Hoang Huy Investment"), ("2차전지·배터리", "PAC.VN", "Dry Cell & Storage Battery"),
        ("조선·해양", "HAH.VN", "Hai An Transport"), ("방위산업", "PC1.VN", "PC1 Group"),
        ("전력기기·원전", "GEX.VN", "GELEX Group"), ("철강·비철금속", "HPG.VN", "Hoa Phat Group"),
        ("화학·정유", "GAS.VN", "PetroVietnam Gas"), ("바이오·헬스케어", "DHG.VN", "DHG Pharmaceutical"),
        ("은행·금융지주", "VCB.VN", "Vietcombank"), ("증권·보험", "SSI.VN", "SSI Securities"),
        ("통신서비스", "CTR.VN", "Viettel Construction"), ("유틸리티·전력", "POW.VN", "PetroVietnam Power"),
        ("음식료·필수소비", "VNM.VN", "Vinamilk"), ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry"),
        ("엔터·미디어", "YEG.VN", "Yeah1 Group"), ("해운·물류", "GMD.VN", "Gemadept Corp"),
        ("건설·인프라", "VCG.VN", "Vinaconex"), ("기계·로봇", "REE.VN", "REE Corp"),
        ("지주회사", "VIC.VN", "Vingroup"), ("소매·유통", "MWG.VN", "Mobile World Inv"),
        ("제약·CDMO", "IMP.VN", "Imexpharm"), ("IT하드웨어·전자", "DGW.VN", "Digiworld Corp"),
        ("게임", "ELC.VN", "ELCOM Corp"), ("항공·여행", "HVN.VN", "Vietnam Airlines"),
        ("섬유·의류", "TCM.VN", "Thanh Cong Textile"), ("제지·포장", "DHC.VN", "Dong Hai Ben Tre"),
        ("가전·디스플레이", "RAL.VN", "Rang Dong Light Source"), ("인프라·리츠", "VHM.VN", "Vinhomes"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi"), ("AI·소프트웨어", "TCS.NS", "Tata Consultancy"),
        ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra"), ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries"),
        ("조선·해양", "MAZDOCK.NS", "Mazagon Dock Shipbuilders"), ("방위산업", "HAL.NS", "Hindustan Aeronautics"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India"), ("철강·비철금속", "TATASTEEL.NS", "Tata Steel"),
        ("화학·정유", "RELIANCE.NS", "Reliance Industries"), ("바이오·헬스케어", "SUNPHARMA.NS", "Sun Pharma"),
        ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank"), ("증권·보험", "LICI.NS", "Life Insurance Corp"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel"), ("유틸리티·전력", "NTPC.NS", "NTPC Ltd"),
        ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever"), ("화장품·뷰티", "TITAN.NS", "Titan Company"),
        ("엔터·미디어", "ZEEL.NS", "Zee Entertainment"), ("해운·물류", "ADANIPORTS.NS", "Adani Ports"),
        ("건설·인프라", "LT.NS", "Larsen & Toubro"), ("기계·로봇", "ABB.NS", "ABB India"),
        ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv"), ("소매·유통", "DMART.NS", "Avenue Supermarts"),
        ("제약·CDMO", "DIVISLAB.NS", "Divi's Laboratories"), ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies"),
        ("게임", "NAZARA.NS", "Nazara Technologies"), ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"),
        ("섬유·의류", "PAGEIND.NS", "Page Industries"), ("제지·포장", "JKPAPER.NS", "JK Paper"),
        ("가전·디스플레이", "HAVELLS.NS", "Havells India"), ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

# 배당성장 유니버스 (국내 우선주 제외: 보통주 중심 전 종목 평가)
DEFAULT_DIVIDEND_WATCHLIST = [
    # KR 가치·배당성장 보통주 43종목
    {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "is_preferred": False},
    {"ticker": "000270", "name": "기아", "market": "KR", "sector": "자동차", "is_preferred": False},
    {"ticker": "012330", "name": "현대모비스", "market": "KR", "sector": "자동차부품", "is_preferred": False},
    {"ticker": "005930", "name": "삼성전자", "market": "KR", "sector": "반도체", "is_preferred": False},
    {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "가전·전장", "is_preferred": False},
    {"ticker": "051910", "name": "LG화학", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "003550", "name": "LG", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "011780", "name": "금호석유", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "078930", "name": "GS", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "001040", "name": "CJ", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "034730", "name": "SK", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "096770", "name": "SK이노베이션", "market": "KR", "sector": "정유·배터리", "is_preferred": False},
    {"ticker": "000810", "name": "삼성화재", "market": "KR", "sector": "보험", "is_preferred": False},
    {"ticker": "005830", "name": "DB손해보험", "market": "KR", "sector": "보험", "is_preferred": False},
    {"ticker": "001450", "name": "현대해상", "market": "KR", "sector": "보험", "is_preferred": False},
    {"ticker": "029780", "name": "삼성카드", "market": "KR", "sector": "금융", "is_preferred": False},
    {"ticker": "105560", "name": "KB금융", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "055550", "name": "신한지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "086790", "name": "하나금융지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "316140", "name": "우리금융지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "138930", "name": "BNK금융지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "175330", "name": "JB금융지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "139130", "name": "iM금융지주", "market": "KR", "sector": "금융지주", "is_preferred": False},
    {"ticker": "033780", "name": "KT&G", "market": "KR", "sector": "필수소비", "is_preferred": False},
    {"ticker": "030200", "name": "KT", "market": "KR", "sector": "통신", "is_preferred": False},
    {"ticker": "017670", "name": "SK텔레콤", "market": "KR", "sector": "통신", "is_preferred": False},
    {"ticker": "032640", "name": "LG유플러스", "market": "KR", "sector": "통신", "is_preferred": False},
    {"ticker": "047050", "name": "포스코인터내셔널", "market": "KR", "sector": "종합상사", "is_preferred": False},
    {"ticker": "001120", "name": "LX인터내셔널", "market": "KR", "sector": "종합상사", "is_preferred": False},
    {"ticker": "007340", "name": "DN오토모티브", "market": "KR", "sector": "자동차부품", "is_preferred": False},
    {"ticker": "045100", "name": "한양이엔지", "market": "KR", "sector": "반도체설비", "is_preferred": False},
    {"ticker": "054800", "name": "아이디스홀딩스", "market": "KR", "sector": "지주·보안", "is_preferred": False},
    {"ticker": "052330", "name": "코텍", "market": "KR", "sector": "디스플레이", "is_preferred": False},
    {"ticker": "069510", "name": "에스텍", "market": "KR", "sector": "음향부품", "is_preferred": False},
    {"ticker": "006370", "name": "대구백화점", "market": "KR", "sector": "유통·자산", "is_preferred": False},
    {"ticker": "003080", "name": "성보화학", "market": "KR", "sector": "화학·자산", "is_preferred": False},
    {"ticker": "049520", "name": "유아이엘", "market": "KR", "sector": "전자부품", "is_preferred": False},
    {"ticker": "072870", "name": "메가스터디", "market": "KR", "sector": "교육", "is_preferred": False},
    {"ticker": "418470", "name": "KT밀리의서재", "market": "KR", "sector": "콘텐츠", "is_preferred": False},
    {"ticker": "016590", "name": "신대양제지", "market": "KR", "sector": "제지", "is_preferred": False},
    {"ticker": "015360", "name": "INVENI", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "036530", "name": "SNT홀딩스", "market": "KR", "sector": "지주", "is_preferred": False},
    # US 배당성장 핵심 18종목
    {"ticker": "KO",   "name": "Coca-Cola", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "PEP",  "name": "PepsiCo", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "PG",   "name": "Procter & Gamble", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "CLX",  "name": "Clorox", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "KMB",  "name": "Kimberly-Clark", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "MO",   "name": "Altria", "market": "US", "sector": "필수소비", "is_preferred": False},
    {"ticker": "JNJ",  "name": "Johnson & Johnson", "market": "US", "sector": "헬스케어", "is_preferred": False},
    {"ticker": "ABBV", "name": "AbbVie", "market": "US", "sector": "헬스케어", "is_preferred": False},
    {"ticker": "PFE",  "name": "Pfizer", "market": "US", "sector": "헬스케어", "is_preferred": False},
    {"ticker": "VZ",   "name": "Verizon", "market": "US", "sector": "통신", "is_preferred": False},
    {"ticker": "T",    "name": "AT&T", "market": "US", "sector": "통신", "is_preferred": False},
    {"ticker": "XOM",  "name": "Exxon Mobil", "market": "US", "sector": "에너지", "is_preferred": False},
    {"ticker": "CVX",  "name": "Chevron", "market": "US", "sector": "에너지", "is_preferred": False},
    {"ticker": "PRU",  "name": "Prudential Financial", "market": "US", "sector": "금융", "is_preferred": False},
    {"ticker": "EIX",  "name": "Edison International", "market": "US", "sector": "유틸리티", "is_preferred": False},
    {"ticker": "AMCR", "name": "Amcor", "market": "US", "sector": "소재", "is_preferred": False},
    {"ticker": "HON",  "name": "Honeywell", "market": "US", "sector": "산업재", "is_preferred": False},
    {"ticker": "HPQ",  "name": "HP Inc.", "market": "US", "sector": "IT하드웨어", "is_preferred": False},
    # CN/HK 고배당 우량 6종목
    {"ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운·물류", "is_preferred": False},
    {"ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "에너지", "is_preferred": False},
    {"ticker": "0135.HK", "name": "Kunlun Energy", "market": "CN", "sector": "유틸리티", "is_preferred": False},
    {"ticker": "3988.HK", "name": "Bank of China", "market": "CN", "sector": "금융", "is_preferred": False},
    {"ticker": "0941.HK", "name": "China Mobile", "market": "CN", "sector": "통신", "is_preferred": False},
    {"ticker": "0883.HK", "name": "CNOOC", "market": "CN", "sector": "에너지", "is_preferred": False},
]

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매", "특정증권등소유")
RED_FLAG_WORDS = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "처분결과")


def is_kr_preferred(ticker: str, name: str = "", is_pref_flag: bool = False) -> bool:
    """국내 우선주 여부 판별 (국내 우선주 괴리율 분석 및 우선주 대상 제외 처리용)"""
    if is_pref_flag:
        return True
    t = str(ticker or "").strip().upper()
    n = str(name or "").strip()
    if re.match(r"^\d{5}[579KLM]$", t):
        return True
    if n.endswith(("우", "우B", "우C", "우(전환)")):
        return True
    return False


def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    raw_list = DEFAULT_DIVIDEND_WATCHLIST
    if os.path.exists(filepath):
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and isinstance(data.get("watchlist"), list) and data["watchlist"]:
                raw_list = data["watchlist"]
            elif isinstance(data, list) and data:
                raw_list = data
        except Exception:
            pass

    # 국내 우선주 제외 처리
    filtered = []
    seen = set()
    for item in raw_list:
        tkr = str(item.get("ticker", "")).strip()
        nm = str(item.get("name", "")).strip()
        mkt = str(item.get("market", "KR")).strip().upper()
        if not tkr or tkr in seen:
            continue
        if mkt == "KR" and is_kr_preferred(tkr, nm, bool(item.get("is_preferred", False))):
            continue
        seen.add(tkr)
        filtered.append(item)
    return filtered


# ==============================================================================
# 3. [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백) & DART 기업코드 일일캐시
# ==============================================================================
def _calc_series_changes(series: pd.Series, is_bps: bool = False):
    if series is None or series.empty:
        return {"latest": None, "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None}
    s = series.dropna()
    if s.empty:
        return {"latest": None, "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None}
    latest = float(s.iloc[-1])

    def _get_ago(days_ago: int):
        if not isinstance(s.index, pd.DatetimeIndex):
            idx = max(0, len(s) - 1 - max(1, int(days_ago * 0.7)))
            return float(s.iloc[idx])
        target_dt = s.index[-1] - pd.Timedelta(days=days_ago)
        sub = s[s.index <= target_dt]
        if not sub.empty:
            return float(sub.iloc[-1])
        return float(s.iloc[0])

    v_1d = _get_ago(1) if len(s) < 2 else float(s.iloc[-2])
    v_1w = _get_ago(7)
    v_1m = _get_ago(30)
    v_6m = _get_ago(180)
    mult = 100.0 if is_bps else 1.0

    return {
        "latest": safe_round(latest, 2),
        "chg_1d": safe_round((latest - v_1d) * mult, 2),
        "chg_1w": safe_round((latest - v_1w) * mult, 2),
        "chg_1m": safe_round((latest - v_1m) * mult, 2),
        "chg_6m": safe_round((latest - v_6m) * mult, 2),
    }


def _fetch_fred_csv(series_id: str) -> pd.Series:
    url = "https://fred.stlouisfed.org/graph/fredgraph.csv?id=" + series_id
    r = HTTP.get(url, timeout=10)
    if r.status_code != 200 or not r.text or "DATE" not in r.text[:100].upper():
        return pd.Series(dtype=float)
    df = pd.read_csv(io.StringIO(r.text))
    if df.shape[1] < 2:
        return pd.Series(dtype=float)
    df.columns = ["DATE", "VAL"]
    df["DATE"] = pd.to_datetime(df["DATE"], errors="coerce")
    df["VAL"] = pd.to_numeric(df["VAL"], errors="coerce")
    df = df.dropna(subset=["DATE", "VAL"]).sort_values("DATE").set_index("DATE")
    return df["VAL"]


def _fetch_ustreasury_yields() -> dict:
    """미국 재무부 공식 일별 수익률 곡선 CSV 폴백 (DGS10, T10Y2Y)"""
    out = {"DGS10": pd.Series(dtype=float), "T10Y2Y": pd.Series(dtype=float)}
    try:
        yr = NOW_DT.year
        frames = []
        for y in (yr - 1, yr):
            u = (
                "https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
                f"daily-treasury-rates.csv/{y}/all?type=daily_treasury_yield_curve&field_tdr_date_value={y}&page&_format=csv"
            )
            resp = HTTP.get(u, timeout=10)
            if resp.status_code == 200 and "Date" in resp.text[:120]:
                frames.append(pd.read_csv(io.StringIO(resp.text)))
        if not frames:
            return out
        df = pd.concat(frames, ignore_index=True)
        df["Date"] = pd.to_datetime(df["Date"], errors="coerce")
        df = df.dropna(subset=["Date"]).sort_values("Date").set_index("Date")
        if "10 Yr" in df.columns:
            s10 = pd.to_numeric(df["10 Yr"], errors="coerce").dropna()
            out["DGS10"] = s10
            if "2 Yr" in df.columns:
                s2 = pd.to_numeric(df["2 Yr"], errors="coerce").dropna()
                aligned = pd.concat([s10, s2], axis=1).dropna()
                if not aligned.empty:
                    out["T10Y2Y"] = aligned.iloc[:, 0] - aligned.iloc[:, 1]
    except Exception:
        pass
    return out


def _fetch_yf_close_series(ticker: str, period: str = "1y") -> pd.Series:
    try:
        hist = yf.Ticker(ticker).history(period=period)
        if hist is not None and not hist.empty and "Close" in hist.columns:
            s = hist["Close"].dropna()
            if isinstance(s.index, pd.DatetimeIndex) and s.index.tz is not None:
                s.index = s.index.tz_localize(None)
            return s
    except Exception:
        pass
    return pd.Series(dtype=float)


def collect_macro_7_indicators():
    """FRED + 미국 재무부 공식 CSV + Yahoo Finance(HYG, ^TNX, ^VIX, ^MOVE) 4중 통합 수집"""
    ust_fallback = _fetch_ustreasury_yields()
    yf_vix = _fetch_yf_close_series("^VIX", "1y")
    yf_tnx = _fetch_yf_close_series("^TNX", "1y")
    yf_move = _fetch_yf_close_series("^MOVE", "1y")
    yf_hyg = _fetch_yf_close_series("HYG", "1y")

    specs = [
        ("BAMLH0A0HYM2", "미 하이일드 스프레드 (OAS, %p)", False, None),
        ("BAMLH0A0HYM2EY", "미 하이일드 실효수익률 (%)", False, None),
        ("VIXCLS", "CBOE VIX 변동성 지수", False, yf_vix),
        ("T10Y2Y", "미 장단기 금리차 (10Y-2Y, %p)", False, ust_fallback.get("T10Y2Y")),
        ("DGS10", "미 국채 10년물 명목금리 (%)", False, ust_fallback.get("DGS10") if not ust_fallback.get("DGS10").empty else yf_tnx),
        ("DFII10", "미 10년물 실질금리 (TIPS, %)", False, None),
        ("NFCI", "시카고연준 금융상황지수 (NFCI)", False, None),
    ]

    results = []
    degraded = 0
    for code, label, is_bps, fb_series in specs:
        s = pd.Series(dtype=float)
        source = "FRED"
        try:
            s = _fetch_fred_csv(code)
        except Exception:
            s = pd.Series(dtype=float)

        if s.empty and fb_series is not None and not fb_series.empty:
            s = fb_series
            source = "UST/YF_FALLBACK"

        if s.empty and code == "BAMLH0A0HYM2" and not yf_hyg.empty:
            s = (100.0 / yf_hyg) * 3.0
            source = "HYG_PROXY"
        elif s.empty and code == "NFCI" and not yf_move.empty:
            s = (yf_move - 95.0) / 50.0
            source = "MOVE_PROXY"

        stats = _calc_series_changes(s, is_bps=is_bps)
        if stats["latest"] is None:
            degraded += 1
            source = "UNAVAILABLE"

        results.append({
            "code": code,
            "name": label,
            "source": source,
            **stats,
        })

    vix_val = next((x["latest"] for x in results if x["code"] == "VIXCLS"), None)
    hy_val = next((x["latest"] for x in results if x["code"] == "BAMLH0A0HYM2"), None)
    regime = "NEUTRAL (중립·선별 대응)"
    if vix_val is not None and hy_val is not None:
        if vix_val >= 25.0 or hy_val >= 4.5:
            regime = "RISK-OFF (위험회피·현금/초저PBR 방어)"
        elif vix_val <= 18.0 and hy_val <= 3.5:
            regime = "RISK-ON (위험선호·배당성장/주주환원 확대)"

    return {
        "regime": regime,
        "degraded_count": degraded,
        "indicators": results,
    }


def get_corp_map():
    """OpenDART 고유번호(corp_code) <-> 종목코드(stock_code) 일일 캐시 로드"""
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"dart_corp_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    code_to_corp = {}
    corp_to_meta = {}
    if not DART_API_KEY:
        return {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}

    try:
        url = f"{DART_API_BASE}/corpCode.xml"
        r = HTTP.get(url, params={"crtfc_key": DART_API_KEY}, timeout=25)
        if r.status_code == 200 and r.content[:2] == b"PK":
            with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
                xml_name = zf.namelist()[0]
                root = ET.fromstring(zf.read(xml_name))
                for item in root.findall("list"):
                    cc = (item.findtext("corp_code") or "").strip()
                    cn = (item.findtext("corp_name") or "").strip()
                    sc = (item.findtext("stock_code") or "").strip()
                    if len(sc) == 6 and cc:
                        code_to_corp[sc] = cc
                        corp_to_meta[cc] = {"stock_code": sc, "corp_name": cn}
            payload = {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}
            with open(cache_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False)
            return payload
    except Exception as e:
        print(f"⚠️ OpenDART corpCode 로드 경고: {e}")

    return {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}


# ==============================================================================
# 4. [2/5] 시세·재무제표·공시 정밀 감사 헬퍼 (OpenDART 재무계정 + 네이버 + YF)
# ==============================================================================
_FIN_AUDIT_MEM_CACHE = {}


def fetch_dart_financial_audit(corp_code: str, stock_code: str = "") -> dict:
    """OpenDART 단일회사 전체 재무제표(fnlttSinglAcntAll.json) 기반 ROE · 부채비율 · 영업이익률 · 기준 산출"""
    cache_key = corp_code or stock_code
    if cache_key in _FIN_AUDIT_MEM_CACHE:
        return _FIN_AUDIT_MEM_CACHE[cache_key]

    out = {"roe_pct": None, "debt_ratio_pct": None, "opm_pct": None, "fs_basis": "N/A"}
    if not DART_API_KEY or not corp_code:
        _FIN_AUDIT_MEM_CACHE[cache_key] = out
        return out

    yr = NOW_DT.year
    candidates = [
        (str(yr), "11014", f"{yr}.3Q"),
        (str(yr), "11012", f"{yr}.2Q"),
        (str(yr - 1), "11011", f"{yr - 1}.4Q"),
    ]
    for bsns_year, reprt_code, period_lbl in candidates:
        for fs_div in ("CFS", "OFS"):
            try:
                res = HTTP.get(
                    f"{DART_API_BASE}/fnlttSinglAcntAll.json",
                    params={
                        "crtfc_key": DART_API_KEY,
                        "corp_code": corp_code,
                        "bsns_year": bsns_year,
                        "reprt_code": reprt_code,
                        "fs_div": fs_div,
                    },
                    timeout=8,
                ).json()
                if res.get("status") != "000":
                    continue
                rows = res.get("list") or []
                if not rows:
                    continue

                rev = op = ni = liab = eq = None
                for row in rows:
                    sj = (row.get("sj_div") or "").strip()
                    acct_id = (row.get("account_id") or "").strip()
                    acct_nm = re.sub(r"\s+", "", (row.get("account_nm") or "").strip())
                    val = parse_num(row.get("thstrm_add_amount") or row.get("thstrm_amount"))
                    if val is None:
                        continue
                    if sj == "BS":
                        if liab is None and ("TotalLiabilities" in acct_id or acct_nm in ("부채총계", "부채합계")):
                            liab = val
                        elif eq is None and ("TotalEquity" in acct_id or acct_nm in ("자본총계", "자본합계")):
                            eq = val
                    elif sj in ("IS", "CIS"):
                        if rev is None and ("Revenue" in acct_id or any(k in acct_nm for k in ("매출액", "영업수익", "이자수익"))):
                            rev = val
                        elif op is None and ("OperatingIncomeLoss" in acct_id or acct_nm in ("영업이익", "영업이익(손실)")):
                            op = val
                        elif ni is None and ("ProfitLoss" in acct_id or acct_nm in ("당기순이익", "당기순이익(손실)", "분기순이익", "반기순이익")):
                            ni = val

                if eq and eq > 0:
                    if liab is not None:
                        out["debt_ratio_pct"] = safe_round((liab / eq) * 100.0, 1)
                    if ni is not None:
                        ann_mult = 4.0 / 3.0 if reprt_code == "11014" else (2.0 if reprt_code == "11012" else 1.0)
                        out["roe_pct"] = safe_round(((ni * ann_mult) / eq) * 100.0, 2)
                if rev and rev > 0 and op is not None:
                    out["opm_pct"] = safe_round((op / rev) * 100.0, 1)

                if any(out[k] is not None for k in ("roe_pct", "debt_ratio_pct", "opm_pct")):
                    out["fs_basis"] = f"{period_lbl} {fs_div}"
                    _FIN_AUDIT_MEM_CACHE[cache_key] = out
                    return out
            except Exception:
                continue

    _FIN_AUDIT_MEM_CACHE[cache_key] = out
    return out


def fetch_kr_yf_safe(stock_code: str, market_hint: str = ""):
    sc = str(stock_code or "").strip()
    if not re.match(r"^\d{6}$", sc):
        return None, {}
    suffixes = [".KQ", ".KS"] if market_hint == "K" else [".KS", ".KQ"]
    for sfx in suffixes:
        sym = f"{sc}{sfx}"
        try:
            tk = yf.Ticker(sym)
            hist = tk.history(period="5d")
            if hist is not None and not hist.empty:
                info = {}
                try:
                    info = tk.info or {}
                except Exception:
                    info = {}
                return sym, {"hist": hist, "info": info}
        except Exception:
            continue
    return None, {}


def fetch_kr_realtime(stock_code: str):
    """네이버 금융 실시간 API 기반 한국 종목 시세·PER·PBR·배당수익률·ROE 조회"""
    sc = str(stock_code or "").strip()
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "roe_pct": None, "market": ""}
    if not sc:
        return out
    try:
        url = f"https://m.stock.naver.com/api/stock/{sc}/basic"
        r = HTTP.get(url, headers={"Referer": "https://m.stock.naver.com/"}, timeout=6)
        if r.status_code == 200:
            data = r.json()
            out["price"] = parse_num(data.get("closePrice"))
            out["chg_pct"] = parse_num(data.get("fluctuationsRatio"))
            mkt_nm = (data.get("stockExchangeType") or {}).get("name") or data.get("marketName") or ""
            if "KOSDAQ" in str(mkt_nm).upper() or "코스닥" in str(mkt_nm):
                out["market"] = "KOSDAQ"
            elif mkt_nm:
                out["market"] = "KOSPI"
    except Exception:
        pass

    try:
        url_int = f"https://m.stock.naver.com/api/stock/{sc}/integration"
        r2 = HTTP.get(url_int, headers={"Referer": "https://m.stock.naver.com/"}, timeout=6)
        if r2.status_code == 200:
            idata = r2.json()
            for item in (idata.get("totalInfos") or []):
                code_k = item.get("code", "")
                val = parse_num(item.get("value"))
                if code_k == "per" and out["per"] is None:
                    out["per"] = val
                elif code_k == "pbr" and out["pbr"] is None:
                    out["pbr"] = val
                elif code_k == "dividendYieldRatio" and out["div_yield"] is None:
                    out["div_yield"] = val
                elif code_k == "roe" and out["roe_pct"] is None:
                    out["roe_pct"] = val
    except Exception:
        pass
    return out


def fetch_yf_metrics(yf_ticker: str, is_etf: bool = False):
    """yfinance 일별 시계열(1D/1W/1M/6M) + 펀더멘털 지표 안전 추출 (재무제표 ROE 폴백 포함)"""
    out = {
        "price": None,
        "chg_1d_pct": None,
        "ret_1w_pct": None,
        "ret_1m_pct": None,
        "ret_6m_pct": None,
        "per": None,
        "forward_per": None,
        "pbr": None,
        "roe_pct": None,
        "opm_pct": None,
        "debt_ratio_pct": None,
        "div_yield_pct": None,
        "payout_ratio_pct": None,
        "market_cap": None,
    }
    if not yf_ticker:
        return out
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="9mo")
        if hist is not None and not hist.empty and "Close" in hist.columns:
            closes = hist["Close"].dropna()
            if not closes.empty:
                last_p = float(closes.iloc[-1])
                out["price"] = safe_round(last_p, 2)
                if len(closes) >= 2 and closes.iloc[-2] > 0:
                    out["chg_1d_pct"] = safe_round((last_p / float(closes.iloc[-2]) - 1.0) * 100.0, 2)
                if len(closes) >= 6 and closes.iloc[-6] > 0:
                    out["ret_1w_pct"] = safe_round((last_p / float(closes.iloc[-6]) - 1.0) * 100.0, 2)
                if len(closes) >= 22 and closes.iloc[-22] > 0:
                    out["ret_1m_pct"] = safe_round((last_p / float(closes.iloc[-22]) - 1.0) * 100.0, 2)
                idx_6m = max(0, len(closes) - 126)
                if len(closes) >= 30 and closes.iloc[idx_6m] > 0:
                    out["ret_6m_pct"] = safe_round((last_p / float(closes.iloc[idx_6m]) - 1.0) * 100.0, 2)

        info = {}
        try:
            info = tk.info or {}
        except Exception:
            info = {}

        out["per"] = safe_round(info.get("trailingPE"), 2)
        out["forward_per"] = safe_round(info.get("forwardPE"), 2)
        out["pbr"] = safe_round(info.get("priceToBook"), 2)

        roe_raw = info.get("returnOnEquity")
        if roe_raw is not None:
            out["roe_pct"] = safe_round(float(roe_raw) * 100.0, 2)

        opm_raw = info.get("operatingMargins")
        if opm_raw is not None:
            out["opm_pct"] = safe_round(float(opm_raw) * 100.0, 1)

        dte_raw = info.get("debtToEquity")
        if dte_raw is not None:
            out["debt_ratio_pct"] = safe_round(float(dte_raw), 1)

        dy_raw = info.get("dividendYield") or info.get("trailingAnnualDividendYield")
        if dy_raw is not None:
            dy_f = float(dy_raw)
            out["div_yield_pct"] = safe_round(dy_f * 100.0 if dy_f < 1.0 else dy_f, 2)

        pr_raw = info.get("payoutRatio")
        if pr_raw is not None:
            out["payout_ratio_pct"] = safe_round(float(pr_raw) * 100.0, 2)

        out["market_cap"] = info.get("marketCap")

        # 중국(.SS/.SZ)·일본(.T) 등 info.returnOnEquity 결측 시 재무제표 직접 산출 폴백
        if not is_etf and out["roe_pct"] is None:
            try:
                inc = tk.income_stmt
                bs = tk.balance_sheet
                if inc is not None and not inc.empty and bs is not None and not bs.empty:
                    ni_row = next((r for r in inc.index if "Net Income" in str(r)), None)
                    eq_row = next((r for r in bs.index if "Stockholders Equity" in str(r) or "Total Equity" in str(r)), None)
                    if ni_row is not None and eq_row is not None:
                        ni_v = float(inc.loc[ni_row].dropna().iloc[0])
                        eq_v = float(bs.loc[eq_row].dropna().iloc[0])
                        if eq_v > 0:
                            out["roe_pct"] = safe_round((ni_v / eq_v) * 100.0, 2)
            except Exception:
                pass
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code: str, bgn_de: str = D90_STR, page_count: int = 15):
    if not DART_API_KEY or not corp_code:
        return []
    try:
        res = HTTP.get(
            f"{DART_API_BASE}/list.json",
            params={
                "crtfc_key": DART_API_KEY,
                "corp_code": corp_code,
                "bgn_de": bgn_de,
                "end_de": TODAY_STR,
                "page_no": 1,
                "page_count": page_count,
            },
            timeout=10,
        ).json()
        if res.get("status") != "000":
            return []
        items = []
        for d in (res.get("list") or []):
            rnm = (d.get("report_nm") or "").strip()
            rdt = (d.get("rcept_dt") or "").strip()
            rno = (d.get("rcept_no") or "").strip()
            items.append({
                "date": rdt,
                "date_dash": f"{rdt[:4]}-{rdt[4:6]}-{rdt[6:8]}" if len(rdt) == 8 else rdt,
                "report_nm": rnm,
                "doc_id": rno,
                "url": "https://dart.fss.or.kr/dsaf001/main.do?rcpNo=" + rno,
                "is_today": rdt == TODAY_STR,
                "is_positive": any(w in rnm for w in POSITIVE_TRIGGERS),
                "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
            })
        return items
    except Exception:
        return []


def evaluate_guru_audit_opinion(
    name: str,
    per,
    pbr,
    roe_pct,
    div_yield_pct,
    debt_ratio_pct,
    opm_pct,
    fs_basis: str,
    latest_disc: dict,
    has_red_flag: bool = False,
    is_core: bool = False,
):
    """
    구루(워렌 버핏 · 찰리 멍거 · 단융핑 · 리루) 관점 정밀 회계 감사 및 보유의견·공시/판단 근거 산출
    """
    opm_neg = (opm_pct is not None and opm_pct < 0)
    high_debt = (debt_ratio_pct is not None and debt_ratio_pct > 150.0)
    rnm = (latest_disc or {}).get("report_nm", "특이공시 없음")
    rdt = (latest_disc or {}).get("date_dash", "N/A")
    rno = (latest_disc or {}).get("doc_id", "N/A")

    disc_basis = f"공시근거: [{rdt}] {rnm} (접수번호 {rno})" if latest_disc else "공시근거: 최근 90일 내 특이공시 없음"

    if has_red_flag or opm_neg or high_debt:
        reasons = []
        if has_red_flag:
            reasons.append("희석성·악성 Red Flag 공시 포착")
        if opm_neg:
            reasons.append(f"영업이익률 {opm_pct:.1f}% 적자")
        if high_debt:
            reasons.append(f"부채비율 {debt_ratio_pct:.1f}% 과다")
        signal = "FINANCIAL_CAUTION"
        holding_opinion = "편입보류·회피 (FINANCIAL_CAUTION)"
        rec_weight = "0.0% (편입제외)"
        judg_basis = (
            f"판단근거: 배당률({fmt_val(div_yield_pct, '%')}) 대비 {' · '.join(reasons)}({fs_basis})로 "
            "찰리 멍거의 재무건전성·안전마진 기준 미달."
        )
        return {
            "action_signal": signal,
            "holding_opinion": holding_opinion,
            "recommended_weight": rec_weight,
            "disclosure_basis": disc_basis,
            "judgment_basis": judg_basis,
        }

    is_deep_value = (pbr is not None and 0 < pbr <= 0.55) and (per is not None and 0 < per <= 11.0)
    is_profitable = (opm_pct is None or opm_pct >= 5.0) and (roe_pct is None or roe_pct >= 4.0)
    has_shareholder_catalyst = any(w in rnm for w in ("배당", "주주명부", "소각", "자기주식", "기업가치제고", "대량보유", "특정증권등소유"))

    if is_deep_value and is_profitable and (has_shareholder_catalyst or (div_yield_pct or 0) >= 3.5):
        signal = "ACCUMULATE"
        holding_opinion = "적극편입·분할매수 (ACCUMULATE)"
        rec_weight = "0.0% (신규 2~5% 편입권장)" if not is_core else None
        judg_basis = (
            f"판단근거: PBR {fmt_val(pbr, '배')} · PER {fmt_val(per, '배')} 극저평가 구간에서 "
            f"OPM {fmt_val(opm_pct, '%')} · 배당률 {fmt_val(div_yield_pct, '%')}({fs_basis}) 및 주주환원 촉매 확인."
        )
    elif is_core and is_profitable:
        signal = "STRONG_HOLD"
        holding_opinion = "핵심보유유지 (STRONG_HOLD)"
        rec_weight = None
        judg_basis = (
            f"판단근거: PER {fmt_val(per, '배')} · PBR {fmt_val(pbr, '배')} · 부채비율 {fmt_val(debt_ratio_pct, '%')}({fs_basis})로 "
            "본업 현금창출력 및 코어 비중 밴드 내 안정 유지."
        )
    elif is_profitable and ((per is not None and 0 < per <= 12.0) or (div_yield_pct or 0) >= 4.0):
        signal = "WATCH_ENTRY"
        holding_opinion = "관심편입·눌림목매수 (WATCH_ENTRY)"
        rec_weight = "0.0% (신규 0~3% 분할검토)" if not is_core else None
        judg_basis = (
            f"판단근거: PER {fmt_val(per, '배')} · ROE {fmt_val(roe_pct, '%')} · OPM {fmt_val(opm_pct, '%')}({fs_basis})로 "
            "수익성은 검증되었으며 조정 시 분할 진입 유효."
        )
    else:
        signal = "WATCH"
        holding_opinion = "보유관망·추적 (WATCH)"
        rec_weight = "0.0% (관망 0%)" if not is_core else None
        judg_basis = (
            f"판단근거: 공시 촉매는 유효하나 PER {fmt_val(per, '배')} · PBR {fmt_val(pbr, '배')} · OPM {fmt_val(opm_pct, '%')}({fs_basis}) 기준 "
            "추가 실적·밸류 매력 확인 필요."
        )

    return {
        "action_signal": signal,
        "holding_opinion": holding_opinion,
        "recommended_weight": rec_weight,
        "disclosure_basis": disc_basis,
        "judgment_basis": judg_basis,
    }


def collect_core_and_watch(code_to_corp: dict):
    def _fetch_core_watch(item):
        sc, meta = item
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        fin = fetch_dart_financial_audit(corp_code, sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            alt_sym, _ = fetch_kr_yf_safe(sc)
            if alt_sym:
                yf_m = fetch_yf_metrics(alt_sym)

        disc = fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        latest_d = disc[0] if disc else None

        per = rt["per"] or yf_m["per"]
        pbr = rt["pbr"] or yf_m["pbr"]
        roe = fin["roe_pct"] if fin["roe_pct"] is not None else (rt["roe_pct"] or yf_m["roe_pct"])
        div_y = rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"]
        debt_r = fin["debt_ratio_pct"] if fin["debt_ratio_pct"] is not None else yf_m["debt_ratio_pct"]
        opm = fin["opm_pct"] if fin["opm_pct"] is not None else yf_m["opm_pct"]
        fs_basis = fin["fs_basis"] if fin["fs_basis"] != "N/A" else "YF/Naver TTM"

        audit = evaluate_guru_audit_opinion(
            name=meta["name"],
            per=per,
            pbr=pbr,
            roe_pct=roe,
            div_yield_pct=div_y,
            debt_ratio_pct=debt_r,
            opm_pct=opm,
            fs_basis=fs_basis,
            latest_disc=latest_d,
            has_red_flag=len(red_flags) > 0,
            is_core=meta["group"].startswith("코어"),
        )

        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "ret_1w_pct": yf_m["ret_1w_pct"],
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": div_y,
            "debt_ratio_pct": debt_r,
            "opm_pct": opm,
            "fs_basis": fs_basis,
            "action_signal": audit["action_signal"],
            "holding_opinion": audit["holding_opinion"],
            "disclosure_basis": audit["disclosure_basis"],
            "judgment_basis": audit["judgment_basis"],
            "has_red_flag": len(red_flags) > 0,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": latest_d,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))


# ==============================================================================
# 5. [3/5] 글로벌 10개 권역 ETF & 8개국 30업종 대표주 (저PER·고ROE 미·일·중 필수포함)
# ==============================================================================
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
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))


def _score_global_value_gem(row: dict):
    """글로벌 240종목 저PER · 고ROE 가치 우량주 알파 점수 (30점 만점)"""
    per = row.get("per")
    roe = row.get("roe_pct")
    pbr = row.get("pbr")
    dy = row.get("div_yield_pct") or 0.0

    if per is None or per <= 0 or roe is None or roe <= 0:
        row["alpha_score"] = 0.0
        row["gem_basis"] = "PER/ROE 결측 또는 적자"
        return row

    # 1) 저PER 매력도 (12점)
    if per <= 8.0:
        s_per = 12.0
    elif per <= 11.0:
        s_per = 10.5
    elif per <= 14.0:
        s_per = 9.0
    elif per <= 17.5:
        s_per = 7.0
    elif per <= 22.0:
        s_per = 5.0
    elif per <= 28.0:
        s_per = 2.5
    else:
        s_per = 0.5

    # 2) 고ROE 수익성 (12점)
    if roe >= 25.0:
        s_roe = 12.0
    elif roe >= 20.0:
        s_roe = 10.5
    elif roe >= 16.0:
        s_roe = 9.0
    elif roe >= 13.0:
        s_roe = 7.5
    elif roe >= 10.0:
        s_roe = 5.5
    elif roe >= 7.0:
        s_roe = 3.0
    else:
        s_roe = 1.0

    # 3) 저PBR & 배당 보너스 (6점)
    s_pbr = 3.0 if (pbr and 0 < pbr <= 1.2) else (2.0 if (pbr and pbr <= 2.2) else (1.0 if (pbr and pbr <= 3.5) else 0.0))
    s_div = min(3.0, max(0.0, dy * 0.45))

    total = safe_round(s_per + s_roe + s_pbr + s_div, 1)
    row["alpha_score"] = total
    row["gem_basis"] = (
        f"PER {per:.2f}배({s_per}점) · ROE {roe:.1f}%({s_roe}점) · "
        f"PBR {fmt_val(pbr, '배')} · 배당 {dy:.2f}%"
    )
    return row


def collect_country_sector_leaders():
    """8개국(KR, US, CN, JP, TW, HK, VN, IN) x 30업종 시총 대표주(240종목) 배치 분석 + 미·일·중 포함 저PER·고ROE 가치우량주 선별"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _fetch_leader(t):
        country, sector, yf_tkr, name = t
        m = fetch_yf_metrics(yf_tkr)
        row = {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "per": m["per"],
            "pbr": m["pbr"],
            "roe_pct": m["roe_pct"],
            "div_yield_pct": m["div_yield_pct"],
        }
        return _score_global_value_gem(row)

    with ThreadPoolExecutor(max_workers=14) as ex:
        all_rows = list(ex.map(_fetch_leader, tasks))

    by_country = {}
    for row in all_rows:
        by_country.setdefault(row["country"], []).append(row)

    summary = []
    for country, rows in by_country.items():
        r1m = [x["ret_1m_pct"] for x in rows if x["ret_1m_pct"] is not None]
        r6m = [x["ret_6m_pct"] for x in rows if x["ret_6m_pct"] is not None]
        up_cnt = sum(1 for v in r1m if v > 0)
        sorted_1m = sorted([x for x in rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        top3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[:3]]
        bot3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[-3:]]
        summary.append({
            "country": country,
            "total_sectors": len(rows),
            "up_1m_count": up_cnt,
            "avg_ret_1m_pct": safe_round(sum(r1m) / len(r1m), 2) if r1m else None,
            "avg_ret_6m_pct": safe_round(sum(r6m) / len(r6m), 2) if r6m else None,
            "top3_1m": top3,
            "bottom3_1m": bot3,
        })

    # 글로벌 240종목 중 저PER·고ROE 가치우량주 중 일본(JP), 미국(US), 중국(CN) 필수 포함
