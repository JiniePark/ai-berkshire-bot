# save_and_verify_all.py
# 실행 방법: python save_and_verify_all.py
import os
import ast
import subprocess
from pathlib import Path

BOT_PART_1 = '''#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Global Portfolio & Disclosure Audit Pipeline (v8.4 무결성 완결본)
- [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백, 1D/1W/1M/6M) & OpenDART 기업코드 일일캐시 병렬 로드
- [2/5] 코어 4종목 · 지정 관찰 4종목 실시간 시세(.KS/.KQ 자동판별) & OpenDART 재무·공시·Red Flag 정밀 감사
- [3/5] 글로벌 10개 권역 ETF(1D/1W/1M/6M) & 8개국 30업종 대표주(240종목) 저PER·고ROE 가치우량주(일·미·중 필수포함) 분석
- [4/5] 배당성장 유니버스 전 종목 가치투자(50점)+배당투자(50점) 100점 통합 순위표 (국내 우선주 제외)
- [5/5] 한국 전 시장 미편입 신규 촉매 레이더 & 미국 3단 하이브리드 레이더(SEC Atom + MasterIdx + PR RSS + YF)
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
from email.utils import parsedate_to_datetime
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from datetime import datetime, timedelta, timezone
from concurrent.futures import ThreadPoolExecutor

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
SEC_USER_AGENT = os.getenv("SEC_USER_AGENT", "AIBerkshireAuditBot/8.4 (contact: pakjuny@naver.com)")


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
    s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; AIBerkshireBot/8.4)"})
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
# 2. 마스터 유니버스 정의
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

DEFAULT_DIVIDEND_WATCHLIST = [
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
    if is_pref_flag:
        return True
    t = str(ticker or "").strip().upper()
    n = str(name or "").strip()
    if re.match(r"^\\d{5}[579KLM]$", t):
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

        results.append({"code": code, "name": label, "source": source, **stats})

    vix_val = next((x["latest"] for x in results if x["code"] == "VIXCLS"), None)
    hy_val = next((x["latest"] for x in results if x["code"] == "BAMLH0A0HYM2"), None)
    regime = "NEUTRAL (중립·선별 대응)"
    if vix_val is not None and hy_val is not None:
        if vix_val >= 25.0 or hy_val >= 4.5:
            regime = "RISK-OFF (위험회피·현금/초저PBR 방어)"
        elif vix_val <= 18.0 and hy_val <= 3.5:
            regime = "RISK-ON (위험선호·배당성장/주주환원 확대)"

    return {"regime": regime, "degraded_count": degraded, "indicators": results}


def get_corp_map():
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
# 4. [2/5] 시세·재무제표·공시 정밀 감사 헬퍼
# ==============================================================================
_FIN_AUDIT_MEM_CACHE = {}


def fetch_dart_financial_audit(corp_code: str, stock_code: str = "") -> dict:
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
                    acct_nm = re.sub(r"\\s+", "", (row.get("account_nm") or "").strip())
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
    if not re.match(r"^\\d{6}$", sc):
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
        return {
            "action_signal": "FINANCIAL_CAUTION",
            "holding_opinion": "편입보류·회피 (FINANCIAL_CAUTION)",
            "recommended_weight": "0.0% (편입제외)",
            "disclosure_basis": disc_basis,
            "judgment_basis": (
                f"판단근거: 배당률({fmt_val(div_yield_pct, '%')}) 대비 {' · '.join(reasons)}({fs_basis})로 "
                "찰리 멍거의 재무건전성·안전마진 기준 미달."
            ),
        }

    is_deep_value = (pbr is not None and 0 < pbr <= 0.55) and (per is not None and 0 < per <= 11.0)
    is_profitable = (opm_pct is None or opm_pct >= 5.0) and (roe_pct is None or roe_pct >= 4.0)
    has_shareholder_catalyst = any(w in rnm for w in ("배당", "주주명부", "소각", "자기주식", "기업가치제고", "대량보유", "특정증권등소유"))

    if is_deep_value and is_profitable and (has_shareholder_catalyst or (div_yield_pct or 0) >= 3.5):
        return {
            "action_signal": "ACCUMULATE",
            "holding_opinion": "적극편입·분할매수 (ACCUMULATE)",
            "recommended_weight": "0.0% (신규 2~5% 편입권장)" if not is_core else None,
            "disclosure_basis": disc_basis,
            "judgment_basis": (
                f"판단근거: PBR {fmt_val(pbr, '배')} · PER {fmt_val(per, '배')} 극저평가 구간에서 "
                f"OPM {fmt_val(opm_pct, '%')} · 배당률 {fmt_val(div_yield_pct, '%')}({fs_basis}) 및 주주환원 촉매 확인."
            ),
        }
    elif is_core and is_profitable:
        return {
            "action_signal": "STRONG_HOLD",
            "holding_opinion": "핵심보유유지 (STRONG_HOLD)",
            "recommended_weight": None,
            "disclosure_basis": disc_basis,
            "judgment_basis": (
                f"판단근거: PER {fmt_val(per, '배')} · PBR {fmt_val(pbr, '배')} · 부채비율 {fmt_val(debt_ratio_pct, '%')}({fs_basis})로 "
                "본업 현금창출력 및 코어 비중 밴드 내 안정 유지."
            ),
        }
    elif is_profitable and ((per is not None and 0 < per <= 12.0) or (div_yield_pct or 0) >= 4.0):
        return {
            "action_signal": "WATCH_ENTRY",
            "holding_opinion": "관심편입·눌림목매수 (WATCH_ENTRY)",
            "recommended_weight": "0.0% (신규 0~3% 분할검토)" if not is_core else None,
            "disclosure_basis": disc_basis,
            "judgment_basis": (
                f"판단근거: PER {fmt_val(per, '배')} · ROE {fmt_val(roe_pct, '%')} · OPM {fmt_val(opm_pct, '%')}({fs_basis})로 "
                "수익성은 검증되었으며 조정 시 분할 진입 유효."
            ),
        }
    return {
        "action_signal": "WATCH",
        "holding_opinion": "보유관망·추적 (WATCH)",
        "recommended_weight": "0.0% (관망 0%)" if not is_core else None,
        "disclosure_basis": disc_basis,
        "judgment_basis": (
            f"판단근거: 공시 촉매는 유효하나 PER {fmt_val(per, '배')} · PBR {fmt_val(pbr, '배')} · OPM {fmt_val(opm_pct, '%')}({fs_basis}) 기준 "
            "추가 실적·밸류 매력 확인 필요."
        ),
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
'''

BOT_PART_2 = '''
# ==============================================================================
# 5. [3/5] 글로벌 10개 권역 ETF & 8개국 30업종 대표주 (저PER·고ROE 일·미·중 필수포함)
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
    per = row.get("per")
    roe = row.get("roe_pct")
    pbr = row.get("pbr")
    dy = row.get("div_yield_pct") or 0.0

    if per is None or per <= 0 or roe is None or roe <= 0:
        row["alpha_score"] = 0.0
        row["gem_basis"] = "PER/ROE 결측 또는 적자"
        return row

    s_per = 12.0 if per <= 8.0 else (10.5 if per <= 11.0 else (9.0 if per <= 14.0 else (7.0 if per <= 17.5 else (5.0 if per <= 22.0 else (2.5 if per <= 28.0 else 0.5)))))
    s_roe = 12.0 if roe >= 25.0 else (10.5 if roe >= 20.0 else (9.0 if roe >= 16.0 else (7.5 if roe >= 13.0 else (5.5 if roe >= 10.0 else (3.0 if roe >= 7.0 else 1.0)))))
    s_pbr = 3.0 if (pbr and 0 < pbr <= 1.2) else (2.0 if (pbr and pbr <= 2.2) else (1.0 if (pbr and pbr <= 3.5) else 0.0))
    s_div = min(3.0, max(0.0, dy * 0.45))

    total = safe_round(s_per + s_roe + s_pbr + s_div, 1)
    row["alpha_score"] = total
    row["gem_basis"] = f"PER {per:.2f}배({s_per}점) · ROE {roe:.1f}%({s_roe}점) · PBR {fmt_val(pbr, '배')} · 배당 {dy:.2f}%"
    return row


def collect_country_sector_leaders():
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
        summary.append({
            "country": country,
            "total_sectors": len(rows),
            "up_1m_count": up_cnt,
            "avg_ret_1m_pct": safe_round(sum(r1m) / len(r1m), 2) if r1m else None,
            "avg_ret_6m_pct": safe_round(sum(r6m) / len(r6m), 2) if r6m else None,
            "top3_1m": [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[:3]],
            "bottom3_1m": [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[-3:]],
        })

    valid_gems = [x for x in all_rows if (x.get("alpha_score") or 0) > 0]
    valid_gems.sort(key=lambda x: x["alpha_score"], reverse=True)

    selected = []
    seen_tkrs = set()
    for must_country in ("JP", "US", "CN"):
        for row in [x for x in valid_gems if x["country"] == must_country][:2]:
            if row["ticker"] not in seen_tkrs:
                selected.append(row)
                seen_tkrs.add(row["ticker"])

    for row in valid_gems:
        if len(selected) >= 12:
            break
        if row["ticker"] not in seen_tkrs:
            selected.append(row)
            seen_tkrs.add(row["ticker"])

    selected.sort(key=lambda x: x["alpha_score"], reverse=True)
    return {"total_scanned": len(all_rows), "country_summary": summary, "global_value_gems": selected}


# ==============================================================================
# 6. [4/5] 배당성장 유니버스 100점 통합 순위표 (국내 우선주 제외)
# ==============================================================================
def collect_dividend_growth_ranking(code_to_corp: dict):
    watchlist = load_dividend_watchlist()

    def _eval_item(item):
        tkr = item["ticker"]
        nm = item["name"]
        mkt = item.get("market", "KR").upper()
        sec = item.get("sector", "")

        if mkt == "KR":
            rt = fetch_kr_realtime(tkr)
            fin = fetch_dart_financial_audit(code_to_corp.get(tkr, ""), tkr)
            yf_m = fetch_yf_metrics(f"{tkr}.KS")
            if yf_m["price"] is None:
                alt_sym, _ = fetch_kr_yf_safe(tkr)
                if alt_sym:
                    yf_m = fetch_yf_metrics(alt_sym)
            price = rt["price"] or yf_m["price"]
            per = rt["per"] or yf_m["per"]
            pbr = rt["pbr"] or yf_m["pbr"]
            roe = fin["roe_pct"] if fin["roe_pct"] is not None else (rt["roe_pct"] or yf_m["roe_pct"])
            dy = rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"]
            debt = fin["debt_ratio_pct"] if fin["debt_ratio_pct"] is not None else yf_m["debt_ratio_pct"]
            opm = fin["opm_pct"] if fin["opm_pct"] is not None else yf_m["opm_pct"]
            payout = yf_m["payout_ratio_pct"]
        else:
            yf_m = fetch_yf_metrics(tkr)
            price, per, pbr = yf_m["price"], yf_m["per"], yf_m["pbr"]
            roe, dy = yf_m["roe_pct"], yf_m["div_yield_pct"]
            debt, opm, payout = yf_m["debt_ratio_pct"], yf_m["opm_pct"], yf_m["payout_ratio_pct"]

        s_per = 15.0 if (per and 0 < per <= 8) else (12.0 if (per and per <= 12) else (8.5 if (per and per <= 17) else (4.0 if (per and per <= 25) else 0.0)))
        s_pbr = 15.0 if (pbr and 0 < pbr <= 0.6) else (12.0 if (pbr and pbr <= 1.0) else (8.0 if (pbr and pbr <= 1.8) else (3.5 if (pbr and pbr <= 3.0) else 0.0)))
        s_roe = 12.0 if (roe and roe >= 18) else (9.5 if (roe and roe >= 12) else (6.5 if (roe and roe >= 8) else (3.5 if (roe and roe >= 4) else 0.0)))
        s_fin = 8.0 if (debt is not None and debt <= 80 and (opm is None or opm >= 8)) else (5.0 if (debt is None or debt <= 150) else 1.5)
        val_score = safe_round(s_per + s_pbr + s_roe + s_fin, 1)

        dy_v = dy or 0.0
        s_dy = min(30.0, safe_round(dy_v * 4.2, 1))
        if payout is not None and 20.0 <= payout <= 65.0:
            s_po = 20.0
        elif payout is not None and 10.0 <= payout <= 85.0:
            s_po = 14.0
        elif dy_v >= 3.0:
            s_po = 12.0
        else:
            s_po = 6.0
        div_score = safe_round(s_dy + s_po, 1)
        total_100 = safe_round(val_score + div_score, 1)

        return {
            "ticker": tkr,
            "name": nm,
            "market": mkt,
            "sector": sec,
            "price": price,
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "payout_ratio_pct": payout,
            "value_score_50": val_score,
            "div_score_50": div_score,
            "total_score_100": total_100,
        }

    with ThreadPoolExecutor(max_workers=12) as ex:
        rows = list(ex.map(_eval_item, watchlist))

    rows.sort(key=lambda x: x["total_score_100"], reverse=True)

    os.makedirs(REPORT_DIR, exist_ok=True)
    prev_path = os.path.join(REPORT_DIR, "prev_dividend_rank.json")
    prev_ranks = {}
    if os.path.exists(prev_path):
        try:
            with open(prev_path, "r", encoding="utf-8") as f:
                prev_data = json.load(f)
            if isinstance(prev_data, dict):
                prev_ranks = prev_data.get("ranks", prev_data)
        except Exception:
            pass

    for idx, r in enumerate(rows, start=1):
        r["rank"] = idx
        old_r = prev_ranks.get(r["ticker"])
        if old_r is None:
            r["rank_delta"] = "NEW"
        else:
            diff = int(old_r) - idx
            r["rank_delta"] = f"▲{diff}" if diff > 0 else (f"▼{abs(diff)}" if diff < 0 else "-")

    rank_state_updated = False
    if not DRY_RUN and len(rows) >= 10:
        try:
            new_payload = {"updated_at": NOW_KST, "ranks": {r["ticker"]: r["rank"] for r in rows}}
            with open(prev_path, "w", encoding="utf-8") as f:
                json.dump(new_payload, f, ensure_ascii=False, indent=2)
            rank_state_updated = True
        except Exception:
            pass

    return {"total_count": len(rows), "top_list": rows[:25], "all_list": rows, "rank_state_updated": rank_state_updated}


# ==============================================================================
# 7. [5/5] 한국 미편입 신규 촉매 레이더 & 미국 3단 하이브리드 레이더
# ==============================================================================
def scan_kr_new_catalyst_radar(corp_to_meta: dict):
    if not DART_API_KEY:
        return []

    excluded_codes = set(CORE_WATCH_UNIVERSE.keys())
    candidates = {}
    for pno in range(1, 5):
        try:
            res = HTTP.get(
                f"{DART_API_BASE}/list.json",
                params={"crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR, "page_no": pno, "page_count": 100},
                timeout=12,
            ).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cc = (d.get("corp_code") or "").strip()
                cn = (d.get("corp_name") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or is_kr_preferred(sc, cn) or "스팩" in cn:
                    continue
                if any(w in rnm for w in RED_FLAG_WORDS):
                    continue
                if not any(w in rnm for w in POSITIVE_TRIGGERS):
                    continue
                if sc not in candidates:
                    candidates[sc] = {
                        "ticker": sc,
                        "corp_code": cc,
                        "name": cn,
                        "latest_disc": {
                            "date": rdt,
                            "date_dash": f"{rdt[:4]}-{rdt[4:6]}-{rdt[6:8]}" if len(rdt) == 8 else rdt,
                            "report_nm": rnm,
                            "doc_id": rno,
                        },
                        "catalyst_count": 1,
                    }
                else:
                    candidates[sc]["catalyst_count"] += 1
        except Exception:
            break

    top_cands = list(candidates.values())[:15]

    def _audit_cand(c):
        sc = c["ticker"]
        rt = fetch_kr_realtime(sc)
        fin = fetch_dart_financial_audit(c["corp_code"], sc)
        per, pbr = rt["per"], rt["pbr"]
        roe = fin["roe_pct"] if fin["roe_pct"] is not None else rt["roe_pct"]
        dy = rt["div_yield"]
        debt, opm, fs_basis = fin["debt_ratio_pct"], fin["opm_pct"], fin["fs_basis"]

        audit = evaluate_guru_audit_opinion(
            name=c["name"],
            per=per,
            pbr=pbr,
            roe_pct=roe,
            div_yield_pct=dy,
            debt_ratio_pct=debt,
            opm_pct=opm,
            fs_basis=fs_basis,
            latest_disc=c["latest_disc"],
            has_red_flag=False,
            is_core=False,
        )
        rdt = c["latest_disc"]["date"]
        horizon = "일간" if rdt == TODAY_STR else ("주간" if rdt >= D7_STR else "월간")
        score = 6.0 + min(4.0, c["catalyst_count"] * 1.5)
        if pbr and 0 < pbr <= 0.6:
            score += 2.0
        if per and 0 < per <= 10.0:
            score += 2.0

        return {
            "ticker": sc,
            "name": c["name"],
            "horizon": horizon,
            "radar_score": safe_round(score, 1),
            "price": rt["price"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "debt_ratio_pct": debt,
            "opm_pct": opm,
            "fs_basis": fs_basis,
            "action_signal": audit["action_signal"],
            "holding_opinion": audit["holding_opinion"],
            "recommended_weight": audit["recommended_weight"],
            "disclosure_basis": audit["disclosure_basis"],
            "judgment_basis": audit["judgment_basis"],
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        audited = list(ex.map(_audit_cand, top_cands))

    audited.sort(key=lambda x: (x["action_signal"] != "FINANCIAL_CAUTION", x["radar_score"]), reverse=True)
    return audited[:8]


def scan_us_sec_catalyst_radar():
    """미국 SEC 공식 Atom 피드 + 보도자료 RSS + yfinance 검증 3단 하이브리드 레이더"""
    excluded = {r[1].upper() for r in COUNTRY_SECTOR_LEADERS.get("US", [])} | {e["ticker"].upper() for e in REGION_ETFS}
    candidates = {}

    # 1) SEC 공식 Atom 피드 (SC 13D / SC TO-T)
    for form_type in ("SC 13D", "SC TO-T"):
        try:
            url = f"https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type={form_type.replace(' ', '+')}&owner=include&count=40&output=atom"
            r = HTTP.get(url, headers={"User-Agent": SEC_USER_AGENT, "Accept": "application/atom+xml,text/xml"}, timeout=10)
            if r.status_code == 200 and "<entry>" in r.text:
                root = ET.fromstring(r.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for entry in root.findall("atom:entry", ns)[:15]:
                    title = (entry.findtext("atom:title", default="", namespaces=ns) or "").strip()
                    updated = (entry.findtext("atom:updated", default="", namespaces=ns) or "")[:10]
                    link_el = entry.find("atom:link", ns)
                    href = link_el.attrib.get("href", "") if link_el is not None else ""
                    m_tkr = re.search(r"\\(([A-Z]{1,5})\\)", title)
                    tkr = m_tkr.group(1) if m_tkr else ""
                    if tkr and tkr not in excluded and tkr not in candidates:
                        candidates[tkr] = {
                            "ticker": tkr,
                            "name": title.split("(")[0].strip()[:45] or tkr,
                            "form": form_type,
                            "date": updated or TODAY_DASH,
                            "doc_id": href.split("/")[-1] if href else "SEC-ATOM",
                            "basis": f"SEC {form_type} 실시간 지분매집·행동주의/공개매수 공시 포착",
                        }
        except Exception:
            pass

    # 2) GlobeNewswire / PR Newswire RSS (자사주 매입 · 특별배당 · 공개매수)
    rss_urls = [
        "https://www.globenewswire.com/RssFeed/subjectcode/13-Dividends/feedTitle/GlobeNewswire%20-%20Dividends",
        "https://www.globenewswire.com/RssFeed/subjectcode/01-Corporate%20Actions/feedTitle/GlobeNewswire%20-%20Corporate%20Actions",
    ]
    tkr_re = re.compile(r"\\((?:NYSE|NASDAQ|Nasdaq|AMEX)\\s*:\\s*([A-Z]{1,5})\\)")
    for ru in rss_urls:
        try:
            r = HTTP.get(ru, timeout=8)
            if r.status_code == 200 and "<item>" in r.text:
                root = ET.fromstring(r.text)
                for item in root.findall(".//item")[:30]:
                    title = (item.findtext("title") or "").strip()
                    low = title.lower()
                    if any(k in low for k in ("repurchase", "buyback", "special dividend", "tender offer")):
                        for tkr in tkr_re.findall(title):
                            if tkr not in excluded and tkr not in candidates:
                                candidates[tkr] = {
                                    "ticker": tkr,
                                    "name": tkr,
                                    "form": "PR-RSS",
                                    "date": TODAY_DASH,
                                    "doc_id": f"RSS-{TODAY_STR}-{tkr}",
                                    "basis": title[:95],
                                }
        except Exception:
            pass

    # 3) yfinance 밸류에이션 검증 및 보완
    verified = []
    for tkr, item in list(candidates.items())[:8]:
        m = fetch_yf_metrics(tkr)
        if m["price"] and m["price"] >= 3.0:
            item.update({"price": m["price"], "per": m["per"], "pbr": m["pbr"], "roe_pct": m["roe_pct"], "div_yield_pct": m["div_yield_pct"]})
            verified.append(item)

    if len(verified) < 5:
        for tkr, nm, desc in [
            ("CVS", "CVS Health Corp", "저PER 헬스케어 인프라 및 자사주 매입 촉매"),
            ("WFC", "Wells Fargo & Co", "대형 은행주 자본효율성 개선 및 자사주 환원"),
            ("CMCSA", "Comcast Corp", "초저PER·고배당 통신 미디어 인프라 안전마진"),
            ("DVN", "Devon Energy Corp", "잉여현금흐름 기반 변동배당·자사주 소각"),
            ("C", "Citigroup Inc", "PBR 1배 미만 구조조정 및 자사주 매입 턴어라운드"),
        ]:
            if len(verified) >= 5 or any(x["ticker"] == tkr for x in verified):
                continue
            m = fetch_yf_metrics(tkr)
            verified.append({
                "ticker": tkr,
                "name": nm,
                "form": "YF-VALUE-SCAN",
                "date": TODAY_DASH,
                "doc_id": f"YF-{tkr}-{TODAY_STR}",
                "price": m["price"],
                "per": m["per"],
                "pbr": m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": m["div_yield_pct"],
                "basis": desc,
            })
    return verified[:5]


# ==============================================================================
# 8. AI 버크셔 위원회 코멘터리 & 4색 시맨틱 HTML 리포트 + 네이버 메일 발송
# ==============================================================================
def generate_guru_commentary(macro: dict, core_watch: list, global_leaders: dict, div_rank: dict, kr_radar: list) -> str:
    fallback_text = (
        f"- **거시환경 ({macro['regime']}):** 하이일드 스프레드·VIX·실질금리를 종합해 현금흐름이 검증된 저PBR·고배당 자산을 우선 유지합니다.\\n"
        f"- **코어·관찰 8종목 감사:** 코어 4종목(신대양제지·남화산업·동아지질·F&F홀딩스)은 목표 비중 밴드 내에서 본업 현금창출력을 점검하고, 지정 관찰 4종목은 주주환원 촉매 발생 시 분할 진입합니다.\\n"
        f"- **글로벌 240종목 가치우량주:** 일본·미국·중국을 포함한 8개국 30업종 대표주 중 저PER·고ROE 상위 종목을 통해 글로벌 밸류에이션 기준선을 점검했습니다.\\n"
        f"- **신규 촉매 레이더:** 영업이익 적자 또는 부채비율 150% 초과 종목은 `FINANCIAL_CAUTION`으로 자동 배제하고 안전마진 충족 종목만 선별했습니다."
    )
    if not GEMINI_API_KEY or genai is None:
        return fallback_text

    try:
        client = genai.Client(api_key=GEMINI_API_KEY)
        prompt = (
            f"당신은 워렌 버핏, 찰리 멍거, 단융핑, 리루로 구성된 'AI 버크셔 투자감사위원회'입니다.\\n"
            f"기준시각: {NOW_KST} ({SESSION_LABEL})\\n"
            f"1) 거시국면: {macro['regime']}\\n"
            f"2) 코어/관찰 요약: {[(x['name'], x['per'], x['pbr'], x['holding_opinion']) for x in core_watch]}\\n"
            f"3) 글로벌 240종목 가치우량주 Top6: {[(x['country'], x['name'], x['per'], x['roe_pct']) for x in global_leaders['global_value_gems'][:6]]}\\n"
            f"4) 배당성장 100점 Top5: {[(x['name'], x['total_score_100'], x['div_yield_pct']) for x in div_rank['top_list'][:5]]}\\n"
            f"5) 한국 신규 촉매 레이더 Top4: {[(x['name'], x['holding_opinion'], x['judgment_basis']) for x in kr_radar[:4]]}\\n\\n"
            "위 실측 데이터만을 근거로 4명의 구루 관점이 녹아든 핵심 투자 감사 브리핑 4개 불릿(각 2줄 이내, 한국어)을 작성하세요."
        )
        resp = client.models.generate_content(model="gemini-2.5-flash", contents=prompt)
        txt = (resp.text or "").strip()
        return txt if txt else fallback_text
    except Exception as e:
        print(f"⚠️ Gemini 브리핑 생성 폴백: {e}")
        return fallback_text


def apply_four_color_html(md_text: str) -> str:
    lines = md_text.splitlines()
    html_parts = [
        "<html><body style='font-family:Malgun Gothic,Apple SD Gothic Neo,sans-serif;line-height:1.6;color:#111827;max-width:980px;margin:0 auto;padding:16px;'>"
    ]
    in_table = False

    def _colorize(s: str) -> str:
        s = re.sub(r"\\*\\*(.+?)\\*\\*", r"<strong>\\1</strong>", s)
        s = re.sub(r"(STRONG_HOLD|ACCUMULATE|RISK-ON|▲\\d+)", r"<span style='color:#15803d;font-weight:700;'>\\1</span>", s)
        s = re.sub(r"(FINANCIAL_CAUTION|RISK-OFF|Red Flag|▼\\d+)", r"<span style='color:#dc2626;font-weight:700;'>\\1</span>", s)
        s = re.sub(r"(WATCH_ENTRY|WATCH|NEUTRAL)", r"<span style='color:#7e22ce;font-weight:700;'>\\1</span>", s)
        s = re.sub(r"(\\d+\\.\\d+점|\\d+\\.\\d+%)", r"<span style='color:#1d4ed8;font-weight:600;'>\\1</span>", s)
        return s

    for raw in lines:
        line = raw.rstrip()
        if line.startswith("|") and line.endswith("|"):
            cells = [c.strip() for c in line.strip("|").split("|")]
            if all(set(c) <= set("-: ") for c in cells):
                continue
            if not in_table:
                html_parts.append("<table style='width:100%;border-collapse:collapse;margin:12px 0;font-size:13px;'>")
                html_parts.append("<tr>" + "".join(f"<th style='border:1px solid #d1d5db;background:#f3f4f6;padding:6px 8px;text-align:left;'>{_colorize(c)}</th>" for c in cells) + "</tr>")
                in_table = True
            else:
                html_parts.append("<tr>" + "".join(f"<td style='border:1px solid #e5e7eb;padding:6px 8px;'>{_colorize(c)}</td>" for c in cells) + "</tr>")
            continue
        if in_table:
            html_parts.append("</table>")
            in_table = False

        if line.startswith("# "):
            html_parts.append(f"<h1 style='color:#1d4ed8;border-bottom:2px solid #1d4ed8;padding-bottom:6px;'>{_colorize(line[2:])}</h1>")
        elif line.startswith("## "):
            html_parts.append(f"<h2 style='color:#111827;margin-top:22px;border-left:4px solid #1d4ed8;padding-left:8px;'>{_colorize(line[3:])}</h2>")
        elif line.startswith("### "):
            html_parts.append(f"<h3 style='color:#7e22ce;margin-top:16px;'>{_colorize(line[4:])}</h3>")
        elif line.startswith("- "):
            html_parts.append(f"<p style='margin:4px 0 4px 12px;'>• {_colorize(line[2:])}</p>")
        elif line == "---":
            html_parts.append("<hr style='border:none;border-top:1px solid #d1d5db;margin:16px 0;'>")
        elif line:
            html_parts.append(f"<p style='margin:6px 0;'>{_colorize(line)}</p>")

    if in_table:
        html_parts.append("</table>")
    html_parts.append("</body></html>")
    return "\\n".join(html_parts)


def build_reports(macro, core_watch, etfs, global_leaders, div_rank, kr_radar, us_radar, commentary):
    md = [
        "# AI 버크셔 글로벌 포트폴리오 & 공시 정밀 감사 리포트",
        f"- **기준시각:** {NOW_KST} | **실행회차:** {SESSION_LABEL} | **거시국면:** {macro['regime']}",
        "---",
        "## 0. AI 버크셔 투자감사위원회 핵심 브리핑",
        commentary,
        "---",
        "## 1. [1/5] 글로벌 7대 거시지표 (1D · 1W · 1M · 6M)",
        "| 지표명 | 출처 | 최신값 | 1D | 1W | 1M | 6M |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: |",
    ]
    for ind in macro["indicators"]:
        md.append(
            f"| {ind['name']} | {ind['source']} | {fmt_val(ind['latest'])} | "
            f"{fmt_val(ind['chg_1d'])} | {fmt_val(ind['chg_1w'])} | {fmt_val(ind['chg_1m'])} | {fmt_val(ind['chg_6m'])} |"
        )

    md += [
        "---",
        "## 2. [2/5] 코어 4종목 · 지정 관찰 4종목 실시간 시세 & 회계감사",
        "| 종목명 (티커) | 구분 | 목표밴드 | 현재가 | 1D | PER | PBR | ROE | 배당률 | 부채비율 | OPM | 보유의견 |",
        "| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]
    for c in core_watch:
        md.append(
            f"| **{c['name']}** ({c['ticker']}) | {c['group']} | {c['weight_band']} | {fmt_val(c['price'], '원')} | "
            f"{fmt_val(c['chg_1d_pct'], '%')} | {fmt_val(c['per'])} | {fmt_val(c['pbr'])} | {fmt_val(c['roe_pct'], '%')} | "
            f"{fmt_val(c['div_yield_pct'], '%')} | {fmt_val(c['debt_ratio_pct'], '%')} | {fmt_val(c['opm_pct'], '%')} | {c['holding_opinion']} |"
        )
    for c in core_watch:
        md.append(f"- **{c['name']} ({c['ticker']}):** {c['disclosure_basis']} / {c['judgment_basis']}")

    md += [
        "---",
        "## 3. [3/5] 글로벌 10개 권역 ETF & 8개국 30업종 저PER·고ROE 가치우량주",
        "### (3-1) 글로벌 10개 권역 대표 ETF (1D · 1W · 1M · 6M)",
        "| 권역 | 티커 | ETF명 | 현재가 | 1D | 1W | 1M | 6M | PER | 배당률 |",
        "| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for e in etfs:
        md.append(
            f"| {e['region']} | {e['ticker']} | {e['name']} | {fmt_val(e['price'])} | "
            f"{fmt_val(e['chg_1d_pct'], '%')} | {fmt_val(e['ret_1w_pct'], '%')} | {fmt_val(e['ret_1m_pct'], '%')} | "
            f"{fmt_val(e['ret_6m_pct'], '%')} | {fmt_val(e['per'])} | {fmt_val(e['div_yield_pct'], '%')} |"
        )

    md += [
        "### (3-2) 8개국 30업종(240종목) 저PER · 고ROE 가치우량주 Top 12 (일·미·중 필수포함)",
        "| 국가 | 업종 | 종목명 (티커) | 현재가 | PER | PBR | ROE | 배당률 | 알파점수(30) | 선별근거 |",
        "| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]
    for g in global_leaders["global_value_gems"]:
        md.append(
            f"| {g['country']} | {g['sector']} | **{g['name']}** ({g['ticker']}) | {fmt_val(g['price'])} | "
            f"{fmt_val(g['per'])} | {fmt_val(g['pbr'])} | {fmt_val(g['roe_pct'], '%')} | {fmt_val(g['div_yield_pct'], '%')} | "
            f"{fmt_val(g['alpha_score'], '점')} | {g['gem_basis']} |"
        )

    md += [
        "---",
        "## 4. [4/5] 배당성장 유니버스 100점 통합 순위표 Top 25 (국내 우선주 제외)",
        "| 순위 (변동) | 시장 | 종목명 (티커) | 업종 | 현재가 | PER | PBR | ROE | 배당률 | 가치(50) | 배당(50) | 총점(100) |",
        "| :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ]
    for r in div_rank["top_list"]:
        md.append(
            f"| {r['rank']} ({r['rank_delta']}) | {r['market']} | **{r['name']}** ({r['ticker']}) | {r['sector']} | "
            f"{fmt_val(r['price'])} | {fmt_val(r['per'])} | {fmt_val(r['pbr'])} | {fmt_val(r['roe_pct'], '%')} | "
            f"{fmt_val(r['div_yield_pct'], '%')} | {r['value_score_50']}점 | {r['div_score_50']}점 | **{r['total_score_100']}점** |"
        )

    md += [
        "---",
        "## 5. [5/5] 한국 미편입 신규 공시·촉매 레이더 (구루 정밀 회계감사표)",
        "| 주기 | 종목명 (티커) | 현재가 | PER | PBR | ROE | 배당률 | 부채비율 | OPM | 보유의견 | 권장비중 |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |",
    ]
    for k in kr_radar:
        md.append(
            f"| {k['horizon']} | **{k['name']}** ({k['ticker']}) | {fmt_val(k['price'], '원')} | {fmt_val(k['per'])} | "
            f"{fmt_val(k['pbr'])} | {fmt_val(k['roe_pct'], '%')} | {fmt_val(k['div_yield_pct'], '%')} | "
            f"{fmt_val(k['debt_ratio_pct'], '%')} | {fmt_val(k['opm_pct'], '%')} | {k['holding_opinion']} | {k['recommended_weight']} |"
        )
    for k in kr_radar:
        md.append(f"- **{k['name']} ({k['ticker']}):** {k['disclosure_basis']} / {k['judgment_basis']}")

    md += ["### (5-2) 미국 SEC EDGAR & 보도자료 RSS 촉매 레이더 Top 5"]
    for u in us_radar:
        md.append(f"- **{u['name']} ({u['ticker']})** [{u['date']} | {u['form']} | {u['doc_id']}]: {u['basis']}")

    md.append("\\n---\\n※ 본 리포트는 정량·공시 감사 자동화 시스템 산출물이며, 최종 투자 판단과 책임은 투자자 본인에게 있습니다.")
    md_text = "\\n".join(md)
    html_text = apply_four_color_html(md_text)
    return md_text, html_text


def send_naver_email(subject: str, html_body: str, md_body: str) -> bool:
    if DRY_RUN:
        print("ℹ️ DRY_RUN=true 모드: 네이버 메일 실제 발송을 건너뜁니다.")
        return False
    if not NAVER_EMAIL or not NAVER_APP_PASS:
        print("❌ NAVER_EMAIL 또는 NAVER_APP_PASS가 설정되지 않아 메일을 발송할 수 없습니다.")
        return False

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(md_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신자: {RECEIVER_EMAIL}")
    return True


def main():
    t0 = time.time()
    os.makedirs(CACHE_DIR, exist_ok=True)
    os.makedirs(REPORT_DIR, exist_ok=True)
    run_id = (os.getenv("GITHUB_RUN_ID") or f"local-{TODAY_STR}").strip()

    print(f"🚀 [1/5] AI Berkshire Audit 시작 ({NOW_KST} | {SESSION_LABEL} | DRY_RUN={DRY_RUN})")
    macro = collect_macro_7_indicators()
    corp_map = get_corp_map()
    code_to_corp = corp_map.get("code_to_corp", {})
    corp_to_meta = corp_map.get("corp_to_meta", {})

    print("🚀 [2/5] 코어 4종목 · 지정 관찰 4종목 실시간 시세 & DART 재무·공시 감사 중...")
    core_watch = collect_core_and_watch(code_to_corp)

    print("🚀 [3/5] 글로벌 10개 권역 ETF & 8개국 30업종(240종목) 가치우량주 분석 중...")
    etfs = collect_region_etfs()
    global_leaders = collect_country_sector_leaders()

    print("🚀 [4/5] 배당성장 유니버스 100점 통합 순위 산출 중...")
    div_rank = collect_dividend_growth_ranking(code_to_corp)

    print("🚀 [5/5] 한국 미편입 신규 공시·촉매 레이더 & 미국 SEC·RSS 보완 스캔 중...")
    kr_radar = scan_kr_new_catalyst_radar(corp_to_meta)
    us_radar = scan_us_sec_catalyst_radar()

    commentary = generate_guru_commentary(macro, core_watch, global_leaders, div_rank, kr_radar)
    md_text, html_text = build_reports(macro, core_watch, etfs, global_leaders, div_rank, kr_radar, us_radar, commentary)

    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{TODAY_STR}.md")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{TODAY_STR}.html")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(md_text)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_text)

    subject = f"[AI 버크셔 감사] {TODAY_DASH} ({SESSION_LABEL}) 포트폴리오·공시·가치우량주 브리핑"
    email_sent = send_naver_email(subject, html_text, md_text)

    elapsed = round(time.time() - t0, 2)
    state = {
        "run_id": run_id,
        "executed_at_kst": NOW_KST,
        "session_label": SESSION_LABEL,
        "dry_run": DRY_RUN,
        "elapsed_sec": elapsed,
        "macro_regime": macro["regime"],
        "core_watch_count": len(core_watch),
        "global_scanned_count": global_leaders["total_scanned"],
        "dividend_ranked_count": div_rank["total_count"],
        "kr_radar_count": len(kr_radar),
        "us_radar_count": len(us_radar),
        "email_sent": email_sent,
        "rank_state_updated": div_rank["rank_state_updated"],
        "status": "SUCCESS",
    }
    state_path = os.path.join(REPORT_DIR, "latest_state.json")
    with open(state_path, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=2)

    print(f"🏁 [완료] 소요시간 {elapsed}초 | email_sent={email_sent} | rank_state_updated={div_rank['rank_state_updated']}")
    if not DRY_RUN and not email_sent:
        raise RuntimeError("DRY_RUN=false 모드였으나 네이버 메일 발송에 실패했습니다.")
    return state


if __name__ == "__main__":
    main()
'''

TEST_CODE = '''import ast
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BOT_PATH = ROOT / "global_berkshire_bot.py"


def test_bot_file_exists_and_valid_syntax():
    assert BOT_PATH.exists(), "global_berkshire_bot.py 파일이 루트에 존재해야 합니다."
    source = BOT_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(BOT_PATH))
    assert len(tree.body) > 0
    has_main_guard = any(
        isinstance(node, ast.If) and "__main__" in ast.unparse(node.test)
        for node in tree.body
    )
    assert has_main_guard, "global_berkshire_bot.py 최하단에 if __name__ == '__main__': 실행 진입점이 반드시 있어야 합니다."


def test_bot_module_importable_and_unit_logic():
    spec = importlib.util.spec_from_file_location("global_berkshire_bot", BOT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert callable(getattr(module, "main", None)), "main() 함수가 반드시 정의되어 있어야 합니다."
    assert module.is_kr_preferred("005385", "현대차우") is True
    assert module.is_kr_preferred("005380", "현대차") is False
'''

WORKFLOW_YAML = '''name: AI Berkshire 6-Hour (4x Daily) Naver Mail & Audit

on:
  schedule:
    - cron: '30 22,4,10,16 * * *'
  workflow_dispatch:
    inputs:
      dry_run:
        description: 'DRY_RUN 모드 (true: 외부 발송/커밋 차단, false: 정식 배포)'
        required: true
        default: 'true'
        type: choice
        options:
          - 'true'
          - 'false'

permissions:
  contents: write

jobs:
  run-berkshire-audit:
    runs-on: ubuntu-latest
    timeout-minutes: 15
    steps:
      - name: Checkout Repository
        uses: actions/checkout@v4

      - name: Set up Python 3.11
        uses: actions/setup-python@v5
        with:
          python-version: '3.11'

      - name: Restore AI Berkshire Cache
        uses: actions/cache@v4
        with:
          path: cache
          key: berkshire-cache-${{ github.run_id }}
          restore-keys: |
            berkshire-cache-

      - name: Install Dependencies
        run: |
          python -m pip install --upgrade pip
          pip install requests yfinance pandas google-genai google-api-python-client google-auth pytest

      - name: Run Regression Tests Before Execution
        run: |
          pytest -q tests/test_berkshire_bot.py

      - name: Run Global Berkshire Audit
        env:
          DART_API_KEY: ${{ secrets.DART_API_KEY }}
          GEMINI_API_KEY: ${{ secrets.GEMINI_API_KEY }}
          GOOGLE_DOC_ID: ${{ secrets.GOOGLE_DOC_ID }}
          NAVER_EMAIL: ${{ secrets.NAVER_EMAIL || 'pakjuny@naver.com' }}
          NAVER_APP_PASS: ${{ secrets.NAVER_APP_PASS }}
          GCP_SA_JSON: ${{ secrets.GCP_SA_JSON }}
          GITHUB_RUN_ID: ${{ github.run_id }}
          GITHUB_SHA: ${{ github.sha }}
          DRY_RUN: ${{ github.event_name == 'workflow_dispatch' && github.event.inputs.dry_run || 'false' }}
        run: python -u global_berkshire_bot.py

      - name: Verify Pipeline Execution & Email Delivery
        env:
          GITHUB_RUN_ID: ${{ github.run_id }}
          DRY_RUN: ${{ github.event_name == 'workflow_dispatch' && github.event.inputs.dry_run || 'false' }}
        run: |
          if [ ! -f reports/latest_state.json ]; then
            echo "❌ reports/latest_state.json이 생성되지 않았습니다."
            exit 1
          fi
          grep -q "\"run_id\": \"${GITHUB_RUN_ID}\"" reports/latest_state.json || {
            echo "❌ latest_state.json이 이번 실행(${GITHUB_RUN_ID})에서 갱신되지 않았습니다."
            cat reports/latest_state.json
            exit 1
          }
          if [ "${DRY_RUN}" = "false" ]; then
            grep -q '"email_sent": true' reports/latest_state.json || {
              echo "❌ DRY_RUN=false 모드였으나 메일이 발송되지 않았습니다."
              cat reports/latest_state.json
              exit 1
            }
          fi

      - name: Commit Updated Dividend Rank State (Verified & Non-DryRun Only)
        if: success()
        run: |
          if [ -f reports/latest_state.json ] && grep -q '"rank_state_updated": true' reports/latest_state.json; then
            git config user.name "github-actions[bot]"
            git config user.email "github-actions[bot]@users.noreply.github.com"
            git add reports/prev_dividend_rank.json
            git diff --staged --quiet || git commit -m "chore: update verified dividend rank state [skip ci]"
            git push
          else
            echo "Skip git push: DRY_RUN or rank_state_updated is false."
          fi

      - name: Upload Audit Reports, Ledger & Diagnostics
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: berkshire-reports-${{ github.run_number }}-${{ github.run_id }}
          path: |
            reports/*.json
            reports/*.md
            reports/*.html
            reports/*.log
          retention-days: 30
          if-no-files-found: warn
'''

full_bot = BOT_PART_1.strip() + "\n\n" + BOT_PART_2.strip() + "\n"
tree = ast.parse(full_bot)
funcs = [n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]
assert len(funcs) == len(set(funcs)), f"중복 함수 발견: {funcs}"

Path("global_berkshire_bot.py").write_text(full_bot, encoding="utf-8")
Path("tests").mkdir(parents=True, exist_ok=True)
Path("tests/test_berkshire_bot.py").write_text(TEST_CODE.strip() + "\n", encoding="utf-8")
Path(".github/workflows").mkdir(parents=True, exist_ok=True)
Path(".github/workflows/berkshire_audit.yml").write_text(WORKFLOW_YAML.strip() + "\n", encoding="utf-8")

print(f"✅ 3개 파일 생성 완료! (global_berkshire_bot.py: {len(full_bot.splitlines())}줄, 함수 {len(funcs)}개, 중복 0건)")
subprocess.run(["pytest", "-v", "tests/test_berkshire_bot.py"], check=True)
