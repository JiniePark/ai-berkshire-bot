#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Global Portfolio & Disclosure Audit Pipeline (v8.0 통합 개편본)
- [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백, 1D/1W/1M/6M) & OpenDART 기업코드 일일캐시 병렬 로드
- [2/5] 코어 보유 4종목 고정 정밀 점검(.KS/.KQ 자동판별, DART 공시·Red Flag 감시)
- [3/5] 글로벌 10개 권역 ETF & 8개국(미국 포함) 30업종 시총 대표주(240종목) 전수 분석 · 글로벌/아시아 Top 10 산출
- [4/5] 배당성장주 83+종목 전체 순위화 · 코어 제외 투자 우선순위 Top 6 자동 선발 (동적 판단기준·근거 하단 명시)
- [5/5] 한·미 전 시장 공시 레이더 5단계 기간(현재 1D · 1M · 3M · 6M · 1Y) 증분 누적 스캔 & 4색 인라인 HTML 메일 발송
"""

import os
import re
import io
import sys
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
# 0. yfinance SQLite 캐시 잠금 방지 및 로거 억제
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

D1_STR = (NOW_DT - timedelta(days=1)).strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
D180_STR = (NOW_DT - timedelta(days=180)).strftime("%Y%m%d")
D365_STR = (NOW_DT - timedelta(days=365)).strftime("%Y%m%d")

D1_DASH = (NOW_DT - timedelta(days=1)).strftime("%Y-%m-%d")
D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
D90_DASH = (NOW_DT - timedelta(days=90)).strftime("%Y-%m-%d")
D180_DASH = (NOW_DT - timedelta(days=180)).strftime("%Y-%m-%d")
D365_DASH = (NOW_DT - timedelta(days=365)).strftime("%Y-%m-%d")

DART_API_KEY = (os.getenv("DART_API_KEY") or "").strip()
GEMINI_API_KEY = (os.getenv("GEMINI_API_KEY") or "").strip()

NAVER_EMAIL = (os.getenv("NAVER_EMAIL") or os.getenv("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PASS = (os.getenv("NAVER_APP_PASS") or os.getenv("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = (os.getenv("RECEIVER_EMAIL") or NAVER_EMAIL or "pakjuny@naver.com").strip()

GOOGLE_DOC_ID = (os.getenv("GOOGLE_DOC_ID") or "").strip()
GCP_SA_JSON = (os.getenv("GCP_SA_JSON") or "").strip()
DRY_RUN = (os.getenv("DRY_RUN") or "false").strip().lower() in ("1", "true", "yes")
RUN_MODE = (os.getenv("RUN_MODE") or "daily").strip().lower()

# 선택 옵션: 배당 스코어링 프로파일 수동 지정 (AUTO / DEFENSIVE_VALUE / BALANCED_GROWTH / QUALITY_COMPOUND)
SCORING_PROFILE = (os.getenv("SCORING_PROFILE") or "AUTO").strip().upper()
# 선택 옵션: 최초 1회 1년 치 DART 공시 분할 부트스트랩 실행 여부
RADAR_BOOTSTRAP_1Y = (os.getenv("RADAR_BOOTSTRAP_1Y") or "false").strip().lower() in ("1", "true", "yes")

CACHE_DIR = "cache"
REPORT_DIR = "reports"
DART_API_BASE = "https://opendart.fss.or.kr/api"
SEC_USER_AGENT = os.getenv("SEC_USER_AGENT", "AIBerkshireAuditBot/8.0 (contact: pakjuny@naver.com)")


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
    s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; AIBerkshireBot/8.0)"})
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


# ==============================================================================
# 2. 마스터 유니버스 정의
#    - 코어 보유 4종목 고정 유지 (CORE_HOLDINGS)
#    - 기존 지정 관찰 4종목은 배당성장주 유니버스(83+종목)에 통합하여 경쟁 순위화 후 Top 6 산출
# ==============================================================================
CORE_HOLDINGS = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유",   "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},
}

LEGACY_WATCH_CODES = {"078000", "036560", "015360", "036530"}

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

DEFAULT_COUNTRY_SECTOR_LEADERS = {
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
        ("자동차·모빌리티", "TSLA", "Tesla"), ("2차전지·배터리", "ALB", "Albemarle"),
        ("조선·해양", "HII", "Huntington Ingalls"), ("방위산업", "RTX", "RTX Corp"),
        ("전력기기·원전", "GEV", "GE Vernova"), ("철강·비철금속", "FCX", "Freeport-McMoRan"),
        ("화학·정유", "XOM", "Exxon Mobil"), ("바이오·헬스케어", "LLY", "Eli Lilly"),
        ("은행·금융지주", "JPM", "JPMorgan Chase"), ("증권·보험", "BRK-B", "Berkshire Hathaway"),
        ("통신서비스", "TMUS", "T-Mobile US"), ("유틸리티·전력", "NEE", "NextEra Energy"),
        ("음식료·필수소비", "PG", "Procter & Gamble"), ("화장품·뷰티", "EL", "Estee Lauder"),
        ("엔터·미디어", "NFLX", "Netflix"), ("해운·물류", "UPS", "United Parcel Service"),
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

# 배당성장주 유니버스 83종목 (기존 81종목 + 기존 지정 관찰 4종목 완전 통합)
DEFAULT_DIVIDEND_WATCHLIST = [
    {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "is_preferred": False},
    {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "is_preferred": True},
    {"ticker": "005387", "name": "현대차2우B", "market": "KR", "sector": "자동차", "is_preferred": True},
    {"ticker": "000270", "name": "기아", "market": "KR", "sector": "자동차", "is_preferred": False},
    {"ticker": "012330", "name": "현대모비스", "market": "KR", "sector": "자동차부품", "is_preferred": False},
    {"ticker": "005930", "name": "삼성전자", "market": "KR", "sector": "반도체", "is_preferred": False},
    {"ticker": "005935", "name": "삼성전자우", "market": "KR", "sector": "반도체", "is_preferred": True},
    {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "가전·전장", "is_preferred": False},
    {"ticker": "066575", "name": "LG전자우", "market": "KR", "sector": "가전·전장", "is_preferred": True},
    {"ticker": "051910", "name": "LG화학", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "051915", "name": "LG화학우", "market": "KR", "sector": "화학", "is_preferred": True},
    {"ticker": "003550", "name": "LG", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "003555", "name": "LG우", "market": "KR", "sector": "지주", "is_preferred": True},
    {"ticker": "011780", "name": "금호석유", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "011785", "name": "금호석유우", "market": "KR", "sector": "화학", "is_preferred": True},
    {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "화학", "is_preferred": False},
    {"ticker": "120115", "name": "코오롱인더우", "market": "KR", "sector": "화학", "is_preferred": True},
    {"ticker": "078930", "name": "GS", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "078935", "name": "GS우", "market": "KR", "sector": "지주", "is_preferred": True},
    {"ticker": "001040", "name": "CJ", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "001045", "name": "CJ우", "market": "KR", "sector": "지주", "is_preferred": True},
    {"ticker": "00104K", "name": "CJ4우(전환)", "market": "KR", "sector": "지주", "is_preferred": True},
    {"ticker": "034730", "name": "SK", "market": "KR", "sector": "지주", "is_preferred": False},
    {"ticker": "03473K", "name": "SK우", "market": "KR", "sector": "지주", "is_preferred": True},
    {"ticker": "096770", "name": "SK이노베이션", "market": "KR", "sector": "정유·배터리", "is_preferred": False},
    {"ticker": "096775", "name": "SK이노베이션우", "market": "KR", "sector": "정유·배터리", "is_preferred": True},
    {"ticker": "000810", "name": "삼성화재", "market": "KR", "sector": "보험", "is_preferred": False},
    {"ticker": "000815", "name": "삼성화재우", "market": "KR", "sector": "보험", "is_preferred": True},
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
    {"ticker": "078000", "name": "텔코웨어", "market": "KR", "sector": "통신SW·특수상황", "is_preferred": False},
    {"ticker": "036560", "name": "KZ정밀", "market": "KR", "sector": "기계·고배당", "is_preferred": False},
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

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "처분결과")


def load_country_sector_leaders(filepath="universe_240_leaders.json"):
    """외부 JSON 마스터 파일이 존재하면 시총·업종 대표주 변경 사항을 즉시 반영"""
    if os.path.exists(filepath):
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and data:
                return data, f"외부 마스터 파일({filepath}) 동적 반영"
        except Exception:
            pass
    return DEFAULT_COUNTRY_SECTOR_LEADERS, "기본 내장 8개국×30업종 마스터 (플랫폼 정량기준)"


def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    """기본 83종목 + 외부 JSON 추가 기업을 중복 없이 병합 로드 (향후 지속 확장 대응)"""
    merged = {item["ticker"]: dict(item) for item in DEFAULT_DIVIDEND_WATCHLIST}
    source_note = f"기본 마스터({len(merged)}종목)"
    if os.path.exists(filepath):
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            ext_list = data.get("watchlist", []) if isinstance(data, dict) else (data if isinstance(data, list) else [])
            added = 0
            for item in ext_list:
                tkr = str(item.get("ticker", "")).strip()
                if tkr:
                    if tkr not in merged:
                        added += 1
                    merged[tkr] = dict(item)
            source_note = f"기본 마스터 + 외부 확장파일({filepath}, 신규 +{added}종목) = 총 {len(merged)}종목"
        except Exception:
            pass
    return list(merged.values()), source_note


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

        results.append({
            "code": code,
            "name": label,
            "source": source,
            **stats,
        })

    vix_val = next((x["latest"] for x in results if x["code"] == "VIXCLS"), None)
    hy_val = next((x["latest"] for x in results if x["code"] == "BAMLH0A0HYM2"), None)
    regime = "NEUTRAL (중립·선별 대응)"
    regime_code = "NEUTRAL"
    if vix_val is not None and hy_val is not None:
        if vix_val >= 25.0 or hy_val >= 4.5:
            regime = "RISK-OFF (위험회피·현금/초저PBR 방어)"
            regime_code = "RISK-OFF"
        elif vix_val <= 18.0 and hy_val <= 3.5:
            regime = "RISK-ON (위험선호·배당성장/주주환원 확대)"
            regime_code = "RISK-ON"

    return {
        "regime": regime,
        "regime_code": regime_code,
        "degraded_count": degraded,
        "indicators": results,
    }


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
# 4. [2/5] 시세·재무·공시 수집 헬퍼 (.KS/.KQ 자동 판별 + 네이버금융 보조)
# ==============================================================================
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
    sc = str(stock_code or "").strip()
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    if not sc:
        return out
    try:
        url = f"https://m.stock.naver.com/api/stock/{sc}/basic"
        r = HTTP.get(url, headers={"Referer": "https://m.stock.naver.com/"}, timeout=6)
        if r.status_code == 200:
            data = r.json()
            out["price"] = parse_num(data.get("closePrice"))
            out["chg_pct"] = parse_num(data.get("fluctuationsRatio"))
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
        dy_raw = info.get("dividendYield") or info.get("trailingAnnualDividendYield")
        if dy_raw is not None:
            dy_f = float(dy_raw)
            out["div_yield_pct"] = safe_round(dy_f * 100.0 if dy_f < 1.0 else dy_f, 2)
        pr_raw = info.get("payoutRatio")
        if pr_raw is not None:
            out["payout_ratio_pct"] = safe_round(float(pr_raw) * 100.0, 2)
        out["market_cap"] = info.get("marketCap")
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


def collect_core_holdings(code_to_corp: dict):
    """코어 보유 4종목 고정 정밀 점검 (ROE·6M 수익률 포함 전체 지표 수집)"""
    def _fetch_core(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            alt_sym, _ = fetch_kr_yf_safe(sc)
            if alt_sym:
                yf_m = fetch_yf_metrics(alt_sym)

        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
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
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "per": rt["per"] or yf_m["per"],
            "pbr": rt["pbr"] or yf_m["pbr"],
            "roe_pct": yf_m["roe_pct"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "has_red_flag": len(red_flags) > 0,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": disc[0] if disc else None,
        }

    with ThreadPoolExecutor(max_workers=4) as ex:
        return list(ex.map(_fetch_core, CORE_HOLDINGS.items()))


# ==============================================================================
# 5. [3/5] 글로벌 10개 권역 ETF & 8개국(미국 포함) 30업종 대표주(240종목) 전수 분석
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


def _score_sector_leader_platform(row: dict) -> float:
    """
    240종목 플랫폼(Yahoo Finance) 정량 종합 점수:
    - 1M/6M 추세 모멘텀 + ROE·배당·밸류에이션 균형 산출 (공시 원문 미연동 정량기준)
    """
    r1m = row.get("ret_1m_pct")
    r6m = row.get("ret_6m_pct")
    roe = row.get("roe_pct")
    dy = row.get("div_yield_pct")
    pbr = row.get("pbr")

    s = 0.0
    if r1m is not None:
        s += max(-15.0, min(25.0, r1m)) * 0.45
    if r6m is not None:
        s += max(-20.0, min(40.0, r6m)) * 0.25
    if roe is not None and roe > 0:
        s += min(10.0, roe * 0.35)
    if dy is not None and dy > 0:
        s += min(6.0, dy * 1.2)
    if pbr is not None and 0 < pbr <= 1.5:
        s += 3.0
    return safe_round(s, 2) or 0.0


def collect_country_sector_leaders(leaders_dict: dict, source_note: str):
    """8개국(KR, US, CN, JP, TW, HK, VN, IN) x 30개 업종 대표주(240종목) 전수 분석"""
    tasks = []
    for country, rows in leaders_dict.items():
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
            "data_basis": "플랫폼 정량기준(Yahoo Finance 시세·멀티플 · 현지공시 미연동)",
        }
        row["platform_score"] = _score_sector_leader_platform(row)
        return row

    with ThreadPoolExecutor(max_workers=14) as ex:
        all_rows = list(ex.map(_fetch_leader, tasks))

    by_country = {}
    for row in all_rows:
        by_country.setdefault(row["country"], []).append(row)

    summary = []
    for country in ("US", "KR", "CN", "JP", "TW", "HK", "VN", "IN"):
        rows = by_country.get(country, [])
        if not rows:
            continue
        r1m = [x["ret_1m_pct"] for x in rows if x["ret_1m_pct"] is not None]
        r6m = [x["ret_6m_pct"] for x in rows if x["ret_6m_pct"] is not None]
        up_cnt = sum(1 for v in r1m if v > 0)
        sorted_1m = sorted([x for x in rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        top3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[:3]]
        bot3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[-3:]]
        summary.append({
            "country": country,
            "total_sectors": len(rows),
            "valid_price_count": sum(1 for x in rows if x["price"] is not None),
            "up_1m_count": up_cnt,
            "avg_ret_1m_pct": safe_round(sum(r1m) / len(r1m), 2) if r1m else None,
            "avg_ret_6m_pct": safe_round(sum(r6m) / len(r6m), 2) if r6m else None,
            "top3_1m": top3,
            "bottom3_1m": bot3,
        })

    valid_rows = [x for x in all_rows if x["price"] is not None]
    global_top10 = sorted(valid_rows, key=lambda x: (x["platform_score"], x["ret_1m_pct"] or -999), reverse=True)[:10]
    asia_top10 = sorted(
        [x for x in valid_rows if x["country"] != "US"],
        key=lambda x: (x["platform_score"], x["ret_1m_pct"] or -999),
        reverse=True,
    )[:10]

    return {
        "classification_basis": (
            f"[분류·데이터 출처 명시] {source_note} | "
            "본 240종목 Top 10은 현지 공시 원문이 아닌 플랫폼(Yahoo Finance)의 주가 수익률(1M·6M) 및 "
            "재무 멀티플(ROE·배당·PBR) 정량 스코어 기준으로 산출되었으며, 미국(US) 30종목이 정상 포함되었습니다."
        ),
        "summary": summary,
        "global_top10": global_top10,
        "asia_top10": asia_top10,
    }


# ==============================================================================
# 6. [4/5] 배당성장주 83+종목 전체 순위화 & 투자 우선순위 Top 6 자동 선발
#          (집계 시마다 판단기준·우선 지표 근거를 순위표 하단에 동적 명시)
# ==============================================================================
def _resolve_scoring_profile(regime_code: str) -> dict:
    """거시 국면 또는 환경변수(SCORING_PROFILE)에 따른 동적 배점 프로파일 결정"""
    mode = SCORING_PROFILE
    if mode == "AUTO":
        if regime_code == "RISK-OFF":
            mode = "DEFENSIVE_VALUE"
        elif regime_code == "RISK-ON":
            mode = "QUALITY_COMPOUND"
        else:
            mode = "BALANCED_GROWTH"

    profiles = {
        "DEFENSIVE_VALUE": {
            "profile_name": "방어적 안전마진 우선형 (RISK-OFF 국면 연동)",
            "weights": {"div": 10.0, "val": 13.0, "roe": 4.0, "mom": 3.0},
            "priority_summary": "1순위: 저PBR·저PER 자산 안전마진(13점) > 2순위: 현금 시가배당률(10점) > 3순위: ROE·하방눌림목(7점)",
            "rationale": (
                "변동성(VIX) 또는 하이일드 스프레드 경계 구간에서는 멀티플 수축 방어가 최우선이므로, "
                "청산가치 대비 저평가(PBR≤0.8배) 및 이익수익률(저PER) 비중을 13점으로 상향하고 현금배당 방어력을 차순위로 반영했습니다."
            ),
        },
        "BALANCED_GROWTH": {
            "profile_name": "배당수익·안전마진 균형형 (NEUTRAL 국면 연동)",
            "weights": {"div": 12.0, "val": 10.0, "roe": 5.0, "mom": 3.0},
            "priority_summary": "1순위: 시가배당률(12점) > 2순위: 저PBR·저PER 안전마진(10점) > 3순위: ROE 수익성(5점)·눌림목 이격(3점)",
            "rationale": (
                "중립 거시 국면에서는 재투자 복리 원천인 시가배당률(12점, 6% 이상 만점)을 최우선으로 두고, "
                "저PBR·저PER 밸류에이션 안전마진(10점)과 자본효율성(ROE 5점)을 결합해 배당 지속성과 리레이팅 여력을 동시 평가했습니다."
            ),
        },
        "QUALITY_COMPOUND": {
            "profile_name": "자본효율(ROE)·배당복리 확장형 (RISK-ON 국면 연동)",
            "weights": {"div": 11.0, "val": 8.0, "roe": 8.0, "mom": 3.0},
            "priority_summary": "1순위: 시가배당률(11점) · ROE 자본수익성(8점) > 2순위: 적정 밸류에이션(8점) > 3순위: 눌림목 진입여력(3점)",
            "rationale": (
                "위험선호 확장 국면에서는 단순 저PBR보다 본업 이익 성장과 배당 증액 여력을 결정하는 ROE(8점) 가중치를 상향하여, "
                "배당수익률(11점)과 복리 성장성이 검증된 우량 배당성장주가 상위 우선순위에 배치되도록 설정했습니다."
            ),
        },
    }
    return profiles.get(mode, profiles["BALANCED_GROWTH"])


def _score_dividend_item(item: dict, profile: dict) -> dict:
    w = profile["weights"]
    dy = item.get("div_yield_pct") or 0.0
    pbr = item.get("pbr")
    per = item.get("per")
    roe = item.get("roe_pct") or 0.0
    r6m = item.get("ret_6m_pct")

    # 1) 배당 매력도 (기준 6% 이상 만점)
    s_div = min(w["div"], max(0.0, (dy / 6.0) * w["div"]))

    # 2) 밸류에이션 안전마진 (PBR 60% : PER 40% 비율 배분)
    w_pbr = w["val"] * 0.6
    w_per = w["val"] * 0.4
    s_pbr = 0.0
    if pbr is not None and pbr > 0:
        if pbr <= 0.4:
            s_pbr = w_pbr
        elif pbr <= 0.8:
            s_pbr = w_pbr * 0.75
        elif pbr <= 1.3:
            s_pbr = w_pbr * 0.42
    s_per = 0.0
    if per is not None and per > 0:
        if per <= 8.0:
            s_per = w_per
        elif per <= 13.0:
            s_per = w_per * 0.65
        elif per <= 18.0:
            s_per = w_per * 0.25
    s_val = s_pbr + s_per

    # 3) 수익성(ROE, 기준 15% 이상 만점)
    s_prof = min(w["roe"], max(0.0, (roe / 15.0) * w["roe"]))

    # 4) 눌림목 이격 여력
    if r6m is not None and -25.0 <= r6m <= 5.0:
        s_mom = w["mom"]
    elif r6m is not None:
        s_mom = w["mom"] * 0.5
    else:
        s_mom = w["mom"] * 0.3

    total_30 = safe_round(s_div + s_val + s_prof + s_mom, 1)
    item["score_30"] = total_30
    item["score_breakdown"] = (
        f"배당{safe_round(s_div,1)}/가치{safe_round(s_val,1)}/ROE{safe_round(s_prof,1)}/이격{safe_round(s_mom,1)}"
    )
    return item


def build_dividend_universe_scored(watchlist: list, watchlist_note: str, core_cache: dict, regime_code: str):
    profile = _resolve_scoring_profile(regime_code)

    def _eval_div(w):
        tkr = w["ticker"]
        mkt = w.get("market", "KR")
        is_core = tkr in CORE_HOLDINGS
        is_legacy_watch = tkr in LEGACY_WATCH_CODES
        status_tag = "코어보유(유지)" if is_core else ("기존지정관찰" if is_legacy_watch else "유니버스후보")

        if mkt == "KR" and tkr in core_cache:
            c = core_cache[tkr]
            return {
                "ticker": tkr,
                "name": w["name"],
                "market": mkt,
                "sector": w.get("sector", ""),
                "is_preferred": w.get("is_preferred", False),
                "is_core": is_core,
                "is_legacy_watch": is_legacy_watch,
                "status_tag": status_tag,
                "price": c["price"],
                "per": c["per"],
                "pbr": c["pbr"],
                "roe_pct": c.get("roe_pct"),
                "div_yield_pct": c["div_yield_pct"],
                "ret_1m_pct": c["ret_1m_pct"],
                "ret_6m_pct": c.get("ret_6m_pct"),
            }

        if mkt == "KR":
            rt = fetch_kr_realtime(tkr)
            m = fetch_yf_metrics(f"{tkr}.KS")
            if m["price"] is None:
                m = fetch_yf_metrics(f"{tkr}.KQ")
            return {
                "ticker": tkr,
                "name": w["name"],
                "market": mkt,
                "sector": w.get("sector", ""),
                "is_preferred": w.get("is_preferred", False),
                "is_core": is_core,
                "is_legacy_watch": is_legacy_watch,
                "status_tag": status_tag,
                "price": rt["price"] or m["price"],
                "per": rt["per"] or m["per"],
                "pbr": rt["pbr"] or m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else m["div_yield_pct"],
                "ret_1m_pct": m["ret_1m_pct"],
                "ret_6m_pct": m["ret_6m_pct"],
            }
        else:
            m = fetch_yf_metrics(tkr)
            return {
                "ticker": tkr,
                "name": w["name"],
                "market": mkt,
                "sector": w.get("sector", ""),
                "is_preferred": w.get("is_preferred", False),
                "is_core": is_core,
                "is_legacy_watch": is_legacy_watch,
                "status_tag": status_tag,
                "price": m["price"],
                "per": m["per"],
                "pbr": m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": m["div_yield_pct"],
                "ret_1m_pct": m["ret_1m_pct"],
                "ret_6m_pct": m["ret_6m_pct"],
            }

    with ThreadPoolExecutor(max_workers=12) as ex:
        raw_list = list(ex.map(_eval_div, watchlist))

    scored = [_score_dividend_item(x, profile) for x in raw_list]
    scored.sort(key=lambda x: (x["score_30"] or 0.0, x["div_yield_pct"] or 0.0), reverse=True)

    os.makedirs(CACHE_DIR, exist_ok=True)
    hist_path = os.path.join(CACHE_DIR, "dividend_rank_history.json")
    prev_ranks = {}
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                prev_ranks = json.load(f)
        except Exception:
            prev_ranks = {}

    curr_ranks = {}
    for idx, item in enumerate(scored, 1):
        tkr = item["ticker"]
        item["overall_rank"] = idx
        curr_ranks[tkr] = idx
        if tkr not in prev_ranks:
            item["rank_display"] = f"{idx} (NEW)"
        else:
            diff = prev_ranks[tkr] - idx
            item["rank_display"] = f"{idx} (+{diff})" if diff > 0 else (f"{idx} ({diff})" if diff < 0 else f"{idx} (0)")

    if not DRY_RUN and curr_ranks:
        try:
            with open(hist_path, "w", encoding="utf-8") as f:
                json.dump(curr_ranks, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    # 코어 보유 4종목을 제외한 나머지 배당성장 유니버스(기존 지정 관찰 4종목 포함)에서 투자 우선순위 Top 6 선발
    non_core_candidates = [x for x in scored if not x["is_core"]]
    top6_priority = []
    for p_idx, item in enumerate(non_core_candidates[:6], 1):
        rec = dict(item)
        rec["priority_rank"] = p_idx
        top6_priority.append(rec)

    criteria_footer = (
        f"[집계 판단기준 및 우선 지표 근거 | 기준시각: {NOW_KST}]\n"
        f"- 적용 스코어링 모델: {profile['profile_name']} (유니버스 구성: {watchlist_note})\n"
        f"- 지표별 배점 비중 (30점 만점): {profile['priority_summary']}\n"
        f"- 선정 근거: {profile['rationale']}\n"
        f"- 운영 원칙: 코어 보유 4종목은 기존 비중 밴드를 유지하며, 코어를 제외한 전체 유니버스 순위 상위 1~6위를 "
        f"'투자 우선순위 Top 6'로 자동 산출합니다. (매 집계 시 거시 국면 및 리밸런싱 목적에 따라 판단기준과 배점 근거는 변경될 수 있습니다.)"
    )

    return {
        "total_count": len(scored),
        "watchlist_note": watchlist_note,
        "profile": profile,
        "top6_priority": top6_priority,
        "all_ranked": scored,
        "criteria_footer": criteria_footer,
    }


# ==============================================================================
# 7. [4/5] 한·미 전 시장 공시 레이더 (현재 1D · 1M · 3M · 6M · 1Y 증분 누적 스캔)
# ==============================================================================
def _classify_trigger_weight(report_nm: str):
    if any(k in report_nm for k in ("공개매수", "소각", "기업가치제고")):
        return 4, "자사주소각/밸류업/공개매수 (4점)"
    if "대량보유" in report_nm or "최대주주변경" in report_nm:
        return 3, "지분변동/행동주의/최대주주 (3점)"
    if "배당" in report_nm or "자기주식" in report_nm:
        return 3, "배당/자사주취득 (3점)"
    return 2, "대규모수주/단일판매 (2점)"


def _load_json_cache(path: str, default_val):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return default_val


def _save_json_cache(path: str, data):
    if DRY_RUN:
        return
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
    except Exception:
        pass


def scan_kr_new_radar(excluded_codes: set):
    """
    한국 OpenDART 전 상장법인 공시 레이더 (현재 1D · 1M · 3M · 6M · 1Y):
    - 매 실행 시 최근 구간을 증분 수집하여 cache/radar_history_kr.json에 누적 보관
    - RADAR_BOOTSTRAP_1Y=true 설정 시 최근 1년(365일)을 90일 단위로 분할 초기 적재
    """
    windows_empty = {"1D": [], "1M": [], "3M": [], "6M": [], "1Y": []}
    if not DART_API_KEY:
        return {"windows": windows_empty, "coverage_note": "DART_API_KEY 미설정"}

    cache_file = os.path.join(CACHE_DIR, "radar_history_kr.json")
    store = _load_json_cache(cache_file, {"events": {}, "oldest_dt": TODAY_STR})
    events_db = store.get("events", {})

    # 수집 구간 결정: 초기 부트스트랩(1Y) vs 일반 증분(최근 30일)
    if RADAR_BOOTSTRAP_1Y:
        fetch_ranges = [
            (D90_STR, TODAY_STR),
            (D180_STR, D90_STR),
            ((NOW_DT - timedelta(days=270)).strftime("%Y%m%d"), D180_STR),
            (D365_STR, (NOW_DT - timedelta(days=270)).strftime("%Y%m%d")),
        ]
        max_pages = 15
    else:
        fetch_ranges = [(D30_STR, TODAY_STR)]
        max_pages = 12

    for bgn_d, end_d in fetch_ranges:
        for page in range(1, max_pages + 1):
            try:
                res = HTTP.get(
                    f"{DART_API_BASE}/list.json",
                    params={
                        "crtfc_key": DART_API_KEY,
                        "bgn_de": bgn_d,
                        "end_de": end_d,
                        "page_no": page,
                        "page_count": 100,
                    },
                    timeout=12,
                ).json()
                if res.get("status") != "000":
                    break
                rows = res.get("list") or []
                if not rows:
                    break
                for d in rows:
                    sc = (d.get("stock_code") or "").strip()
                    cname = (d.get("corp_name") or "").strip()
                    if not re.match(r"^\d{6}$", sc) or sc in excluded_codes:
                        continue
                    if any(noise in cname for noise in ("스팩", "리츠", "맥쿼리", "펀드")):
                        continue
                    rnm = (d.get("report_nm") or "").strip()
                    rdt = (d.get("rcept_dt") or "").strip()
                    rno = (d.get("rcept_no") or "").strip()
                    if not rno or rdt < D365_STR:
                        continue
                    if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                        w_score, reason = _classify_trigger_weight(rnm)
                        events_db[rno] = {
                            "rno": rno,
                            "ticker": sc,
                            "name": cname,
                            "date": rdt,
                            "title": rnm,
                            "w_score": w_score,
                            "reason": reason,
                            "url": "https://dart.fss.or.kr/dsaf001/main.do?rcpNo=" + rno,
                        }
                if RADAR_BOOTSTRAP_1Y:
                    time.sleep(0.25)
            except Exception:
                break

    # 1년(365일) 초과 과거 데이터 정리
    events_db = {k: v for k, v in events_db.items() if v.get("date", "") >= D365_STR}
    all_dates = [v["date"] for v in events_db.values() if v.get("date")]
    oldest_dt = min(all_dates) if all_dates else TODAY_STR
    _save_json_cache(cache_file, {"events": events_db, "oldest_dt": oldest_dt})

    window_cutoffs = {
        "1D": D1_STR,
        "1M": D30_STR,
        "3M": D90_STR,
        "6M": D180_STR,
        "1Y": D365_STR,
    }

    windows_out = {}
    seen_rt = {}
    for win_label, cutoff in window_cutoffs.items():
        agg = {}
        for ev in events_db.values():
            rdt = ev.get("date", "")
            if rdt < cutoff:
                continue
            sc = ev["ticker"]
            rec = agg.setdefault(sc, {
                "ticker": sc,
                "name": ev["name"],
                "market": "KR",
                "event_cnt": 0,
                "score": 0,
                "catalyst_type": ev["reason"],
                "events": [],
            })
            # 최신 공시일수록 가중치 보너스 부여
            recency_mult = 2.0 if rdt >= D7_STR else (1.5 if rdt >= D30_STR else 1.0)
            rec["event_cnt"] += 1
            rec["score"] = safe_round(rec["score"] + ev["w_score"] * recency_mult, 1)
            rec["events"].append(ev)

        ranked = sorted(agg.values(), key=lambda x: (x["score"], x["event_cnt"]), reverse=True)[:5]
        for item in ranked:
            sc = item["ticker"]
            if sc not in seen_rt:
                seen_rt[sc] = fetch_kr_realtime(sc)
            item["metrics"] = seen_rt[sc]
            item["events"].sort(key=lambda x: x["date"], reverse=True)
            item["events"] = item["events"][:3]
        windows_out[win_label] = ranked

    return {
        "windows": windows_out,
        "coverage_note": f"누적 원장 보유기간: {oldest_dt} ~ {TODAY_STR} (총 {len(events_db)}건 유효 촉매 공시 색인)",
    }


def _load_sec_cik_to_ticker() -> dict:
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_file = os.path.join(CACHE_DIR, f"sec_cik_map_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    cik_map = {}
    try:
        r = HTTP.get(
            "https://www.sec.gov/files/company_tickers.json",
            headers={"User-Agent": SEC_USER_AGENT, "Accept": "application/json"},
            timeout=12,
        )
        if r.status_code == 200:
            raw = r.json()
            for _, v in raw.items():
                cik_str = str(v.get("cik_str", "")).zfill(10)
                tkr = str(v.get("ticker", "")).strip().upper()
                if cik_str and tkr:
                    cik_map[cik_str] = {"ticker": tkr, "title": v.get("title", tkr)}
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(cik_map, f, ensure_ascii=False)
    except Exception:
        pass
    return cik_map


def scan_us_new_radar(excluded_tickers: set):
    """
    미국 SEC EDGAR 전 시장 공시 레이더 (현재 1D · 1M · 3M · 6M · 1Y):
    1) SEC 실시간 Atom 피드 (1D 최신 공시)
    2) SEC EFTS 공식 검색 API (1M · 3M · 6M · 1Y 기간별 SC 13D / SC TO-T / 8-K) + 누적 캐시
    """
    cik_map = _load_sec_cik_to_ticker()
    cache_file = os.path.join(CACHE_DIR, "radar_history_us.json")
    store = _load_json_cache(cache_file, {"events": {}})
    events_db = store.get("events", {})

    # 1) SEC 실시간 Atom 피드 (최신 1D/주간)
    sec_forms = [("SC 13D", 4), ("SC TO-T", 5), ("8-K", 3)]
    for form_type, base_w in sec_forms:
        try:
            url = (
                "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
                f"&type={requests.utils.quote(form_type)}&company=&dateb=&owner=include&start=0&count=40&output=atom"
            )
            r = HTTP.get(url, headers={"User-Agent": SEC_USER_AGENT}, timeout=10)
            if r.status_code == 200 and "<entry>" in r.text:
                root = ET.fromstring(r.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for entry in root.findall("atom:entry", ns):
                    title_txt = entry.findtext("atom:title", default="", namespaces=ns)
                    updated_txt = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
                    link_el = entry.find("atom:link", ns)
                    href = link_el.attrib.get("href", "") if link_el is not None else ""
                    ciks = re.findall(r"\((\d{10})\)", title_txt)
                    if not ciks:
                        continue
                    meta = cik_map.get(ciks[-1])
                    if not meta:
                        continue
                    tkr = meta["ticker"]
                    if tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                        continue
                    ev_id = href or f"{tkr}_{form_type}_{updated_txt}"
                    events_db[ev_id] = {
                        "id": ev_id,
                        "ticker": tkr,
                        "name": meta["title"],
                        "date": updated_txt or TODAY_DASH,
                        "form": form_type,
                        "title": f"[{form_type}] {title_txt[:85]}",
                        "w_score": base_w,
                        "url": href,
                    }
        except Exception:
            continue

    # 2) SEC EFTS 공식 기간별 검색 API (1M · 3M · 6M · 1Y 보강)
    try:
        efts_url = (
            "https://efts.sec.gov/LATEST/search-index"
            f"?forms=SC%2013D,SC%20TO-T&startdt={D365_DASH}&enddt={TODAY_DASH}"
        )
        r_efts = HTTP.get(efts_url, headers={"User-Agent": SEC_USER_AGENT, "Accept": "application/json"}, timeout=12)
        if r_efts.status_code == 200:
            hits = (r_efts.json().get("hits") or {}).get("hits") or []
            for h in hits[:100]:
                src = h.get("_source") or {}
                f_dt = str(src.get("file_date") or "")[:10]
                form_t = str(src.get("form") or "SC 13D")
                ciks = src.get("ciks") or []
                if not ciks or f_dt < D365_DASH:
                    continue
                meta = cik_map.get(str(ciks[-1]).zfill(10))
                if not meta:
                    continue
                tkr = meta["ticker"]
                if tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                    continue
                adsh = str(src.get("adsh") or h.get("_id") or f"{tkr}_{f_dt}")
                events_db[adsh] = {
                    "id": adsh,
                    "ticker": tkr,
                    "name": meta["title"],
                    "date": f_dt,
                    "form": form_t,
                    "title": f"[{form_t}] SEC 지분·공개매수 공시 ({f_dt})",
                    "w_score": 5 if "TO" in form_t else 4,
                    "url": f"https://www.sec.gov/edgar/browse/?CIK={str(ciks[-1]).zfill(10)}",
                }
    except Exception:
        pass

    events_db = {k: v for k, v in events_db.items() if v.get("date", "") >= D365_DASH}
    _save_json_cache(cache_file, {"events": events_db})

    win_cutoffs = {
        "1D": D1_DASH,
        "1M": D30_DASH,
        "3M": D90_DASH,
        "6M": D180_DASH,
        "1Y": D365_DASH,
    }
    windows_out = {}
    seen_metrics = {}

    for win_label, cutoff in win_cutoffs.items():
        agg = {}
        for ev in events_db.values():
            dt_s = ev.get("date", "")
            if dt_s < cutoff:
                continue
            tkr = ev["ticker"]
            rec = agg.setdefault(tkr, {
                "ticker": tkr,
                "name": ev["name"],
                "market": "US",
                "source": "SEC_EDGAR",
                "event_cnt": 0,
                "score": 0,
                "events": [],
            })
            rec["event_cnt"] += 1
            rec["score"] += ev["w_score"]
            rec["events"].append(ev)

        ranked = sorted(agg.values(), key=lambda x: (x["score"], x["event_cnt"]), reverse=True)[:5]
        for item in ranked:
            tkr = item["ticker"]
            if tkr not in seen_metrics:
                seen_metrics[tkr] = fetch_yf_metrics(tkr)
            item["metrics"] = seen_metrics[tkr]
            item["events"].sort(key=lambda x: x["date"], reverse=True)
            item["events"] = item["events"][:3]
        windows_out[win_label] = ranked

    return {
        "windows": windows_out,
        "coverage_note": f"SEC EDGAR 누적 색인: 최근 1Y ({D365_DASH} ~ {TODAY_DASH}, 총 {len(events_db)}건)",
    }


# ==============================================================================
# 8. [5/5] AI 버크셔 4인 거장 + 감사관 리포트 생성 (503 재시도 + 무중단 정량 폴백)
# ==============================================================================
def _build_quantitative_fallback_report(payload: dict, last_err: Exception) -> str:
    macro = payload.get("macro_7", {})
    div_data = payload.get("dividend_universe", {})
    sec_data = payload.get("country_sector_240", {})

    lines = [
        "> **[시스템 자동 폴백 안내]** 현재 Gemini API 일시 과부하로 인해, "
        "수집된 실시간 정량 원장(JSON) 기반의 **무중단 감사 브리핑**으로 자동 대체 발송되었습니다.",
        f"> - 기준 시각: `{NOW_KST}` ({SESSION_LABEL}) / 사유: `{str(last_err)[:160]}`",
        "",
        f"## 1. [7대 거시지표 & 기관 국면 진단] — `{macro.get('regime', 'N/A')}`",
        "| 지표명 | 출처 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for ind in macro.get("indicators", []):
        lines.append(
            f"| {ind.get('name')} | {ind.get('source')} | {ind.get('latest')} | "
            f"{ind.get('chg_1d')} | {ind.get('chg_1w')} | {ind.get('chg_1m')} | {ind.get('chg_6m')} |"
        )

    lines.extend([
        "",
        "## 2. [코어 보유 4종목 (유지) & 배당성장 유니버스 투자 우선순위 Top 6]",
        "### (2-1) 코어 보유 4종목 정밀 점검표 (기존 보유 유지)",
        "| 구분 | 종목명(티커) | 목표밴드 | 현재가 | 1D | PER | PBR | 배당률 | 최신 공시/Red Flag |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for item in payload.get("core_holdings_4", []):
        latest_d = (item.get("latest_disclosure") or {}).get("report_nm", "특이공시 없음")
        rf_tag = " [RED FLAG 경보]" if item.get("has_red_flag") else ""
        lines.append(
            f"| {item.get('group')} | **{item.get('name')}** ({item.get('ticker')}) | {item.get('weight_band')} | "
            f"{item.get('price')} | {item.get('chg_1d_pct')}% | {item.get('per')} | {item.get('pbr')} | "
            f"{item.get('div_yield_pct')}% | {str(latest_d).replace('|', '·')}{rf_tag} |"
        )

    lines.extend([
        "",
        "### (2-2) 배당성장 유니버스(83+종목) 투자 우선순위 Top 6 (코어 제외 · 기존 관찰종목 포함 경쟁 산출)",
        "| 우선순위 | 전체순위(변동) | 구분 | 종목명(티커) | 시장 | 섹터 | PER | PBR | ROE(%) | 배당률(%) | 점수(세부) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for d in div_data.get("top6_priority", []):
        lines.append(
            f"| **{d.get('priority_rank')}순위** | {d.get('rank_display')} | {d.get('status_tag')} | "
            f"**{d.get('name')}** ({d.get('ticker')}) | {d.get('market')} | {d.get('sector')} | "
            f"{d.get('per')} | {d.get('pbr')} | {d.get('roe_pct')} | {d.get('div_yield_pct')} | "
            f"**{d.get('score_30')}** ({d.get('score_breakdown')}) |"
        )

    lines.extend([
        "",
        f"### (2-3) 배당성장 유니버스 전체 순위표 (총 {div_data.get('total_count', 0)}종목 전수 집계)",
        "| 순위(변동) | 구분 | 종목명(티커) | 시장 | 섹터 | 현재가 | PER | PBR | ROE(%) | 배당률(%) | 종합점수 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for d in div_data.get("all_ranked", []):
        lines.append(
            f"| {d.get('rank_display')} | {d.get('status_tag')} | **{d.get('name')}** ({d.get('ticker')}) | "
            f"{d.get('market')} | {d.get('sector')} | {d.get('price')} | {d.get('per')} | {d.get('pbr')} | "
            f"{d.get('roe_pct')} | {d.get('div_yield_pct')} | **{d.get('score_30')}** |"
        )

    for line in div_data.get("criteria_footer", "").splitlines():
        lines.append(f"> {line}")

    lines.extend([
        "",
        "## 3. [글로벌 10개 권역 ETF & 8개국(미국 포함) 30업종 대표주(240종목) Top 10]",
        f"> {sec_data.get('classification_basis', '')}",
        "",
        "### (3-1) 글로벌 8개국(미국 포함) 시총 대표주 종합 Top 10 (플랫폼 정량기준)",
        "| 순위 | 국가 | 업종 | 종목명(티커) | 현재가 | 1M(%) | 6M(%) | PER | PBR | ROE(%) | 종합점수 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for idx, r in enumerate(sec_data.get("global_top10", []), 1):
        lines.append(
            f"| {idx} | {r.get('country')} | {r.get('sector')} | **{r.get('name')}** ({r.get('ticker')}) | "
            f"{r.get('price')} | {r.get('ret_1m_pct')} | {r.get('ret_6m_pct')} | {r.get('per')} | "
            f"{r.get('pbr')} | {r.get('roe_pct')} | **{r.get('platform_score')}** |"
        )

    lines.extend([
        "",
        "### (3-2) 아시아 7개국(KR·CN·JP·TW·HK·VN·IN) 시총 대표주 Top 10 (플랫폼 정량기준)",
        "| 순위 | 국가 | 업종 | 종목명(티커) | 현재가 | 1M(%) | 6M(%) | PER | PBR | ROE(%) | 종합점수 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for idx, r in enumerate(sec_data.get("asia_top10", []), 1):
        lines.append(
            f"| {idx} | {r.get('country')} | {r.get('sector')} | **{r.get('name')}** ({r.get('ticker')}) | "
            f"{r.get('price')} | {r.get('ret_1m_pct')} | {r.get('ret_6m_pct')} | {r.get('per')} | "
            f"{r.get('pbr')} | {r.get('roe_pct')} | **{r.get('platform_score')}** |"
        )

    lines.extend([
        "",
        "### (3-3) 8개국 국가별 30업종 추세 요약 (미국 포함)",
        "| 국가 | 유효종목 | 1M상승업종 | 1M평균(%) | 6M평균(%) | 1M 상위 3업종 |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for s in sec_data.get("summary", []):
        lines.append(
            f"| **{s.get('country')}** | {s.get('valid_price_count')}/{s.get('total_sectors')} | "
            f"{s.get('up_1m_count')}개 | {s.get('avg_ret_1m_pct')} | {s.get('avg_ret_6m_pct')} | "
            f"{' · '.join(s.get('top3_1m') or [])} |"
        )

    kr_rad = payload.get("kr_new_radar", {})
    us_rad = payload.get("us_new_radar", {})
    lines.extend([
        "",
        "## 4. [한·미 전 시장 공시 레이더 — 현재(1D) · 1M · 3M · 6M · 1Y]",
        f"> - 한국 OpenDART: {kr_rad.get('coverage_note', '')}",
        f"> - 미국 SEC EDGAR: {us_rad.get('coverage_note', '')}",
        "",
        "### (4-1) 한국 전 상장사 기간별 핵심 촉매 포착 (상위 3종목씩)",
        "| 기간구분 | 순위 | 종목명(코드) | 공시건수 | 강도점수 | 핵심 촉매 유형 | 대표 공시 제목 |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ])
    for win in ("1D", "1M", "3M", "6M", "1Y"):
        rows = (kr_rad.get("windows") or {}).get(win, [])[:3]
        if not rows:
            lines.append(f"| **{win}** | - | 해당 기간 신규 포착 없음 | 0 | 0 | - | - |")
            continue
        for idx, k in enumerate(rows, 1):
            ev_title = (k.get("events") or [{}])[0].get("title", "N/A")
            lines.append(
                f"| **{win}** | {idx} | **{k.get('name')}** ({k.get('ticker')}) | {k.get('event_cnt')}건 | "
                f"**{k.get('score')}** | {k.get('catalyst_type')} | {str(ev_title).replace('|', '·')} |"
            )

    lines.extend([
        "",
        "### (4-2) 미국 SEC EDGAR 기간별 핵심 촉매 포착 (상위 3종목씩)",
        "| 기간구분 | 순위 | 종목명(티커) | 공시건수 | 강도점수 | 대표 공시 내역 |",
        "| --- | --- | --- | --- | --- | --- |",
    ])
    for win in ("1D", "1M", "3M", "6M", "1Y"):
        rows = (us_rad.get("windows") or {}).get(win, [])[:3]
        if not rows:
            lines.append(f"| **{win}** | - | 해당 기간 신규 포착 없음 | 0 | 0 | - |")
            continue
        for idx, u in enumerate(rows, 1):
            ev_title = (u.get("events") or [{}])[0].get("title", "N/A")
            lines.append(
                f"| **{win}** | {idx} | **{u.get('name')}** ({u.get('ticker')}) | {u.get('event_cnt')}건 | "
                f"**{u.get('score')}** | {str(ev_title).replace('|', '·')} |"
            )

    return "\n".join(lines)


def generate_ai_report(payload: dict) -> str:
    if not GEMINI_API_KEY or genai is None:
        return _build_quantitative_fallback_report(payload, RuntimeError("GEMINI_API_KEY 미설정"))

    client = genai.Client(api_key=GEMINI_API_KEY)
    safe_json = json.dumps(payload, ensure_ascii=False).replace(" | ", " · ")

    prompt = f"""
너는 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인의 거장으로 구성된 'AI 버크셔 투자감사위원회'이자 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 실시간 통합 원장(JSON)을 바탕으로 투자 의사결정용 종합 감사 리포트를 한국어 마크다운으로 작성하라.

[엄격 준수 규칙]:
1. 원장에 없는 숫자나 공시번호(`doc_id`)를 절대 지어내지 말고, 결측치는 `N/A`로 표기하라.
2. 모든 마크다운 표 셀 내부에는 절대 `|` 기호를 넣지 마라. (구분 필요 시 `·` 사용)
3. [코어 4종목 유지 및 투자 우선순위 Top 6 · 전체 순위표 의무]:
   - 코어 보유 4종목(`신대양제지`, `남화산업`, `동아지질`, `F&F홀딩스`)은 보유 유지 관점으로 정밀 점검하라.
   - `dividend_universe.top6_priority`에 산출된 **투자 우선순위 Top 6**와 `dividend_universe.all_ranked` **전체 83+종목 순위표**를 누락 없이 제시하고, 순위표 바로 하단에 `dividend_universe.criteria_footer`의 **이번 집계 판단기준 및 우선 지표 근거**를 원장 그대로 명시하라.
4. [8개국 240종목 데이터 출처 명시 및 미국 포함]:
   - `country_sector_240`의 글로벌 Top 10(미국 포함) 및 아시아 7개국 Top 10을 제시하되, 해당 순위가 현지 공시 원문이 아닌 **플랫폼(Yahoo Finance) 정량 멀티플·수익률 기준**임을 명확히 표기하라.
5. [한·미 전 시장 공시 레이더 5단계 기간]:
   - `kr_new_radar`와 `us_new_radar`의 `1D · 1M · 3M · 6M · 1Y` 기간별 포착 결과를 모두 반영하라.
6. 아래 5개 섹션 구조로 작성하라:
   - `## 1. [거시환경 & 7대 매크로 지표 (1D · 1W · 1M · 6M) 기관 국면 진단]`
   - `## 2. [코어 보유 4종목 & 배당성장 유니버스(83+종목) 투자 우선순위 Top 6 및 전체 순위표]`
   - `## 3. [글로벌 10개 권역 ETF & 8개국(미국 포함) 30업종 대표주(240종목) Top 10 분석]`
   - `## 4. [한·미 전 시장 공시 레이더 (현재 1D · 1M · 3M · 6M · 1Y)]`
   - `## 5. [AI 버크셔 4인 거장 합의 & 깐깐한 김이사 최종 감사 총평]`

[기준 시각]: {NOW_KST} ({SESSION_LABEL})
[실시간 통합 원장 JSON]:
{safe_json}
"""

    candidate_models = [
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.8-pro",
        "gemini-4-hydrogen",
    ]
    blocked_keywords = ("omni", "nano-banana", "image", "tts", "embedding", "aqa", "2.5", "2.0", "4-neon", "4-carbon")

    last_err = None
    tried = set()

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            if any(bad in clean_name.lower() for bad in blocked_keywords):
                continue
            tried.add(clean_name)

            for attempt in range(1, 4):
                try:
                    resp = client.models.generate_content(
                        model=clean_name,
                        contents=prompt,
                        config=types.GenerateContentConfig(temperature=0.15),
                    )
                    text = getattr(resp, "text", None)
                    if text and text.strip():
                        print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name}, 시도: {attempt}회)")
                        return text.strip()
                except Exception as e:
                    last_err = e
                    err_str = str(e)
                    print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백 ({attempt}/3): {err_str[:200]}")
                    if "503" in err_str or "UNAVAILABLE" in err_str:
                        time.sleep(3.0 * attempt)
                        continue
                    time.sleep(1.0)
                    break
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    return _build_quantitative_fallback_report(payload, last_err or RuntimeError("Gemini API Unavailable"))


# ==============================================================================
# 9. 4색 전용 시맨틱 하이라이팅 & 네이버 메일 인라인 HTML 표 서식 렌더링
# ==============================================================================
def apply_four_color_highlights(html_fragment: str) -> str:
    blue_terms = ("신대양제지", "남화산업", "동아지질", "F&F홀딩스", "1순위", "2순위", "3순위")
    for term in blue_terms:
        html_fragment = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#1d4ed8;font-weight:700;">\1</span>',
            html_fragment,
        )
    green_terms = ("적극보유", "STRONG_HOLD", "보유유지", "HOLD", "RISK-ON", "위험선호", "코어보유(유지)")
    for term in green_terms:
        html_fragment = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#15803d;font-weight:700;">\1</span>',
            html_fragment,
        )
    red_terms = ("매도", "제외", "AVOID", "RED FLAG", "RISK-OFF", "위험회피", "INVALIDATED")
    for term in red_terms:
        html_fragment = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#dc2626;font-weight:700;">\1</span>',
            html_fragment,
        )
    purple_terms = ("주식소각", "자사주", "공개매수", "기업가치제고", "우선주", "기존지정관찰", "유니버스후보", "SC 13D", "SC TO-T")
    for term in purple_terms:
        html_fragment = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#7e22ce;font-weight:700;">\1</span>',
            html_fragment,
        )
    return html_fragment


def _inline_fmt(text: str) -> str:
    t = text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    t = t.replace("&lt;br&gt;", "<br>").replace("&lt;br/&gt;", "<br>")
    t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t)
    t = re.sub(r"`(.+?)`", r'<code style="background:#f1f5f9;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>', t)
    t = re.sub(r"\[([^\]]+)\]\((https?://[^\)]+)\)", r'<a href="\2" style="color:#1d4ed8;text-decoration:underline;">\1</a>', t)
    return apply_four_color_highlights(t)


def _flush_table(rows: list) -> str:
    if not rows:
        return ""
    parsed = []
    for r in rows:
        cells = [c.strip() for c in r.strip().strip("|").split("|")]
        if all(re.match(r"^:?-{2,}:?$", c) for c in cells if c):
            continue
        parsed.append(cells)
    if not parsed:
        return ""
    out = ['<table style="border-collapse:collapse;width:100%;margin:12px 0 18px 0;font-size:12px;line-height:1.45;border:1px solid #cbd5e1;">']
    for r_idx, cells in enumerate(parsed):
        out.append("<tr>")
        tag = "th" if r_idx == 0 else "td"
        bg = "#f1f5f9" if r_idx == 0 else ("#ffffff" if r_idx % 2 == 1 else "#f8fafc")
        fw = "700" if r_idx == 0 else "400"
        for c in cells:
            out.append(
                f'<{tag} style="border:1px solid #cbd5e1;padding:5px 7px;background:{bg};font-weight:{fw};text-align:left;vertical-align:top;">{_inline_fmt(c)}</{tag}>'
            )
        out.append("</tr>")
    out.append("</table>")
    return "".join(out)


def markdown_to_email_html(md_text: str) -> str:
    lines = md_text.splitlines()
    html_parts = [
        '<!DOCTYPE html><html><head><meta charset="utf-8"></head>'
        '<body style="font-family:-apple-system,BlinkMacSystemFont,\'Malgun Gothic\',\'Apple SD Gothic Neo\',sans-serif;'
        'color:#1f2937;line-height:1.6;max-width:1060px;margin:0 auto;padding:18px;background:#ffffff;">'
        '<div style="border-bottom:2px solid #1d4ed8;padding-bottom:10px;margin-bottom:16px;">'
        '<div style="font-size:18px;font-weight:800;color:#1d4ed8;">📊 AI Berkshire 글로벌 투자·공시 감사 브리핑 (v8.0)</div>'
        f'<div style="font-size:12px;color:#4b5563;margin-top:4px;">기준 시각: {NOW_KST} | 실행 세션: {SESSION_LABEL}</div>'
        "</div>"
    ]
    table_buf = []
    for line in lines:
        s = line.strip()
        if s.startswith("|") and s.endswith("|"):
            table_buf.append(s)
            continue
        if table_buf:
            html_parts.append(_flush_table(table_buf))
            table_buf = []
        if not s:
            html_parts.append('<div style="height:6px;"></div>')
        elif s == "---":
            html_parts.append('<hr style="border:none;border-top:1px solid #cbd5e1;margin:16px 0;">')
        elif s.startswith("### "):
            html_parts.append(f'<h3 style="font-size:14.5px;color:#1e293b;margin:14px 0 6px 0;">{_inline_fmt(s[4:])}</h3>')
        elif s.startswith("## "):
            html_parts.append(f'<h2 style="font-size:16px;color:#0f172a;border-left:4px solid #1d4ed8;padding-left:8px;margin:20px 0 8px 0;">{_inline_fmt(s[3:])}</h2>')
        elif s.startswith("> "):
            html_parts.append(f'<div style="border-left:3px solid #7e22ce;background:#faf5ff;padding:6px 12px;margin:4px 0;font-size:12.5px;">{_inline_fmt(s[2:])}</div>')
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin:3px 0 3px 12px;font-size:13px;">• {_inline_fmt(s[2:])}</div>')
        else:
            html_parts.append(f'<p style="margin:4px 0;font-size:13px;">{_inline_fmt(s)}</p>')
    if table_buf:
        html_parts.append(_flush_table(table_buf))
    html_parts.append("</body></html>")
    return "\n".join(html_parts)


def save_local_artifacts(report_md: str, report_html: str, payload: dict):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.html")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(report_html)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    print(f"✅ [아티팩트 저장 완료] {md_path}, {html_path}, {json_path}")


def send_naver_email(subject: str, body_md: str, body_html: str) -> bool:
    if DRY_RUN or not NAVER_APP_PASS:
        print("🛡️ DRY_RUN 또는 NAVER_APP_PASS 미설정으로 메일 발송을 생략합니다.")
        return False
    from email.mime.multipart import MIMEMultipart
    from email.mime.text import MIMEText

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_md, "plain", "utf-8"))
    msg.attach(MIMEText(body_html, "html", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")
    return True


def main():
    t0 = time.time()
    print(f"🚀 AI Berkshire Pipeline v8.0 시작 (session={SESSION_LABEL}, dry_run={DRY_RUN}, 시각={NOW_KST})")

    with ThreadPoolExecutor(max_workers=2) as ex:
        fut_macro = ex.submit(collect_macro_7_indicators)
        fut_dart = ex.submit(get_corp_map)
        macro_7 = fut_macro.result()
        dart_maps = fut_dart.result()

    code_to_corp = dart_maps.get("code_to_corp", {})
    leaders_dict, leaders_note = load_country_sector_leaders()
    watchlist, watchlist_note = load_dividend_watchlist()

    core_holdings_4 = collect_core_holdings(code_to_corp)
    core_cache = {x["ticker"]: x for x in core_holdings_4}

    with ThreadPoolExecutor(max_workers=2) as ex:
        fut_etf = ex.submit(collect_region_etfs)
        fut_leaders = ex.submit(collect_country_sector_leaders, leaders_dict, leaders_note)
        region_etfs_10 = fut_etf.result()
        country_sector_240 = fut_leaders.result()

    excluded_kr = set(CORE_HOLDINGS.keys()) | {
        w["ticker"] for w in watchlist if w.get("market") == "KR"
    } | {tkr.split(".")[0] for _, tkr, _ in leaders_dict.get("KR", [])}

    excluded_us = {e["ticker"] for e in region_etfs_10} | {
        w["ticker"] for w in watchlist if w.get("market") == "US"
    } | {tkr for _, tkr, _ in leaders_dict.get("US", [])}

    with ThreadPoolExecutor(max_workers=3) as ex:
        fut_div = ex.submit(
            build_dividend_universe_scored,
            watchlist,
            watchlist_note,
            core_cache,
            macro_7.get("regime_code", "NEUTRAL"),
        )
        fut_kr_rad = ex.submit(scan_kr_new_radar, excluded_kr)
        fut_us_rad = ex.submit(scan_us_new_radar, excluded_us)
        dividend_universe = fut_div.result()
        kr_radar = fut_kr_rad.result()
        us_radar = fut_us_rad.result()

    payload = {
        "as_of_kst": NOW_KST,
        "session_label": SESSION_LABEL,
        "macro_7": macro_7,
        "core_holdings_4": core_holdings_4,
        "dividend_universe": dividend_universe,
        "region_etfs_10": region_etfs_10,
        "country_sector_240": country_sector_240,
        "kr_new_radar": kr_radar,
        "us_new_radar": us_radar,
    }

    report_md = generate_ai_report(payload)
    report_html = markdown_to_email_html(report_md)
    save_local_artifacts(report_md, report_html, payload)

    mail_subject = f"[AI 버크셔 공시·매크로 감사 v8.0] {NOW_DT.strftime('%Y-%m-%d %H:%M')} ({SESSION_LABEL})"
    send_naver_email(mail_subject, report_md, report_html)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {round(time.time() - t0, 1)}초)")


if __name__ == "__main__":
    main()
