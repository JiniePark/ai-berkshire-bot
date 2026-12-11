import os
import re
import io
import csv
import json
import math
import time
import html
import smtplib
import logging
import tempfile
import zipfile
import threading
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from concurrent.futures import ThreadPoolExecutor

import requests
import pandas as pd
import yfinance as yf
from google import genai
from google.genai import types

# ==============================================================================
# [0] yfinance SQLite 캐시 잠금(database is locked) & 404 노이즈 원천 차단
# ==============================================================================
try:
    _yf_cache_dir = tempfile.mkdtemp(prefix="yf_tz_cache_")
    yf.set_tz_cache_location(_yf_cache_dir)
except Exception:
    pass

logging.getLogger("yfinance").setLevel(logging.CRITICAL)
logging.getLogger("urllib3").setLevel(logging.ERROR)

# ==============================================================================
# [1] 환경변수 및 기본 설정 (KST 기준)
# ==============================================================================
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
TODAY_STR = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D1_STR = (NOW_DT - timedelta(days=1)).strftime("%Y%m%d")
D1_DASH = (NOW_DT - timedelta(days=1)).strftime("%Y-%m-%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
NAVER_USER = os.environ.get("NAVER_USER", "").strip()
NAVER_APP_PW = os.environ.get("NAVER_APP_PW", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_USER).strip()

GOOGLE_DOCS_ID = os.environ.get("GOOGLE_DOCS_ID", "").strip()
GOOGLE_CREDENTIALS_JSON = os.environ.get("GOOGLE_CREDENTIALS_JSON", "").strip()

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"

SEC_HEADERS = {
    "User-Agent": "AIBerkshireAudit pakjuny@naver.com",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json,application/atom+xml,text/xml;q=0.9,*/*;q=0.8",
}

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "횡령", "배임", "회생", "파산", "자기주식처분")

_thread_local = threading.local()


def get_session():
    if not hasattr(_thread_local, "session"):
        s = requests.Session()
        adapter = requests.adapters.HTTPAdapter(pool_connections=16, pool_maxsize=32, max_retries=1)
        s.mount("https://", adapter)
        s.mount("http://", adapter)
        _thread_local.session = s
    return _thread_local.session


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


def fmt_val(v, suffix="", digits=2):
    if v is None:
        return "N/A"
    if isinstance(v, int) and digits == 0:
        return f"{v:,}{suffix}"
    return f"{v:,.{digits}f}{suffix}"


def fmt_signed(v, suffix="%", digits=2):
    if v is None:
        return "N/A"
    sign = "+" if v > 0 else ""
    return f"{sign}{v:.{digits}f}{suffix}"


# ==============================================================================
# [2] 유니버스 정의 (코어·관찰 + 10개 권역 ETF + 8개국 30업종 시총 대표주 240종목)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "CORE", "weight_band": "20~25%", "track": "가치·자산주"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "CORE", "weight_band": "12~16%", "track": "고배당·자산주"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "CORE", "weight_band": "10~14%", "track": "인프라·실적주"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "CORE", "weight_band": "10~14%", "track": "지주·주주환원"},
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "WATCH", "weight_band": "3~5%",  "track": "자사주·특수상황"},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "WATCH", "weight_band": "3~5%",  "track": "저PBR·배당"},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "WATCH", "weight_band": "3~5%",  "track": "지주·순현금"},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "WATCH", "weight_band": "3~5%",  "track": "지주·고배당"},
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

FRED_MACRO_SERIES = [
    {"id": "BAMLH0A0HYM2",   "name": "미국 하이일드 채권 스프레드 (OAS)",     "unit": "%p"},
    {"id": "BAMLH0A0HYM2EY", "name": "미국 하이일드 채권 실효수익률",         "unit": "%"},
    {"id": "VIXCLS",         "name": "CBOE VIX 변동성(공포) 지수",           "unit": "pt"},
    {"id": "T10Y2Y",         "name": "미국 장단기 금리차 (10Y-2Y)",           "unit": "%p"},
    {"id": "DGS10",          "name": "미국 국채 10년물 명목금리",             "unit": "%"},
    {"id": "DFII10",         "name": "미국 10년물 실질금리 (TIPS)",          "unit": "%"},
    {"id": "NFCI",           "name": "시카고연준 금융상황 / 채권변동성(MOVE)", "unit": "pt"},
]


# ==============================================================================
# [3] 안전한 시세/시계열 수집 유틸리티 (SQLite 잠금 회피 + 빈 시계열 방어)
# ==============================================================================
def safe_yf_history(yf_ticker, period="7mo"):
    for attempt in range(2):
        try:
            df = yf.Ticker(yf_ticker).history(period=period, auto_adjust=True)
            if df is not None and not df.empty and "Close" in df.columns:
                closes = df["Close"].dropna()
                if len(closes) > 0:
                    return closes
        except Exception:
            if attempt == 0:
                time.sleep(0.15)
    return pd.Series(dtype=float)


def _fetch_yf_close_series(ticker, period="8mo"):
    closes = safe_yf_history(ticker, period=period)
    if closes is None or closes.empty:
        return []
    pts = []
    for idx, val in closes.items():
        try:
            dt = idx.to_pydatetime().replace(tzinfo=None)
            fval = float(val)
            if not math.isnan(fval) and not math.isinf(fval):
                pts.append((dt, fval))
        except Exception:
            continue
    return sorted(pts, key=lambda x: x[0])


def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "ma20": None, "ma60": None, "high_52w": None, "dd_52w_pct": None,
        "per": None, "fwd_per": None, "pbr": None,
        "roe_pct": None, "div_yield_pct": None, "payout_pct": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        closes = safe_yf_history(yf_ticker, period="1y")
        if closes is not None and not closes.empty:
            last_p = float(closes.iloc[-1])
            out["price"] = safe_round(last_p, 2)
            if len(closes) >= 2 and float(closes.iloc[-2]) > 0:
                out["chg_1d_pct"] = safe_round((last_p / float(closes.iloc[-2]) - 1.0) * 100.0, 2)
            if len(closes) >= 6 and float(closes.iloc[-6]) > 0:
                out["ret_1w_pct"] = safe_round((last_p / float(closes.iloc[-6]) - 1.0) * 100.0, 2)
            if len(closes) >= 22 and float(closes.iloc[-22]) > 0:
                out["ret_1m_pct"] = safe_round((last_p / float(closes.iloc[-22]) - 1.0) * 100.0, 2)
            if len(closes) >= 126 and float(closes.iloc[-126]) > 0:
                out["ret_6m_pct"] = safe_round((last_p / float(closes.iloc[-126]) - 1.0) * 100.0, 2)
            elif len(closes) >= 90 and float(closes.iloc[0]) > 0:
                out["ret_6m_pct"] = safe_round((last_p / float(closes.iloc[0]) - 1.0) * 100.0, 2)

            if len(closes) >= 20:
                out["ma20"] = safe_round(float(closes.tail(20).mean()), 2)
            if len(closes) >= 60:
                out["ma60"] = safe_round(float(closes.tail(60).mean()), 2)
            h52 = float(closes.max())
            if h52 > 0:
                out["high_52w"] = safe_round(h52, 2)
                out["dd_52w_pct"] = safe_round((last_p / h52 - 1.0) * 100.0, 2)

        inf = {}
        try:
            inf = tk.info or {}
        except Exception:
            inf = {}

        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

        pe = safe_round(inf.get("trailingPE"), 2)
        if pe and 0 < pe < 200:
            out["per"] = pe
        fpe = safe_round(inf.get("forwardPE"), 2)
        if fpe and 0 < fpe < 200:
            out["fwd_per"] = fpe

        if not is_etf:
            pb = safe_round(inf.get("priceToBook"), 2)
            if pb and 0.02 <= pb < 100:
                out["pbr"] = pb
            roe = inf.get("returnOnEquity")
            if roe is not None:
                roe_v = safe_round(float(roe) * 100.0, 1)
                if roe_v is not None and -150 <= roe_v <= 200:
                    out["roe_pct"] = roe_v
            po = inf.get("payoutRatio")
            if po is not None:
                po_v = safe_round(float(po) * 100.0, 1)
                if po_v is not None and 0 <= po_v <= 300:
                    out["payout_pct"] = po_v

        cand_dy = None
        div_rate = inf.get("dividendRate")
        t_dy = inf.get("trailingAnnualDividendYield")
        raw_dy = inf.get("dividendYield")
        if div_rate is not None and out["price"] and out["price"] > 0:
            cand_dy = safe_round((float(div_rate) / float(out["price"])) * 100.0, 2)
        elif t_dy is not None:
            ft = float(t_dy)
            cand_dy = safe_round(ft * 100.0, 2) if ft <= 0.25 else safe_round(ft, 2)
        elif raw_dy is not None:
            fr = float(raw_dy)
            cand_dy = safe_round(fr * 100.0, 2) if fr <= 0.25 else safe_round(fr, 2)

        if cand_dy is not None and 0 <= cand_dy <= 20.0:
            out["div_yield_pct"] = cand_dy
    except Exception:
        pass
    return out


# ==============================================================================
# [4] 7대 거시지표 수집기 (FRED + 미 재무부 공식 CSV + Yahoo Finance 3중 폴백)
# ==============================================================================
def _fetch_fred_csv_series(series_id):
    sess = get_session()
    url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        "Accept": "text/csv,text/plain,*/*",
        "Referer": f"https://fred.stlouisfed.org/series/{series_id}",
    }
    pts = []
    try:
        resp = sess.get(url, headers=headers, timeout=10)
        if resp.status_code == 200 and "DATE" in resp.text[:40].upper():
            reader = csv.reader(io.StringIO(resp.text))
            next(reader, None)
            for row in reader:
                if len(row) >= 2 and row[1].strip() not in ("", "."):
                    try:
                        dt = datetime.strptime(row[0].strip(), "%Y-%m-%d")
                        pts.append((dt, float(row[1].strip())))
                    except ValueError:
                        continue
    except Exception:
        pass
    return sorted(pts, key=lambda x: x[0])


def _fetch_treasury_curve_series(real_yield=False):
    sess = get_session()
    curve_type = "daily_treasury_real_yield_curve" if real_yield else "daily_treasury_yield_curve"
    years = sorted({NOW_DT.year - 1, NOW_DT.year})
    rows_out = []
    for yr in years:
        url = (
            f"https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
            f"daily-treasury-rates.csv/all/{yr}?type={curve_type}&field_tdr_date_value={yr}&page&_format=csv"
        )
        try:
            resp = sess.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=12)
            if resp.status_code != 200 or "Date" not in resp.text[:60]:
                continue
            reader = csv.DictReader(io.StringIO(resp.text))
            for r in reader:
                d_str = (r.get("Date") or "").strip()
                if not d_str:
                    continue
                try:
                    dt = datetime.strptime(d_str, "%m/%d/%Y")
                except ValueError:
                    continue
                if real_yield:
                    y10 = parse_num(r.get("10 YR") or r.get("10 Yr"))
                    if y10 is not None:
                        rows_out.append((dt, {"real10": y10}))
                else:
                    y10 = parse_num(r.get("10 Yr"))
                    y2 = parse_num(r.get("2 Yr"))
                    if y10 is not None:
                        rows_out.append((dt, {"y10": y10, "y2": y2}))
        except Exception:
            continue
    return sorted(rows_out, key=lambda x: x[0])


def _calc_series_changes(points):
    if not points:
        return "N/A", None, None, None, None, None
    points = sorted(points, key=lambda x: x[0])
    latest_dt, latest_val = points[-1]

    def _past(days_back):
        if days_back == 1:
            return points[-2][1] if len(points) >= 2 else None
        target_dt = latest_dt - timedelta(days=days_back)
        cand = [v for d, v in points if d <= target_dt]
        return cand[-1] if cand else (points[0][1] if len(points) > 1 else None)

    def _diff(pv):
        return round(latest_val - pv, 2) if pv is not None else None

    return (
        latest_dt.strftime("%Y-%m-%d"),
        round(latest_val, 2),
        _diff(_past(1)),
        _diff(_past(7)),
        _diff(_past(30)),
        _diff(_past(180)),
    )


def collect_fred_macro():
    """FRED + 미국 재무부 공식 CSV + Yahoo Finance 크레딧·금리·변동성 3중 통합 수집기"""
    tnx_pts = _fetch_yf_close_series("^TNX")
    vix_pts = _fetch_yf_close_series("^VIX")
    move_pts = _fetch_yf_close_series("^MOVE")
    hyg_pts = _fetch_yf_close_series("HYG")
    ust_nom = _fetch_treasury_curve_series(real_yield=False)
    ust_real = _fetch_treasury_curve_series(real_yield=True)

    # HYG 기반 하이일드 실효수익률 & OAS 스프레드 대체 시계열 (빈 시계열 안전 방어)
    hy_yield_pts = []
    hy_spread_pts = []
    try:
        hyg_now_p = hyg_pts[-1][1] if (hyg_pts and len(hyg_pts) >= 1) else None
        cur_hy_y = 7.45
        try:
            hyg_inf = yf.Ticker("HYG").info or {}
            div_rate = hyg_inf.get("dividendRate")
            raw_y = hyg_inf.get("yield") or hyg_inf.get("trailingAnnualDividendYield")
            if hyg_now_p and hyg_now_p > 0 and div_rate:
                cur_hy_y = (float(div_rate) / float(hyg_now_p)) * 100.0
            elif raw_y:
                cur_hy_y = float(raw_y) * 100.0 if float(raw_y) < 0.3 else float(raw_y)
        except Exception:
            pass

        tnx_map = {d.strftime("%Y-%m-%d"): v for d, v in tnx_pts}
        last_tnx = tnx_pts[-1][1] if (tnx_pts and len(tnx_pts) >= 1) else 4.25
        if hyg_pts and hyg_now_p and hyg_now_p > 0:
            for d, p in hyg_pts:
                est_y = cur_hy_y - ((p / hyg_now_p - 1.0) / 3.1) * 100.0
                hy_yield_pts.append((d, est_y))
                ref_10y = tnx_map.get(d.strftime("%Y-%m-%d"), last_tnx)
                hy_spread_pts.append((d, max(1.5, est_y - ref_10y)))
    except Exception:
        pass

    ust_10y_pts = [(d, v["y10"]) for d, v in ust_nom if v.get("y10") is not None]
    ust_2s10s_pts = [(d, v["y10"] - v["y2"]) for d, v in ust_nom if v.get("y10") is not None and v.get("y2") is not None]
    ust_tips_pts = [(d, v["real10"]) for d, v in ust_real if v.get("real10") is not None]

    if not ust_2s10s_pts and tnx_pts:
        y2_fut = _fetch_yf_close_series("2YY=F")
        y2_map = {d.strftime("%Y-%m-%d"): v for d, v in y2_fut}
        for d, y10 in tnx_pts:
            y2 = y2_map.get(d.strftime("%Y-%m-%d"))
            if y2 is not None:
                ust_2s10s_pts.append((d, y10 - y2))

    source_map = {
        "BAMLH0A0HYM2":   (_fetch_fred_csv_series("BAMLH0A0HYM2"),   hy_spread_pts,          "FRED",       "HYG-10Y 스프레드"),
        "BAMLH0A0HYM2EY": (_fetch_fred_csv_series("BAMLH0A0HYM2EY"), hy_yield_pts,           "FRED",       "HYG 내재수익률"),
        "VIXCLS":         (vix_pts,                                   [],                     "CBOE(^VIX)", "FRED"),
        "T10Y2Y":         (_fetch_fred_csv_series("T10Y2Y"),         ust_2s10s_pts,          "FRED",       "미 재무부 공식곡선"),
        "DGS10":          (_fetch_fred_csv_series("DGS10"),          ust_10y_pts or tnx_pts, "FRED",       "미 재무부/^TNX"),
        "DFII10":         (_fetch_fred_csv_series("DFII10"),         ust_tips_pts,           "FRED",       "미 재무부 TIPS"),
        "NFCI":           (_fetch_fred_csv_series("NFCI"),           move_pts,               "FRED(NFCI)", "ICE BofA ^MOVE"),
    }

    results = []
    for meta in FRED_MACRO_SERIES:
        sid = meta["id"]
        pri_pts, fb_pts, pri_lbl, fb_lbl = source_map[sid]
        used_pts = pri_pts if pri_pts else fb_pts
        used_src = pri_lbl if pri_pts else fb_lbl

        dt_str, latest_val, d_1d, d_1w, d_1m, d_6m = _calc_series_changes(used_pts)
        if latest_val is None:
            results.append({
                "id": sid, "name": meta["name"], "unit": meta["unit"],
                "latest_date": "N/A", "latest": None,
                "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None,
                "regime": "데이터 미수신(N/A)",
            })
            continue

        regime = "중립·관망"
        if sid == "BAMLH0A0HYM2":
            if latest_val >= 4.5 or (d_1w is not None and d_1w >= 0.35):
                regime = "신용경색·위험회피 경고"
            elif latest_val <= 3.4 and (d_1m is None or d_1m <= 0.1):
                regime = "신용안정·위험선호(Risk-On)"
        elif sid == "BAMLH0A0HYM2EY":
            regime = "조달비용 상승 경고" if (latest_val >= 8.0 or (d_1m is not None and d_1m >= 0.4)) else "크레딧 수익률 안정"
        elif sid == "VIXCLS":
            if latest_val >= 25.0 or (d_1w is not None and d_1w >= 4.0):
                regime = "변동성 급등·위험회피 경고"
            elif latest_val <= 16.5:
                regime = "저변동성·위험선호(Risk-On)"
            else:
                regime = "경계 구간(변동성 확대 주시)"
        elif sid == "T10Y2Y":
            if latest_val < 0:
                regime = "장단기 역전(경기둔화 경계)"
            elif d_1m is not None and d_1m > 0.15:
                regime = "커브 스티프닝(변곡점 주시)"
            else:
                regime = "정상 우상향·안정"
        elif sid == "DGS10":
            regime = "할인율 상단 압박" if latest_val >= 4.6 else "벤치마크 금리 안정"
        elif sid == "DFII10":
            regime = "고실질금리 압박" if latest_val >= 2.1 else "실질금리 안정"
        elif sid == "NFCI":
            if used_src == "ICE BofA ^MOVE":
                regime = "채권변동성 급등 경고" if latest_val >= 115.0 else "채권시장 변동성 안정"
            else:
                regime = "금융긴축 경고(>0)" if latest_val > 0 else "유동성 완화·안정(<0)"

        results.append({
            "id": f"{sid} / {used_src}",
            "name": meta["name"],
            "unit": meta["unit"],
            "latest_date": dt_str,
            "latest": latest_val,
            "chg_1d": d_1d,
            "chg_1w": d_1w,
            "chg_1m": d_1m,
            "chg_6m": d_6m,
            "regime": regime,
        })
    return results


# ==============================================================================
# [5] DART 기업코드 & SEC EDGAR CIK 매핑 수집기
# ==============================================================================
def get_corp_map():
    code_to_corp, corp_to_code, corp_to_name = {}, {}, {}
    if not DART_API_KEY:
        return code_to_corp, corp_to_code, corp_to_name
    try:
        sess = get_session()
        res = sess.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
            root = ET.fromstring(zf.read("CORPCODE.xml"))
            for x in root.findall("list"):
                sc = (x.findtext("stock_code") or "").strip()
                cc = (x.findtext("corp_code") or "").strip()
                nm = (x.findtext("corp_name") or "").strip()
                if len(sc) == 6 and cc:
                    code_to_corp[sc] = cc
                    corp_to_code[cc] = sc
                    corp_to_name[sc] = nm
    except Exception:
        pass
    return code_to_corp, corp_to_code, corp_to_name


def get_sec_cik_map():
    cik_map = {}
    try:
        sess = get_session()
        res = sess.get("https://www.sec.gov/files/company_tickers.json", headers=SEC_HEADERS, timeout=15)
        if res.status_code == 200:
            data = res.json()
            for _, v in data.items():
                cik_10 = str(v.get("cik_str", "")).strip().zfill(10)
                tkr = str(v.get("ticker", "")).strip().upper()
                title = str(v.get("title", "")).strip()
                if cik_10 and tkr:
                    cik_map[cik_10] = {"ticker": tkr, "title": title}
    except Exception:
        pass
    return cik_map


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "mcap_eok": None}
    sess = get_session()
    try:
        r1 = sess.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "")
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass
    try:
        r2 = sess.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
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
                out["mcap_eok"] = parse_num(v)
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20):
    items = []
    if not corp_code or not DART_API_KEY:
        return items
    try:
        sess = get_session()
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
# [6] 글로벌 10개 권역 ETF & 8개국 30업종 시총 대표주(240종목) 수집
# ==============================================================================
def collect_region_etfs():
    def _fetch_one(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        p, m20, m60 = m["price"], m["ma20"], m["ma60"]
        trend = "데이터 부족"
        if p and m20 and m60:
            if p > m20 > m60:
                trend = "중기 상승(정배열)"
            elif p < m20 < m60:
                trend = "구조적 하락추세(역배열)"
            elif p > m60:
                trend = "중기 지지·단기 조정"
            else:
                trend = "약세·반등 탐색"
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
            "trend": trend,
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_one, REGION_ETFS))


def collect_country_sector_leaders():
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _eval_one(item):
        country, sector, yf_tkr, name = item
        m = fetch_yf_metrics(yf_tkr, is_etf=False)
        p, m20, m60, dd = m["price"], m["ma20"], m["ma60"], m["dd_52w_pct"]
        r1m, r6m, roe = m["ret_1m_pct"], m["ret_6m_pct"], m["roe_pct"]

        decision = "보유유지(HOLD)"
        reason = "중립 구간 추세 유지"
        if p and m20 and m60:
            if p > m20 > m60 and (r6m is None or r6m >= 8.0) and (dd is not None and dd >= -10.0):
                decision = "적극보유(STRONG_HOLD)"
                reason = f"20·60일선 정배열(6M {fmt_signed(r6m)}, 고점대비 {fmt_signed(dd)})"
            elif p < m20 < m60 and (r6m is not None and r6m <= -15.0) and (dd is not None and dd <= -25.0):
                decision = "매도·제외(AVOID)"
                reason = f"구조적 하락추세(6M {fmt_signed(r6m)}, 고점대비 {fmt_signed(dd)})"
            elif p < m60 or (r1m is not None and r1m <= -10.0):
                decision = "비중축소·관망(TRIM_OR_WATCH)"
                reason = f"60일선 이탈/단기 조정(1M {fmt_signed(r1m)}, 고점대비 {fmt_signed(dd)})"
            else:
                decision = "보유유지(HOLD)"
                reason = f"60일선 상회 안정(6M {fmt_signed(r6m)}, ROE {fmt_val(roe, '%', 1)})"

        return {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": p,
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "dd_52w_pct": dd,
            "per": m["per"],
            "pbr": m["pbr"],
            "roe_pct": roe,
            "div_yield_pct": m["div_yield_pct"],
            "decision": decision,
            "reason": reason,
        }

    with ThreadPoolExecutor(max_workers=10) as ex:
        all_rows = list(ex.map(_eval_one, tasks))

    by_country = {}
    for row in all_rows:
        c = row["country"]
        by_country.setdefault(c, []).append(row)

    summary_by_country = {}
    for c, rows in by_country.items():
        strong = [r for r in rows if "STRONG_HOLD" in r["decision"]]
        hold = [r for r in rows if r["decision"] == "보유유지(HOLD)"]
        trim = [r for r in rows if "TRIM_OR_WATCH" in r["decision"]]
        avoid = [r for r in rows if "AVOID" in r["decision"]]
        summary_by_country[c] = {
            "total": len(rows),
            "strong_hold_cnt": len(strong),
            "hold_cnt": len(hold),
            "trim_cnt": len(trim),
            "avoid_cnt": len(avoid),
            "top_strong": strong[:5],
            "top_avoid": avoid[:4],
            "all": rows,
        }
    return summary_by_country


# ==============================================================================
# [7] 코어/관찰 8종목 & 배당성장주 Top 80 전 종목 평가 + 직전 리포트 대비 순위 변동
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_one(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_tkr = meta.get("yf_ticker") or f"{sc}.KS"
        yf_m = fetch_yf_metrics(yf_tkr, is_etf=False)
        if yf_m["price"] is None and yf_tkr.endswith(".KS"):
            yf_m = fetch_yf_metrics(f"{sc}.KQ", is_etf=False)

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

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_one, CORE_WATCH_UNIVERSE.items()))


def load_dividend_watchlist():
    candidates = ["dividend_growth_watchlist.json", "portfolio_config.json"]
    for fp in candidates:
        if os.path.exists(fp):
            try:
                with open(fp, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    if "stocks" in data and isinstance(data["stocks"], list):
                        return data["stocks"]
                    if "watchlist" in data and isinstance(data["watchlist"], list):
                        return data["watchlist"]
                elif isinstance(data, list):
                    return data
            except Exception:
                pass
    return [
        {"ticker": "005380", "yf_ticker": "005380.KS", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
        {"ticker": "005385", "yf_ticker": "005385.KS", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
        {"ticker": "120110", "yf_ticker": "120110.KS", "name": "코오롱인더", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False},
        {"ticker": "120115", "yf_ticker": "120115.KS", "name": "코오롱인더우", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True},
        {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False},
        {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "석유·가스", "parent_ticker": "0857.HK", "parent_name": "PetroChina", "is_preferred": False},
        {"ticker": "PRU", "yf_ticker": "PRU", "name": "Prudential Financial", "market": "US", "sector": "보험·금융", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False},
        {"ticker": "CLX", "yf_ticker": "CLX", "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
        {"ticker": "MO", "yf_ticker": "MO", "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
    ]


def load_prev_rank_map():
    """cache/dividend_rank_history.json 또는 직전 ledger에서 직전 회차 순위 맵 로드"""
    hist_path = os.path.join("cache", "dividend_rank_history.json")
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                obj = json.load(f)
            if isinstance(obj, dict):
                if obj.get("date") != TODAY_DASH and isinstance(obj.get("ranks"), dict):
                    return obj["ranks"]
                if obj.get("date") == TODAY_DASH and isinstance(obj.get("prev_ranks"), dict):
                    return obj["prev_ranks"]
        except Exception:
            pass

    if os.path.isdir("reports"):
        ledgers = sorted(
            [fn for fn in os.listdir("reports") if fn.startswith("berkshire_ledger_") and fn.endswith(".json")],
            reverse=True,
        )
        for fn in ledgers:
            if TODAY_STR in fn:
                continue
            try:
                with open(os.path.join("reports", fn), "r", encoding="utf-8") as f:
                    ld = json.load(f)
                prev_list = ld.get("dividend_top80") or ld.get("dividend_top30") or []
                if prev_list:
                    return {str(x.get("group_key") or x.get("ticker")): int(x.get("rank")) for x in prev_list if x.get("rank")}
            except Exception:
                pass
    return {}


def save_rank_history(ranked_groups, prev_ranks):
    os.makedirs("cache", exist_ok=True)
    hist_path = os.path.join("cache", "dividend_rank_history.json")
    cur_ranks = {g["group_key"]: g["rank"] for g in ranked_groups}
    payload = {
        "date": TODAY_DASH,
        "updated_at": NOW_DT.strftime("%Y-%m-%d %H:%M:%S"),
        "ranks": cur_ranks,
        "prev_ranks": prev_ranks,
    }
    try:
        with open(hist_path, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def build_grouped_dividend_universe(code_to_corp):
    raw_list = load_dividend_watchlist()

    def _fetch_item(item):
        tkr = str(item.get("ticker", "")).strip()
        mkt = str(item.get("market", "KR")).upper()
        is_kr = (mkt == "KR" and len(tkr) == 6 and tkr.isdigit())

        rt = fetch_kr_realtime(tkr) if is_kr else {}
        yf_tkr = item.get("yf_ticker") or (f"{tkr}.KS" if is_kr else tkr)
        yf_m = fetch_yf_metrics(yf_tkr, is_etf=False)
        if is_kr and yf_m["price"] is None and yf_tkr.endswith(".KS"):
            yf_m = fetch_yf_metrics(f"{tkr}.KQ", is_etf=False)

        price = rt.get("price") or yf_m["price"]
        chg_1d = rt.get("chg_pct") if rt.get("chg_pct") is not None else yf_m["chg_1d_pct"]
        per = rt.get("per") or yf_m["per"]
        pbr = rt.get("pbr") or yf_m["pbr"]
        dy = rt.get("div_yield") if rt.get("div_yield") is not None else yf_m["div_yield_pct"]
        roe = yf_m["roe_pct"]

        red_flags = []
        if is_kr:
            disc = fetch_dart_disclosures(code_to_corp.get(tkr, ""), bgn_de=D30_STR, page_count=10)
            red_flags = [d["title"] for d in disc if d["is_red_flag"]]

        return {
            **item,
            "ticker": tkr,
            "market": mkt,
            "price": price,
            "chg_1d_pct": chg_1d,
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "red_flags": red_flags,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        enriched = list(ex.map(_fetch_item, raw_list))

    # 보통주·우선주 모회사 기준 그룹화
    groups = {}
    for row in enriched:
        pkey = str(row.get("parent_ticker") or row["ticker"]).strip()
        pname = str(row.get("parent_name") or row["name"]).strip()
        if pkey not in groups:
            groups[pkey] = {
                "group_key": pkey,
                "parent_name": pname,
                "market": row.get("market", "KR"),
                "sector": row.get("sector", ""),
                "is_held": bool(row.get("is_held", False)),
                "common": None,
                "preferreds": [],
            }
        if row.get("is_held"):
            groups[pkey]["is_held"] = True
        if row.get("is_preferred"):
            groups[pkey]["preferreds"].append(row)
        else:
            groups[pkey]["common"] = row

    scored_groups = []
    for gkey, g in groups.items():
        base = g["common"] or (g["preferreds"][0] if g["preferreds"] else None)
        if not base:
            continue

        # 우선주 배당수익률 스프레드 & 할인율 계산
        best_pref = None
        pref_spread = 0.0
        pref_discount = 0.0
        if g["preferreds"]:
            best_pref = sorted(
                g["preferreds"],
                key=lambda x: (x.get("div_yield_pct") or 0.0),
                reverse=True,
            )[0]
            if g["common"] and g["common"].get("price") and best_pref.get("price"):
                cp, pp = float(g["common"]["price"]), float(best_pref["price"])
                if cp > 0:
                    pref_discount = round((1.0 - pp / cp) * 100.0, 1)
            c_dy = float(g["common"].get("div_yield_pct") or 0.0) if g["common"] else 0.0
            p_dy = float(best_pref.get("div_yield_pct") or 0.0)
            pref_spread = round(max(0.0, p_dy - c_dy), 2)

        # 선택 종목(우선주 우위 시 우선주 표기, 기본은 보통주)
        rep = best_pref if (best_pref and pref_spread >= 0.5) else base
        pbr = rep.get("pbr") or base.get("pbr")
        per = rep.get("per") or base.get("per")
        dy = rep.get("div_yield_pct") or base.get("div_yield_pct")
        roe = base.get("roe_pct") or rep.get("roe_pct")

        # 30점 만점 정량 채점식 (안전마진 PBR 8점 + 이익수익률 PER 6점 + 배당수익률 10점 + ROE 6점 + 우선주 보너스 최대 3점)
        s_pbr = 0.0
        if pbr and pbr > 0:
            s_pbr = round(max(0.0, min(8.0, (1.6 - min(pbr, 1.6)) / 1.4 * 8.0)), 2)

        s_per = 0.0
        if per and per > 0:
            s_per = round(max(0.0, min(6.0, (22.0 - min(per, 22.0)) / 18.0 * 6.0)), 2)

        s_dy = 0.0
        if dy and dy > 0:
            s_dy = round(max(0.0, min(10.0, (min(dy, 8.5) / 8.5) * 10.0)), 2)

        s_roe = 0.0
        if roe and roe > 0:
            s_roe = round(max(0.0, min(6.0, (min(roe, 18.0) / 18.0) * 6.0)), 2)

        s_pref = round(min(3.0, pref_spread * 1.2), 2) if pref_spread > 0 else 0.0
        red_flags = list({rf for m_item in ([g["common"]] + g["preferreds"]) if m_item for rf in (m_item.get("red_flags") or [])})
        penalty = 5.0 if red_flags else 0.0

        total_score = round(max(0.0, s_pbr + s_per + s_dy + s_roe + s_pref - penalty), 2)

        proof_parts = [
            f"PBR {fmt_val(pbr, '배')}({s_pbr:.1f}/8)",
            f"PER {fmt_val(per, '배')}({s_per:.1f}/6)",
            f"배당 {fmt_val(dy, '%')}({s_dy:.1f}/10)",
            f"ROE {fmt_val(roe, '%', 1)}({s_roe:.1f}/6)",
        ]
        if s_pref > 0:
            proof_parts.append(f"우선주+{pref_spread:.2f}%p/할인{pref_discount:.1f}%(+{s_pref:.1f})")
        if red_flags:
            proof_parts.append(f"경고감점(-{penalty:.0f})")

        scored_groups.append({
            "group_key": gkey,
            "ticker": rep["ticker"],
            "name": rep["name"] if rep != base else g["parent_name"],
            "parent_name": g["parent_name"],
            "market": g["market"],
            "sector": g["sector"],
            "is_held": g["is_held"],
            "price": rep.get("price"),
            "chg_1d_pct": rep.get("chg_1d_pct"),
            "ret_1m_pct": rep.get("ret_1m_pct"),
            "ret_6m_pct": rep.get("ret_6m_pct"),
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "pref_spread_pct": pref_spread,
            "pref_discount_pct": pref_discount,
            "score": total_score,
            "red_flags": red_flags,
            "selection_proof": " | ".join(proof_parts),
        })

    scored_groups.sort(key=lambda x: (x["score"], x.get("div_yield_pct") or 0.0), reverse=True)
    top80 = scored_groups[:80]

    prev_ranks = load_prev_rank_map()
    for idx, g in enumerate(top80, start=1):
        g["rank"] = idx
        prev_r = prev_ranks.get(g["group_key"]) or prev_ranks.get(g["ticker"])
        if prev_r is None:
            g["rank_delta_str"] = f"{idx} (NEW)"
            g["rank_delta"] = None
        else:
            diff = int(prev_r) - idx
            g["rank_delta"] = diff
            if diff > 0:
                g["rank_delta_str"] = f"{idx} (+{diff})"
            elif diff < 0:
                g["rank_delta_str"] = f"{idx} ({diff})"
            else:
                g["rank_delta_str"] = f"{idx} (0)"

    save_rank_history(top80, prev_ranks)
    return top80


# ==============================================================================
# [8] 한·미 신규 공시·특수상황 레이더 (일간 · 주간 · 월간 각 Top 5)
# ==============================================================================
def scan_kr_new_radar(excluded_codes, corp_to_code):
    excluded_codes = {str(c).strip() for c in (excluded_codes or set())}
    if not DART_API_KEY:
        return {"daily_top5": [], "weekly_top5": [], "monthly_top5": []}

    def _query_window(bgn_de, horizon_label):
        sess = get_session()
        cands = []
        for pblntf_ty in ["B", "D", "I"]:  # B:주요사항보고서, D:지분공시, I:거래소공시
            try:
                resp = sess.get(
                    f"{DART_API_BASE}/list.json",
                    params={
                        "crtfc_key": DART_API_KEY,
                        "bgn_de": bgn_de,
                        "end_de": TODAY_STR,
                        "pblntf_ty": pblntf_ty,
                        "page_count": 100,
                    },
                    timeout=15,
                ).json()
                if not isinstance(resp, dict) or resp.get("status") != "000":
                    continue
                for d in (resp.get("list") or []):
                    sc = (d.get("stock_code") or "").strip()
                    if len(sc) != 6 or sc in excluded_codes:
                        continue
                    rnm = (d.get("report_nm") or "").strip()
                    if any(w in rnm for w in RED_FLAG_WORDS):
                        continue
                    score = 0.0
                    if any(k in rnm for k in ("공개매수", "주식소각", "기업가치제고")):
                        score = 10.0
                    elif any(k in rnm for k in ("자기주식", "대량보유", "최대주주")):
                        score = 8.5
                    elif any(k in rnm for k in ("배당", "단일판매", "공급계약", "무상증자")):
                        score = 7.0
                    if score <= 0:
                        continue
                    rdt = (d.get("rcept_dt") or "").strip()
                    rno = (d.get("rcept_no") or "").strip()
                    cands.append({
                        "ticker": sc,
                        "name": (d.get("corp_name") or sc).strip(),
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                        "score": score,
                        "horizon": horizon_label,
                    })
            except Exception:
                continue

        # 동일 종목 중복 제거 후 최고 점수순 정렬
        best_by_ticker = {}
        for c in cands:
            t = c["ticker"]
            if t not in best_by_ticker or (c["score"], c["date"]) > (best_by_ticker[t]["score"], best_by_ticker[t]["date"]):
                best_by_ticker[t] = c
        ranked = sorted(best_by_ticker.values(), key=lambda x: (x["score"], x["date"]), reverse=True)[:5]

        # 상위 5종목 실시간 시세 보강
        for r in ranked:
            rt = fetch_kr_realtime(r["ticker"])
            r["price"] = rt.get("price")
            r["chg_1d_pct"] = rt.get("chg_pct")
            r["per"] = rt.get("per")
            r["pbr"] = rt.get("pbr")
            r["div_yield_pct"] = rt.get("div_yield")
        return ranked

    return {
        "daily_top5": _query_window(TODAY_STR, "일간"),
        "weekly_top5": _query_window(D7_STR, "주간"),
        "monthly_top5": _query_window(D30_STR, "월간"),
    }


def scan_us_new_radar(excluded_tickers, cik_map):
    excluded_tickers = {str(t).strip().upper() for t in (excluded_tickers or set())}
    sess = get_session()
    results = []

    # 1순위: SEC EDGAR Current Filings Atom 피드 (SC 13D, SC TO-T, 8-K)
    for form_type in ["SC 13D", "SC TO-T", "8-K"]:
        try:
            url = (
                f"https://www.sec.gov/cgi-bin/browse-edgar"
                f"?action=getcurrent&type={form_type.replace(' ', '%20')}"
                f"&company=&dateb=&owner=include&start=0&count=30&output=atom"
            )
            resp = sess.get(url, headers=SEC_HEADERS, timeout=12)
            if resp.status_code != 200:
                continue
            root = ET.fromstring(resp.content)
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for entry in root.findall("atom:entry", ns):
                title = entry.findtext("atom:title", default="", namespaces=ns)
                updated = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
                link_el = entry.find("atom:link", ns)
                href = link_el.attrib.get("href", "") if link_el is not None else ""
                acc_num = href.split("/")[-1].replace("-index.htm", "") if href else "SEC-LIVE"

                cik_m = re.search(r"\((\d{7,10})\)", title)
                tkr = ""
                comp_name = title.split(" - ", 1)[-1].split(" (")[0].strip() if " - " in title else title
                if cik_m:
                    cik_10 = cik_m.group(1).zfill(10)
                    if cik_10 in cik_map:
                        tkr = cik_map[cik_10]["ticker"]
                        comp_name = cik_map[cik_10]["title"]

                if not tkr or tkr in excluded_tickers:
                    continue
                results.append({
                    "ticker": tkr,
                    "name": f"{comp_name} ({tkr})",
                    "form": form_type,
                    "date": updated or TODAY_DASH,
                    "doc_id": acc_num,
                    "url": href or f"https://www.sec.gov/edgar/browse/?CIK={tkr}",
                    "reason": f"SEC EDGAR {form_type} 실시간 공시 포착",
                    "score": 10.0 if "13D" in form_type or "TO-T" in form_type else 8.0,
                })
        except Exception:
            continue

    # 2순위: YF-CATALYST-SCAN 보완 스캔 (상장 티커 매칭 부족 시 자동 가동)
    if len(results) < 5:
        catalyst_pool = [
            ("CVS",   "CVS Health Corp",      "안정적 헬스케어 인프라와 높은 잉여현금흐름 수익률"),
            ("WFC",   "Wells Fargo & Co",     "자산상한 규제 완화 기대 및 적극적 자사주 소각"),
            ("DVN",   "Devon Energy Corp",    "북미 셰일 자산의 탁월한 FCF 창출력과 변동배당"),
            ("CMCSA", "Comcast Corp",         "초고속 통신망 독점력 대비 과도한 저평가 구간"),
            ("C",     "Citigroup Inc",        "글로벌 사업부 구조조정 및 PBR 할인 정상화"),
            ("BMY",   "Bristol-Myers Squibb", "고배당 안전마진 및 신약 파이프라인 재평가"),
            ("PRU",   "Prudential Financial", "견조한 자본비율과 4.8%대 배당 안전마진"),
        ]
        seen = {r["ticker"] for r in results}
        for tkr, cname, chk in catalyst_pool:
            if tkr in excluded_tickers or tkr in seen:
                continue
            m = fetch_yf_metrics(tkr, is_etf=False)
            if not m["price"]:
                continue
            sc = 6.5
            if m["per"] and m["per"] < 13:
                sc += 1.0
            if m["pbr"] and m["pbr"] < 1.5:
                sc += 1.0
            results.append({
                "ticker": tkr,
                "name": f"{cname} ({tkr})",
                "form": "YF-CATALYST-SCAN",
                "date": TODAY_DASH,
                "doc_id": f"YF-{tkr}-{TODAY_STR}",
                "url": f"https://finance.yahoo.com/quote/{tkr}",
                "price": m["price"],
                "chg_1d_pct": m["chg_1d_pct"],
                "per": m["per"],
                "pbr": m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": m["div_yield_pct"],
                "reason": f"{chk} (종합 {sc:.1f}점)",
                "score": sc,
            })

    # 중복 티커 제거 후 상위 5개 확정
    dedup = {}
    for r in results:
        t = r["ticker"]
        if t not in dedup or r["score"] > dedup[t]["score"]:
            dedup[t] = r
    top5 = sorted(dedup.values(), key=lambda x: x["score"], reverse=True)[:5]
    for r in top5:
        if "price" not in r or r["price"] is None:
            m = fetch_yf_metrics(r["ticker"], is_etf=False)
            r["price"] = m["price"]
            r["chg_1d_pct"] = m["chg_1d_pct"]
            r["per"] = m["per"]
            r["pbr"] = m["pbr"]
            r["roe_pct"] = m["roe_pct"]
            r["div_yield_pct"] = m["div_yield_pct"]

    return {
        "scan_mode": "SEC_EDGAR_LIVE" if (top5 and top5[0].get("form") != "YF-CATALYST-SCAN") else "YF-CATALYST-SCAN",
        "integrated_top5": top5,
    }


# ==============================================================================
# [9] 확정 표 렌더링 + AI 버크셔 4인 위원회 리포트 생성 (503/404 폴백 완비)
# ==============================================================================
def render_deterministic_tables(payload):
    lines = []

    # 1. 7대 거시지표 표
    lines.append("## 1. 글로벌 7대 거시·크레딧·금리 지표 대시보드 (1D / 1W / 1M / 6M)")
    lines.append("| 지표명 (소스) | 기준일 | 최신값 | 1D 변동 | 1W 변동 | 1M 변동 | 6M 변동 | 기관 국면 판정 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for m in payload["macro_7"]:
        u = m["unit"]
        lines.append(
            f"| {m['name']} (`{m['id']}`) | {m['latest_date']} | {fmt_val(m['latest'], u)} | "
            f"{fmt_signed(m['chg_1d'], u)} | {fmt_signed(m['chg_1w'], u)} | "
            f"{fmt_signed(m['chg_1m'], u)} | {fmt_signed(m['chg_6m'], u)} | {m['regime']} |"
        )
    lines.append("")

    # 2. 코어 & 관찰 8종목
    lines.append("## 2. 코어 · 관찰 포트폴리오 8종목 실시간 점검")
    lines.append("| 구분 | 종목명 (코드) | 트랙 | 목표비중 | 현재가 | 1D 등락 | 1M / 6M | PER / PBR | 배당률 | 공시·위험 점검 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for c in payload["core_watch"]:
        disc_txt = "이상없음"
        if c["has_red_flag"]:
            disc_txt = f"경고: {c['red_flags'][0]['title'][:18]}"
        elif c["today_disclosures"]:
            disc_txt = f"당일: {c['today_disclosures'][0]['title'][:18]}"
        elif c["latest_disclosure"]:
            disc_txt = f"최근({c['latest_disclosure']['date'][4:]}): {c['latest_disclosure']['title'][:16]}"
        lines.append(
            f"| {c['group']} | **{c['name']}** ({c['ticker']}) | {c['track']} | {c['weight_band']} | "
            f"{fmt_val(c['price'], '원', 0)} | {fmt_signed(c['chg_1d_pct'])} | "
            f"{fmt_signed(c['ret_1m_pct'])} / {fmt_signed(c['ret_6m_pct'])} | "
            f"{fmt_val(c['per'], '배')} / {fmt_val(c['pbr'], '배')} | {fmt_val(c['div_yield_pct'], '%')} | {disc_txt} |"
        )
    lines.append("")

    # 3. 글로벌 10개 권역 ETF
    lines.append("## 3. 글로벌 10개 권역 대표 ETF 자금 흐름 & 추세")
    lines.append("| 권역 | 티커 | ETF명 | 현재가($) | 1D | 1W | 1M | 6M | 추세 상태 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for e in payload["region_etfs"]:
        lines.append(
            f"| {e['region']} | `{e['ticker']}` | {e['name']} | {fmt_val(e['price'])} | "
            f"{fmt_signed(e['chg_1d_pct'])} | {fmt_signed(e['ret_1w_pct'])} | "
            f"{fmt_signed(e['ret_1m_pct'])} | {fmt_signed(e['ret_6m_pct'])} | {e['trend']} |"
        )
    lines.append("")

    # 4. 8개국 30업종 대표주 요약
    lines.append("## 4. 8개국 × 30개 업종 시총 대표주(240종목) 국별 추세 분포")
    lines.append("| 국가 | 전체 | 적극보유(STRONG_HOLD) | 보유유지(HOLD) | 비중축소·관망 | 매도·제외(AVOID) | 대표 강세주 (Top 3) |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- |")
    for c_code in ["KR", "US", "JP", "CN", "TW", "HK", "VN", "IN"]:
        s = payload["sector_leaders"].get(c_code)
        if not s:
            continue
        top3 = ", ".join([f"{x['name']}({x['sector']})" for x in s["top_strong"][:3]]) or "-"
        lines.append(
            f"| **{c_code}** | {s['total']} | {s['strong_hold_cnt']} | {s['hold_cnt']} | "
            f"{s['trim_cnt']} | {s['avoid_cnt']} | {top3} |"
        )
    lines.append("")

    # 5. 배당성장주 Top 80 전 종목 순위표 (직전 리포트 대비 순위 변동 3 (-2) 표기)
    lines.append("## 5. [배당성장주 Top 80] 전 종목 정량 순위 & 직전 대비 순위 변동")
    lines.append("| 순위 (변동) | 국가 | 종목명 (티커) | 섹터 | 보유 | 현재가 | 1D | PER / PBR | ROE | 배당률 | 총점(30) | 선정 증명 근거 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for g in payload["dividend_top80"]:
        held_badge = "코어병합" if g["is_held"] else "후보"
        p_unit = "원" if g["market"] == "KR" else ""
        p_dig = 0 if g["market"] == "KR" else 2
        lines.append(
            f"| **{g['rank_delta_str']}** | {g['market']} | **{g['name']}** (`{g['ticker']}`) | {g['sector']} | {held_badge} | "
            f"{fmt_val(g['price'], p_unit, p_dig)} | {fmt_signed(g['chg_1d_pct'])} | "
            f"{fmt_val(g['per'], '배')} / {fmt_val(g['pbr'], '배')} | {fmt_val(g['roe_pct'], '%', 1)} | "
            f"{fmt_val(g['div_yield_pct'], '%')} | **{g['score']:.2f}** | {g['selection_proof']} |"
        )
    lines.append("")

    # 6. 한·미 신규 레이더
    lines.append("## 6. 한·미 신규 공시 · 특수상황 레이더 Top 5")
    lines.append("### 6-1. 한국(DART) 일간 · 주간 · 월간 특이공시 Top 5")
    lines.append("| 구분 | 접수일 | 종목명 (코드) | 공시 제목 | 현재가 | 1D | PER / PBR | 배당률 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for label, key in [("일간", "daily_top5"), ("주간", "weekly_top5"), ("월간", "monthly_top5")]:
        rows = payload["kr_radar"].get(key) or []
        if not rows:
            lines.append(f"| {label} | - | 해당 기간 신규 특이공시 없음 | - | - | - | - | - |")
        for r in rows:
            lines.append(
                f"| {label} | {r['date']} | **{r['name']}** ({r['ticker']}) | {r['title'][:28]} | "
                f"{fmt_val(r.get('price'), '원', 0)} | {fmt_signed(r.get('chg_1d_pct'))} | "
                f"{fmt_val(r.get('per'), '배')} / {fmt_val(r.get('pbr'), '배')} | {fmt_val(r.get('div_yield_pct'), '%')} |"
            )
    lines.append("")

    lines.append(f"### 6-2. 미국(SEC EDGAR / {payload['us_radar'].get('scan_mode', 'LIVE')}) 특수상황 Top 5")
    lines.append("| 기준일 | 종목명 (티커) | 포착 유형 | 현재가($) | 1D | PER / PBR | ROE | 배당률 | 포착 근거 |")
    lines.append("| --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    us_rows = payload["us_radar"].get("integrated_top5") or []
    if not us_rows:
        lines.append("| - | 포착 종목 없음 | - | - | - | - | - | - | - |")
    for r in us_rows:
        lines.append(
            f"| {r['date']} | **{r['name']}** | {r['form']} | {fmt_val(r.get('price'))} | "
            f"{fmt_signed(r.get('chg_1d_pct'))} | {fmt_val(r.get('per'), '배')} / {fmt_val(r.get('pbr'), '배')} | "
            f"{fmt_val(r.get('roe_pct'), '%', 1)} | {fmt_val(r.get('div_yield_pct'), '%')} | {r['reason']} |"
        )
    lines.append("")
    return "\n".join(lines)


def build_fallback_commentary(payload):
    """Gemini API 일시 장애(503/429/404) 시에도 중단 없이 완결되는 정량 거시·구루 코멘터리"""
    m_map = {m["id"].split(" / ")[0]: m for m in payload["macro_7"]}
    hy = m_map.get("BAMLH0A0HYM2", {})
    vix = m_map.get("VIXCLS", {})
    top3_div = payload["dividend_top80"][:3]
    top3_str = ", ".join([f"{x['name']}({x['score']:.1f}점, 배당 {fmt_val(x['div_yield_pct'], '%')})" for x in top3_div])

    return f"""## 7. AI 버크셔 투자위원회 4인 구루 종합 코멘터리 (정량 폴백 엔진)
- **거시 국면 요약:** 하이일드 스프레드 {fmt_val(hy.get('latest'), '%p')}({hy.get('regime', 'N/A')}), VIX {fmt_val(vix.get('latest'), 'pt')}({vix.get('regime', 'N/A')}) 국면입니다. 신용 스프레드 급등 여부를 최우선 안전장치로 점검하며 자산 안전마진과 현금창출력 중심 배분을 유지합니다.
- **워렌 버핏 (안전마진 & 해자):** 코어 포트폴리오의 **신대양제지**, **남화산업**, **동아지질**, **F&F홀딩스**는 청산가치 대비 현저한 저PBR과 순현금 안전마진을 확보하고 있습니다. 배당성장 상위권({top3_str}) 중 ROE와 잉여현금흐름이 검증된 종목만 선별 편입하십시오.
- **찰리 멍거 (역발상 & 위험 회피):** 유상증자·전환사채(CB/EB) 등 주주가치 희석 Red Flag 공시가 발생한 종목은 이유 불문하고 즉시 배제하십시오.
- **단융핑 (비즈니스 본질 & 주주환원):** 자사주 소각과 실질 배당성향 상향이 동반되는 기업은 장기 복리 효과를 극대화합니다. 주가 단기 변동이 아닌 기업의 5년 후 현금창출력에 집중하십시오.
- **리루 (아시아 가치 & 지배구조 촉매):** 한국 저PBR 지주·우선주 스프레드(현대차우, 코오롱인더우 등)와 홍콩·중국 고배당 국영 우량주의 밸류에이션 정상화 구간을 분할 매수 기회로 활용하십시오.
"""


def generate_ai_report(payload):
    deterministic_md = render_deterministic_tables(payload)
    header_md = f"# [AI 버크셔 투자위원회] 글로벌 가치·배당성장·특수상황 감사 리포트 ({TODAY_DASH})\n\n"

    if not GEMINI_API_KEY:
        return header_md + deterministic_md + "\n" + build_fallback_commentary(payload)

    compact_context = {
        "date": TODAY_DASH,
        "macro_7": payload["macro_7"],
        "core_watch": payload["core_watch"],
        "region_etfs": payload["region_etfs"],
        "sector_summary": {
            k: {
                "strong_hold_cnt": v["strong_hold_cnt"],
                "avoid_cnt": v["avoid_cnt"],
                "top_strong": [x["name"] for x in v["top_strong"][:3]],
                "top_avoid": [x["name"] for x in v["top_avoid"][:3]],
            }
            for k, v in payload["sector_leaders"].items()
        },
        "dividend_top15": payload["dividend_top80"][:15],
        "kr_radar_daily": payload["kr_radar"].get("daily_top5", []),
        "us_radar_top5": payload["us_radar"].get("integrated_top5", []),
    }

    prompt = f"""당신은 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인으로 구성된 'AI 버크셔 투자위원회' 수석 애널리스트입니다.
아래 확정 정량 데이터(JSON)만을 근거로 **섹션 7. AI 버크셔 투자위원회 4인 구루 종합 코멘터리 및 실행 액션 플랜**을 작성하십시오.
표(1~6번 섹션)는 이미 파이썬이 확정 렌더링했으므로 중복 출력하지 말고, 오직 `## 7. AI 버크셔 투자위원회 4인 구루 종합 코멘터리` 섹션만 작성하십시오.

[작성 규칙]
1. 데이터에 없는 수치를 절대 추측하거나 지어내지 마십시오.
2. 거시 7대 지표 국면 진단 → 워렌 버핏 · 찰리 멍거 · 단융핑 · 리루 4인 구루 개별 심층 코멘트 → 최종 위원회 합의 액션 플랜(적극보유 / 비중축소·관망 / 매도·제외 구분) 순으로 작성하십시오.

[확정 수집 데이터]
{json.dumps(compact_context, ensure_ascii=False)}
"""

    client = genai.Client(api_key=GEMINI_API_KEY)
    models_to_try = ["gemini-2.5-flash", "gemini-2.5-flash-lite"]
    ai_commentary = None

    for model_name in models_to_try:
        for attempt in range(2):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.25),
                )
                if resp and resp.text and len(resp.text.strip()) > 100:
                    ai_commentary = resp.text.strip()
                    break
            except Exception as e:
                print(f"[경고] {model_name} 호출 재시도 ({attempt+1}/2): {e}")
                time.sleep(2.0)
        if ai_commentary:
            break

    if not ai_commentary:
        ai_commentary = build_fallback_commentary(payload)

    return header_md + deterministic_md + "\n" + ai_commentary


# ==============================================================================
# [10] 4색 시맨틱 HTML 변환 + Google Docs 동기화 + Naver SMTP 이메일 발송
# ==============================================================================
def apply_four_color_highlights(escaped_html):
    BLUE = "#1d4ed8"
    GREEN = "#15803d"
    RED = "#dc2626"
    PURPLE = "#7e22ce"

    rules = [
        (r"(매도·제외|매도/제외|AVOID|구조적 하락추세\(역배열\)|위험회피\(Risk-Off\)|신용경색·위험회피 경고|변동성 급등·위험회피 경고|금융긴축 경고\(&gt;0\)|고실질금리 압박|조달비용 상승 경고|채권변동성 급등 경고|경고감점)", RED),
        (r"(적극보유\(STRONG_HOLD\)|적극보유|STRONG_HOLD|보유유지\(HOLD\)|위험선호\(Risk-On\)|신용안정·위험선호\(Risk-On\)|저변동성·위험선호\(Risk-On\)|유동성 완화·안정\(&lt;0\)|중기 상승\(정배열\)|정상 우상향·안정|크레딧 수익률 안정|벤치마크 금리 안정|실질금리 안정|채권시장 변동성 안정)", GREEN),
        (r"(비중축소·관망\(TRIM_OR_WATCH\)|비중축소·관망|TRIM_OR_WATCH|주식소각결정|주식소각|자기주식|공개매수|기업가치제고|우선주\+|SC 13D|SC TO-T|YF-CATALYST-SCAN|커브 스티프닝|장단기 역전|경계 구간)", PURPLE),
        (r"(신대양제지|남화산업|동아지질|F&amp;F홀딩스|텔코웨어|KZ정밀|INVENI|SNT홀딩스|현대차우|코오롱인더우|금호석유우|미국 하이일드 채권 스프레드|CBOE VIX 변동성\(공포\) 지수|미국 장단기 금리차)", BLUE),
    ]
    for pattern, color in rules:
        escaped_html = re.sub(pattern, rf'<span style="color:{color};font-weight:700;">\1</span>', escaped_html)
    return escaped_html


def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; color: #1f2937; line-height: 1.55; max-width: 1120px; margin: 0 auto; padding: 16px;">',
        '<div style="border:1px solid #cbd5e1; background:#f8fafc; padding:8px 12px; margin-bottom:14px; font-size:12px;">'
        '<strong>[4색 시맨틱 표기 기준]</strong> '
        '<span style="color:#1d4ed8;font-weight:700;">■ 파랑: 코어·핵심가치주</span> | '
        '<span style="color:#15803d;font-weight:700;">■ 초록: 적극보유·상승추세·완화</span> | '
        '<span style="color:#dc2626;font-weight:700;">■ 빨강: 매도제외·역배열·신용/변동성 경고</span> | '
        '<span style="color:#7e22ce;font-weight:700;">■ 보라: 특수상황 촉매(소각/우선주/13D)·변곡관망</span>'
        '</div>'
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        esc = html.escape(s)
        esc = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", esc)
        esc = re.sub(r"`(.+?)`", r'<code style="background:#f3f4f6;padding:1px 4px;border-radius:3px;font-size:11.5px;">\1</code>', esc)
        return apply_four_color_highlights(esc)

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 10px 0 16px 0; font-size: 12px;">')
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(re.match(r"^:?-{2,}:?$", c) for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#e2e8f0" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f8fafc")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                c_html = _inline_fmt(c).replace("&lt;br&gt;", "<br>")
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 5px 7px; text-align: left;">{c_html}</{tag}>')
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
            html_parts.append('<hr style="border:none;border-top:1px solid #cbd5e1;margin:16px 0;">')
        elif stripped.startswith("# "):
            html_parts.append(f'<h2 style="color:#111827;border-bottom:2px solid #111827;padding-bottom:6px;margin-top:18px;">{_inline_fmt(stripped[2:])}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1d4ed8;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[3:])}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h4 style="color:#7e22ce;margin-top:14px;margin-bottom:6px;">{_inline_fmt(stripped[4:])}</h4>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<div style="margin:4px 0 4px 12px;">• {_inline_fmt(stripped[2:])}</div>')
        elif stripped == "":
            html_parts.append('<div style="height:6px;"></div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;">{_inline_fmt(stripped)}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)


def sync_google_docs(report_md):
    if not GOOGLE_DOCS_ID or not GOOGLE_CREDENTIALS_JSON:
        return
    try:
        from google.oauth2 import service_account
        from googleapiclient.discovery import build

        creds_info = json.loads(GOOGLE_CREDENTIALS_JSON)
        creds = service_account.Credentials.from_service_account_info(
            creds_info, scopes=["https://www.googleapis.com/auth/documents"]
        )
        service = build("docs", "v1", credentials=creds)
        doc = service.documents().get(documentId=GOOGLE_DOCS_ID).execute()
        end_index = doc.get("body", {}).get("content", [{}])[-1].get("endIndex", 1)

        requests_body = []
        if end_index > 2:
            requests_body.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_index - 1}}})
        requests_body.append({"insertText": {"location": {"index": 1}, "text": report_md}})

        service.documents().batchUpdate(documentId=GOOGLE_DOCS_ID, body={"requests": requests_body}).execute()
        print("-> Google Docs 마스터 문서 동기화 완료")
    except Exception as e:
        print(f"[경고] Google Docs 동기화 건너뜀: {e}")


def send_naver_email(subject, report_md, html_body):
    if not NAVER_USER or not NAVER_APP_PW or not RECEIVER_EMAIL:
        print("[안내] NAVER_USER / NAVER_APP_PW 미설정으로 이메일 발송 생략 (로컬 리포트 저장 완료)")
        return
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = f"AI 버크셔 투자위원회 <{NAVER_USER}>"
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(report_md, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as smtp:
        smtp.login(NAVER_USER, NAVER_APP_PW)
        smtp.sendmail(NAVER_USER, [RECEIVER_EMAIL], msg.as_string())
    print(f"-> 이메일 발송 완료: {RECEIVER_EMAIL}")


def save_artifacts(payload, report_md, html_body):
    os.makedirs("reports", exist_ok=True)
    ledger_path = os.path.join("reports", f"berkshire_ledger_{TODAY_STR}.json")
    md_path = os.path.join("reports", f"berkshire_audit_{TODAY_STR}.md")
    html_path = os.path.join("reports", f"berkshire_audit_{TODAY_STR}.html")

    with open(ledger_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_body)
    print(f"-> 산출물 저장 완료: {ledger_path}, {md_path}, {html_path}")


# ==============================================================================
# [11] 메인 파이프라인 실행기
# ==============================================================================
def main():
    print(f"=== [AI 버크셔 투자위원회 v7.1] 글로벌 데이터 수집 시작 ({TODAY_DASH}) ===")

    # [1/5] 7대 거시지표 & DART 기업코드 · SEC EDGAR CIK 매핑 병렬 수집
    print("[1/5] 7대 거시지표 & DART 기업코드 · SEC EDGAR CIK 매핑 병렬 수집 중...")
    with ThreadPoolExecutor(max_workers=3) as ex:
        fut_macro = ex.submit(collect_fred_macro)
        fut_corp = ex.submit(get_corp_map)
        fut_cik = ex.submit(get_sec_cik_map)
        macro_7 = fut_macro.result()
        code_to_corp, corp_to_code, _ = fut_corp.result()
        cik_map = fut_cik.result()

    # [2/5] 글로벌 10개 권역 ETF & 8개국 30업종 시총 대표주(240종목) 수집
    print("[2/5] 글로벌 10개 권역 ETF & 8개국 30업종 시총 대표주(240종목) 수집 중...")
    region_etfs = collect_region_etfs()
    sector_leaders = collect_country_sector_leaders()

    # [3/5] 코어/관찰 8종목 & 배당성장주 Top 80 전 종목 평가
    print("[3/5] 코어/관찰 8종목 & 배당성장주 Top 80 전 종목 평가 중...")
    core_watch = collect_core_and_watch(code_to_corp)
    dividend_top80 = build_grouped_dividend_universe(code_to_corp)

    # [4/5] 한·미 신규 공시·특수상황 레이더 (일간 · 주간 · 월간 각 Top 5) 스캔
    print("[4/5] 한·미 신규 공시·특수상황 레이더 (일간 · 주간 · 월간 각 Top 5) 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        g["ticker"] for g in dividend_top80 if g["market"] == "KR"
    }
    excluded_us = {
        g["ticker"].upper() for g in dividend_top80 if g["market"] == "US"
    }
    kr_radar = scan_kr_new_radar(excluded_kr, corp_to_code)
    us_radar = scan_us_new_radar(excluded_us, cik_map)

    payload = {
        "generated_at": NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST"),
        "date": TODAY_DASH,
        "macro_7": macro_7,
        "core_watch": core_watch,
        "region_etfs": region_etfs,
        "sector_leaders": sector_leaders,
        "dividend_top80": dividend_top80,
        "kr_radar": kr_radar,
        "us_radar": us_radar,
    }

    # [5/5] AI 리포트 생성, 산출물 저장, Google Docs 동기화 및 이메일 발송
    print("[5/5] AI 버크셔 투자위원회 리포트 생성 · 문서 동기화 · 이메일 발송 중...")
    report_md = generate_ai_report(payload)
    html_body = markdown_to_email_html(report_md)
    save_artifacts(payload, report_md, html_body)
    sync_google_docs(report_md)
    send_naver_email(
        subject=f"[AI 버크셔 투자위원회] 글로벌 가치·배당성장 Top 80 & 특수상황 리포트 ({TODAY_DASH})",
        report_md=report_md,
        html_body=html_body,
    )
    print("=== [완료] 전체 파이프라인 정상 종료 ===")


if __name__ == "__main__":
    main()
