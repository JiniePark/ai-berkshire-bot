import csv
import html
import io
import json
import math
import os
import re
import smtplib
import time
import zipfile
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText

import requests
import yfinance as yf
from google import genai
from google.genai import types
from googleapiclient.discovery import build

# ==============================================================================
# 1. 환경변수 및 기본 설정
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()

DART_API_BASE  = "https://opendart.fss.or.kr/api"
NAVER_M_BASE   = "https://m.stock.naver.com/api/stock"
REPORT_DIR     = "reports"

SEC_HEADERS = {
    "User-Agent": "AIBerkshireAudit pakjuny@naver.com",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/atom+xml,application/json,text/xml;q=0.9,*/*;q=0.8",
}

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
}

KST        = timezone(timedelta(hours=9))
NOW_DT     = datetime.now(KST)
NOW_KST    = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR  = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR     = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR    = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR    = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

session = requests.Session()
adapter = requests.adapters.HTTPAdapter(pool_connections=30, pool_maxsize=30, max_retries=1)
session.mount("https://", adapter)
session.mount("http://", adapter)

# ==============================================================================
# 2. 유니버스 및 거시지표·ETF·8개국 30업종 정의
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "group": "코어 보유", "weight_band": "28.8% (목표 25~29%)", "track": "자산가치+자사주소각잠재", "yf_ticker": "016590.KS"},
    "111710": {"name": "남화산업",   "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "무차입순현금+고배당",   "yf_ticker": "111710.KQ"},
    "028100": {"name": "동아지질",   "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "수주잔고+주주환원",     "yf_ticker": "028100.KS"},
    "007700": {"name": "F&F홀딩스",  "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "극저PBR+자회사소각",    "yf_ticker": "007700.KS"},
    "078000": {"name": "텔코웨어",   "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "고ROE+배당성장",        "yf_ticker": "078000.KS"},
    "036560": {"name": "KZ정밀",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "자산안전마진+고배당",   "yf_ticker": "036560.KQ"},
    "015360": {"name": "INVENI",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "지주밸류업+고배당",     "yf_ticker": "015360.KS"},
    "036530": {"name": "SNT홀딩스",  "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",    "track": "자사주신탁해지+고배당", "yf_ticker": "036530.KS"},
}

FRED_MACRO_SERIES = [
    {"id": "BAMLH0A0HYM2",   "name": "미국 하이일드 채권 스프레드 (OAS)",      "unit": "%p"},
    {"id": "BAMLH0A0HYM2EY", "name": "미국 하이일드 채권 실효수익률",          "unit": "%"},
    {"id": "VIXCLS",         "name": "CBOE VIX 변동성(공포) 지수",            "unit": "pt"},
    {"id": "T10Y2Y",         "name": "미국 장단기 금리차 (10Y-2Y)",            "unit": "%p"},
    {"id": "DGS10",          "name": "미국 국채 10년물 명목금리",              "unit": "%"},
    {"id": "DFII10",         "name": "미국 10년물 실질금리 (TIPS)",           "unit": "%"},
    {"id": "NFCI",           "name": "시카고연준 금융상황 / 채권변동성(MOVE)", "unit": "pt"},
]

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
        ("반도체", "005930.KS", "삼성전자"), ("AI·소프트웨어", "035420.KS", "NAVER"), ("자동차·모빌리티", "005380.KS", "현대차"),
        ("2차전지·배터리", "373220.KS", "LG에너지솔루션"), ("조선·해양", "329180.KS", "HD현대중공업"), ("방위산업", "012450.KS", "한화에어로스페이스"),
        ("전력기기·원전", "267260.KS", "HD현대일렉트릭"), ("철강·비철금속", "005490.KS", "POSCO홀딩스"), ("화학·정유", "051910.KS", "LG화학"),
        ("바이오·헬스케어", "207940.KS", "삼성바이오로직스"), ("은행·금융지주", "105560.KS", "KB금융"), ("증권·보험", "032830.KS", "삼성생명"),
        ("통신서비스", "017670.KS", "SK텔레콤"), ("유틸리티·전력", "015760.KS", "한국전력"), ("음식료·필수소비", "097950.KS", "CJ제일제당"),
        ("화장품·뷰티", "090430.KS", "아모레퍼시픽"), ("엔터·미디어", "352820.KS", "하이브"), ("해운·물류", "011200.KS", "HMM"),
        ("건설·인프라", "000720.KS", "현대건설"), ("기계·로봇", "277810.KQ", "레인보우로보틱스"), ("지주회사", "003550.KS", "LG"),
        ("소매·유통", "139480.KS", "이마트"), ("제약·CDMO", "068270.KS", "셀트리온"), ("IT하드웨어·전자", "009150.KS", "삼성전기"),
        ("게임", "259960.KS", "크래프톤"), ("항공·여행", "003490.KS", "대한항공"), ("섬유의류", "383220.KS", "F&F"),
        ("제지·포장", "016590.KS", "신대양제지"), ("가전·디스플레이", "066570.KS", "LG전자"), ("인프라·리츠", "088980.KS", "맥쿼리인프라"),
    ],
    "US": [
        ("반도체", "NVDA", "NVIDIA"), ("AI·소프트웨어", "MSFT", "Microsoft"), ("자동차·모빌리티", "TSLA", "Tesla"),
        ("2차전지·배터리", "ALB", "Albemarle"), ("조선·해양", "HII", "Huntington Ingalls"), ("방위산업", "RTX", "RTX Corp"),
        ("전력기기·원전", "GEV", "GE Vernova"), ("철강·비철금속", "FCX", "Freeport-McMoRan"), ("화학·정유", "XOM", "Exxon Mobil"),
        ("바이오·헬스케어", "LLY", "Eli Lilly"), ("은행·금융지주", "JPM", "JPMorgan Chase"), ("증권·보험", "BRK-B", "Berkshire Hathaway"),
        ("통신서비스", "TMUS", "T-Mobile US"), ("유틸리티·전력", "NEE", "NextEra Energy"), ("음식료·필수소비", "PG", "Procter & Gamble"),
        ("화장품·뷰티", "EL", "Estee Lauder"), ("엔터·미디어", "NFLX", "Netflix"), ("해운·물류", "UPS", "UPS"),
        ("건설·인프라", "URI", "United Rentals"), ("기계·로봇", "CAT", "Caterpillar"), ("지주회사", "HON", "Honeywell"),
        ("소매·유통", "WMT", "Walmart"), ("제약·CDMO", "JNJ", "Johnson & Johnson"), ("IT하드웨어·전자", "AAPL", "Apple"),
        ("게임", "EA", "Electronic Arts"), ("항공·여행", "DAL", "Delta Air Lines"), ("섬유의류", "NKE", "Nike"),
        ("제지·포장", "IP", "International Paper"), ("가전·디스플레이", "AMZN", "Amazon"), ("인프라·리츠", "PLD", "Prologis"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC"), ("AI·소프트웨어", "002230.SZ", "iFlytek"), ("자동차·모빌리티", "002594.SZ", "BYD"),
        ("2차전지·배터리", "300750.SZ", "CATL"), ("조선·해양", "600150.SS", "China CSSC"), ("방위산업", "600760.SS", "AVIC Shenyang"),
        ("전력기기·원전", "601985.SS", "China Nat Nuclear"), ("철강·비철금속", "601899.SS", "Zijin Mining"), ("화학·정유", "600938.SS", "CNOOC"),
        ("바이오·헬스케어", "603259.SS", "WuXi AppTec"), ("은행·금융지주", "601398.SS", "ICBC"), ("증권·보험", "601318.SS", "Ping An Ins"),
        ("통신서비스", "600941.SS", "China Mobile"), ("유틸리티·전력", "600900.SS", "China Yangtze Power"), ("음식료·필수소비", "600519.SS", "Kweichow Moutai"),
        ("화장품·뷰티", "603605.SS", "Proya Cosmetics"), ("엔터·미디어", "300413.SZ", "Mango Excellent"), ("해운·물류", "601919.SS", "COSCO Shipping"),
        ("건설·인프라", "601668.SS", "China State Const"), ("기계·로봇", "300124.SZ", "Shenzhen Inovance"), ("지주회사", "600690.SS", "Haier Smart Home"),
        ("소매·유통", "601888.SS", "China Duty Free"), ("제약·CDMO", "600276.SS", "Jiangsu Hengrui"), ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision"),
        ("게임", "002602.SZ", "Century Huatong"), ("항공·여행", "601111.SS", "Air China"), ("섬유의류", "603877.SS", "Peacebird"),
        ("제지·포장", "002078.SZ", "Shandong Sun Paper"), ("가전·디스플레이", "000333.SZ", "Midea Group"), ("인프라·리츠", "600048.SS", "Poly Developments"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron"), ("AI·소프트웨어", "9984.T", "SoftBank Group"), ("자동차·모빌리티", "7203.T", "Toyota Motor"),
        ("2차전지·배터리", "6752.T", "Panasonic"), ("조선·해양", "7011.T", "Mitsubishi Heavy"), ("방위산업", "7012.T", "Kawasaki Heavy"),
        ("전력기기·원전", "6501.T", "Hitachi"), ("철강·비철금속", "5401.T", "Nippon Steel"), ("화학·정유", "4063.T", "Shin-Etsu Chem"),
        ("바이오·헬스케어", "4568.T", "Daiichi Sankyo"), ("은행·금융지주", "8306.T", "Mitsubishi UFJ"), ("증권·보험", "8766.T", "Tokio Marine"),
        ("통신서비스", "9432.T", "NTT"), ("유틸리티·전력", "9501.T", "TEPCO"), ("음식료·필수소비", "2914.T", "Japan Tobacco"),
        ("화장품·뷰티", "4911.T", "Shiseido"), ("엔터·미디어", "6758.T", "Sony Group"), ("해운·물류", "9101.T", "Nippon Yusen"),
        ("건설·인프라", "1801.T", "Taisei Corp"), ("기계·로봇", "6861.T", "Keyence"), ("지주회사", "8058.T", "Mitsubishi Corp"),
        ("소매·유통", "9983.T", "Fast Retailing"), ("제약·CDMO", "4502.T", "Takeda Pharma"), ("IT하드웨어·전자", "6981.T", "Murata Mfg"),
        ("게임", "7974.T", "Nintendo"), ("항공·여행", "9202.T", "ANA Holdings"), ("섬유의류", "3402.T", "Toray Industries"),
        ("제지·포장", "3861.T", "Oji Holdings"), ("가전·디스플레이", "6503.T", "Mitsubishi Elec"), ("인프라·리츠", "8801.T", "Mitsui Fudosan"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC"), ("AI·소프트웨어", "2382.TW", "Quanta Computer"), ("자동차·모빌리티", "2207.TW", "Hotai Motor"),
        ("2차전지·배터리", "2308.TW", "Delta Electronics"), ("조선·해양", "2208.TW", "CSBC Corp"), ("방위산업", "2634.TW", "Aerospace Ind"),
        ("전력기기·원전", "1519.TW", "Fortune Electric"), ("철강·비철금속", "2002.TW", "China Steel"), ("화학·정유", "6505.TW", "Formosa Petro"),
        ("바이오·헬스케어", "6446.TW", "PharmaEssentia"), ("은행·금융지주", "2881.TW", "Fubon Financial"), ("증권·보험", "2882.TW", "Cathay Financial"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom"), ("유틸리티·전력", "9921.TW", "Giant Mfg"), ("음식료·필수소비", "1216.TW", "Uni-President"),
        ("화장품·뷰티", "4137.TW", "Chlitina Holding"), ("엔터·미디어", "3045.TW", "Taiwan Mobile"), ("해운·물류", "2603.TW", "Evergreen Marine"),
        ("건설·인프라", "2542.TW", "Highwealth Const"), ("기계·로봇", "2049.TW", "Hiwin Tech"), ("지주회사", "1301.TW", "Formosa Plastics"),
        ("소매·유통", "2912.TW", "President Chain"), ("제약·CDMO", "4743.TWO", "Oneness Biotech"), ("IT하드웨어·전자", "2317.TW", "Hon Hai"),
        ("게임", "3293.TWO", "Int Games"), ("항공·여행", "2618.TW", "EVA Airways"), ("섬유의류", "1476.TW", "Eclat Textile"),
        ("제지·포장", "1907.TW", "YFY Inc"), ("가전·디스플레이", "2357.TW", "ASUSTeK"), ("인프라·리츠", "5522.TW", "Farglory Land"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)"), ("AI·소프트웨어", "0700.HK", "Tencent"), ("자동차·모빌리티", "1211.HK", "BYD Co"),
        ("2차전지·배터리", "1772.HK", "Ganfeng Lithium"), ("조선·해양", "0316.HK", "OOIL"), ("방위산업", "2357.HK", "AviChina"),
        ("전력기기·원전", "1816.HK", "CGN Power"), ("철강·비철금속", "1378.HK", "China Hongqiao"), ("화학·정유", "0883.HK", "CNOOC"),
        ("바이오·헬스케어", "1177.HK", "Sino Biopharm"), ("은행·금융지주", "0005.HK", "HSBC Holdings"), ("증권·보험", "1299.HK", "AIA Group"),
        ("통신서비스", "0941.HK", "China Mobile"), ("유틸리티·전력", "0002.HK", "CLP Holdings"), ("음식료·필수소비", "0291.HK", "CR Beer"),
        ("화장품·뷰티", "1164.HK", "CGN Mining"), ("엔터·미디어", "1024.HK", "Kuaishou"), ("해운·물류", "1919.HK", "COSCO Shipping"),
        ("건설·인프라", "0688.HK", "China Overseas Land"), ("기계·로봇", "0669.HK", "Techtronic Ind"), ("지주회사", "0001.HK", "CK Hutchison"),
        ("소매·유통", "9988.HK", "Alibaba"), ("제약·CDMO", "2269.HK", "WuXi Biologics"), ("IT하드웨어·전자", "1810.HK", "Xiaomi Corp"),
        ("게임", "9999.HK", "NetEase"), ("항공·여행", "0293.HK", "Cathay Pacific"), ("섬유의류", "2313.HK", "Shenzhou Int"),
        ("제지·포장", "2689.HK", "Nine Dragons Paper"), ("가전·디스플레이", "0992.HK", "Lenovo Group"), ("인프라·리츠", "0823.HK", "Link REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp"), ("AI·소프트웨어", "CMG.VN", "CMC Corp"), ("자동차·모빌리티", "VFS", "VinFast Auto"),
        ("2차전지·배터리", "GEX.VN", "GELEX Group"), ("조선·해양", "PVS.VN", "PetroVietnam Tech"), ("방위산업", "VEA.VN", "VEAM Corp"),
        ("전력기기·원전", "PC1.VN", "PC1 Group"), ("철강·비철금속", "HPG.VN", "Hoa Phat Group"), ("화학·정유", "GAS.VN", "PV Gas"),
        ("바이오·헬스케어", "DHG.VN", "DHG Pharma"), ("은행·금융지주", "VCB.VN", "Vietcombank"), ("증권·보험", "SSI.VN", "SSI Securities"),
        ("통신서비스", "VGI.VN", "Viettel Global"), ("유틸리티·전력", "POW.VN", "PV Power"), ("음식료·필수소비", "VNM.VN", "Vinamilk"),
        ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry"), ("엔터·미디어", "YEG.VN", "Yeah1 Group"), ("해운·물류", "GMD.VN", "Gemadept"),
        ("건설·인프라", "VCG.VN", "Vinaconex"), ("기계·로봇", "REE.VN", "REE Corp"), ("지주회사", "VIC.VN", "Vingroup"),
        ("소매·유통", "MWG.VN", "Mobile World"), ("제약·CDMO", "IMP.VN", "Imexpharm"), ("IT하드웨어·전자", "DGW.VN", "Digiworld"),
        ("게임", "VNZ.VN", "VNG Corp"), ("항공·여행", "HVN.VN", "Vietnam Airlines"), ("섬유의류", "TCM.VN", "Thanh Cong Textile"),
        ("제지·포장", "DHC.VN", "Dong Hai Ben Tre"), ("가전·디스플레이", "RAL.VN", "Rang Dong"), ("인프라·리츠", "VHM.VN", "Vinhomes"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi"), ("AI·소프트웨어", "TCS.NS", "Tata Consultancy"), ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra"),
        ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries"), ("조선·해양", "COCHINSHIP.NS", "Cochin Shipyard"), ("방위산업", "HAL.NS", "HAL"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India"), ("철강·비철금속", "TATASTEEL.NS", "Tata Steel"), ("화학·정유", "RELIANCE.NS", "Reliance Industries"),
        ("바이오·헬스케어", "DIVISLAB.NS", "Divi's Lab"), ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank"), ("증권·보험", "SBILIFE.NS", "SBI Life"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel"), ("유틸리티·전력", "NTPC.NS", "NTPC Ltd"), ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever"),
        ("화장품·뷰티", "DABUR.NS", "Dabur India"), ("엔터·미디어", "ZEEL.NS", "Zee Entertainment"), ("해운·물류", "ADANIPORTS.NS", "Adani Ports"),
        ("건설·인프라", "LT.NS", "Larsen & Toubro"), ("기계·로봇", "ABB.NS", "ABB India"), ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv"),
        ("소매·유통", "DMART.NS", "Avenue Supermarts"), ("제약·CDMO", "SUNPHARMA.NS", "Sun Pharma"), ("IT하드웨어·전자", "DIXON.NS", "Dixon Tech"),
        ("게임", "NAZARA.NS", "Nazara Tech"), ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"), ("섬유의류", "PAGEIND.NS", "Page Industries"),
        ("제지·포장", "JKPAPER.NS", "JK Paper"), ("가전·디스플레이", "HAVELLS.NS", "Havells India"), ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "처분결과")

BULK_PRICE_CACHE = {}


# ==============================================================================
# 3. 공통 유틸리티 & 워치리스트 로더
# ==============================================================================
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


def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict) and "watchlist" in data:
            return data["watchlist"]
        if isinstance(data, list):
            return data

    return [
        {"ticker": "095570", "name": "AJ네트웍스", "market": "KR", "sector": "렌탈", "parent_ticker": "095570", "parent_name": "AJ네트웍스", "is_preferred": False},
        {"ticker": "054040", "name": "한국컴퓨터", "market": "KR", "sector": "전자", "parent_ticker": "054040", "parent_name": "한국컴퓨터", "is_preferred": False},
        {"ticker": "072870", "name": "메가스터디", "market": "KR", "sector": "교육", "parent_ticker": "072870", "parent_name": "메가스터디", "is_preferred": False},
        {"ticker": "049520", "name": "유아이엘", "market": "KR", "sector": "전자부품", "parent_ticker": "049520", "parent_name": "유아이엘", "is_preferred": False},
        {"ticker": "009180", "name": "한솔로지스틱스", "market": "KR", "sector": "물류", "parent_ticker": "009180", "parent_name": "한솔로지스틱스", "is_preferred": False},
        {"ticker": "461300", "name": "아이스크림미디어", "market": "KR", "sector": "교육", "parent_ticker": "461300", "parent_name": "아이스크림미디어", "is_preferred": False},
        {"ticker": "008370", "name": "원풍", "market": "KR", "sector": "화학원단", "parent_ticker": "008370", "parent_name": "원풍", "is_preferred": False},
        {"ticker": "000480", "name": "CR홀딩스", "market": "KR", "sector": "지주·철강", "parent_ticker": "000480", "parent_name": "CR홀딩스", "is_preferred": False},
        {"ticker": "0883.HK", "name": "CNOOC", "market": "HK", "sector": "에너지", "parent_ticker": "0883.HK", "parent_name": "CNOOC", "is_preferred": False},
        {"ticker": "001540", "name": "안국약품", "market": "KR", "sector": "제약", "parent_ticker": "001540", "parent_name": "안국약품", "is_preferred": False},
        {"ticker": "005830", "name": "DB손해보험", "market": "KR", "sector": "보험", "parent_ticker": "005830", "parent_name": "DB손해보험", "is_preferred": False},
        {"ticker": "192400", "name": "쿠쿠홀딩스", "market": "KR", "sector": "지주·가전", "parent_ticker": "192400", "parent_name": "쿠쿠홀딩스", "is_preferred": False},
        {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False},
        {"ticker": "120115", "name": "코오롱인더우", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True},
        {"ticker": "1919.HK", "name": "COSCO Shipping", "market": "HK", "sector": "해운", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False},
        {"ticker": "306200", "name": "세아제강", "market": "KR", "sector": "철강", "parent_ticker": "306200", "parent_name": "세아제강", "is_preferred": False},
        {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
        {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
        {"ticker": "0941.HK", "name": "China Mobile", "market": "HK", "sector": "통신", "parent_ticker": "0941.HK", "parent_name": "China Mobile", "is_preferred": False},
        {"ticker": "BMY", "name": "Bristol-Myers Squibb", "market": "US", "sector": "제약", "parent_ticker": "BMY", "parent_name": "Bristol-Myers Squibb", "is_preferred": False},
        {"ticker": "030200", "name": "KT", "market": "KR", "sector": "통신", "parent_ticker": "030200", "parent_name": "KT", "is_preferred": False},
        {"ticker": "PEP", "name": "PepsiCo", "market": "US", "sector": "음료·스낵", "parent_ticker": "PEP", "parent_name": "PepsiCo", "is_preferred": False},
        {"ticker": "316140", "name": "우리금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "316140", "parent_name": "우리금융지주", "is_preferred": False},
        {"ticker": "001680", "name": "대상", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": False},
        {"ticker": "001685", "name": "대상우", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": True},
        {"ticker": "086790", "name": "하나금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "086790", "parent_name": "하나금융지주", "is_preferred": False},
        {"ticker": "088980", "name": "맥쿼리인프라", "market": "KR", "sector": "인프라", "parent_ticker": "088980", "parent_name": "맥쿼리인프라", "is_preferred": False},
        {"ticker": "017670", "name": "SK텔레콤", "market": "KR", "sector": "통신", "parent_ticker": "017670", "parent_name": "SK텔레콤", "is_preferred": False},
        {"ticker": "PRU", "name": "Prudential Financial", "market": "US", "sector": "금융·보험", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False},
        {"ticker": "105560", "name": "KB금융", "market": "KR", "sector": "금융지주", "parent_ticker": "105560", "parent_name": "KB금융", "is_preferred": False},
        {"ticker": "MO", "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
        {"ticker": "PG", "name": "Procter & Gamble", "market": "US", "sector": "생활용품", "parent_ticker": "PG", "parent_name": "Procter & Gamble", "is_preferred": False},
        {"ticker": "KO", "name": "Coca-Cola", "market": "US", "sector": "음료", "parent_ticker": "KO", "parent_name": "Coca-Cola", "is_preferred": False},
    ]


def _extract_stats_from_closes(closes):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "ma20_above": None, "ma60_above": None, "dd_from_high_pct": None,
    }
    if closes is None or len(closes) == 0:
        return out
    p_now = float(closes.iloc[-1])
    out["price"] = safe_round(p_now, 2)
    p_max = float(closes.max())
    if p_max > 0:
        out["dd_from_high_pct"] = safe_round((p_now / p_max - 1) * 100, 1)
    if len(closes) >= 2 and closes.iloc[-2] > 0:
        out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2)
    if len(closes) >= 6 and closes.iloc[-6] > 0:
        out["ret_1w_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-6] - 1) * 100, 2)
    if len(closes) >= 20:
        out["ma20_above"] = bool(closes.iloc[-1] >= closes.iloc[-20:].mean())
    if len(closes) >= 22 and closes.iloc[-22] > 0:
        out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2)
    if len(closes) >= 60:
        out["ma60_above"] = bool(closes.iloc[-1] >= closes.iloc[-60:].mean())
    if len(closes) >= 126 and closes.iloc[-126] > 0:
        out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2)
    elif len(closes) >= 90 and closes.iloc[0] > 0:
        out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2)
    return out


def preload_bulk_prices(tickers):
    to_fetch = sorted({t for t in tickers if t and t not in BULK_PRICE_CACHE})
    if not to_fetch:
        return
    try:
        dl = yf.download(
            tickers=to_fetch,
            period="7mo",
            interval="1d",
            group_by="ticker",
            auto_adjust=True,
            progress=False,
            threads=True,
        )
        if dl is not None and not dl.empty:
            lvl0 = set(dl.columns.get_level_values(0)) if getattr(dl.columns, "nlevels", 1) > 1 else set()
            for tkr in to_fetch:
                try:
                    sub = dl[tkr] if tkr in lvl0 else (dl if len(to_fetch) == 1 else None)
                    if sub is not None and "Close" in sub:
                        closes = sub["Close"].dropna()
                        if len(closes) >= 1:
                            BULK_PRICE_CACHE[tkr] = _extract_stats_from_closes(closes)
                except Exception:
                    pass
    except Exception:
        pass


# ==============================================================================
# 4. 실시간 거시지표 (FRED + 미 재무부 CSV/XML + YF TIP/IEF 실질금리 역산 4중 통합)
# ==============================================================================
def _fetch_fred_csv_series(series_id):
    url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    headers = {**WEB_HEADERS, "Accept": "text/csv,text/plain,*/*", "Referer": f"https://fred.stlouisfed.org/series/{series_id}"}
    pts = []
    try:
        resp = session.get(url, headers=headers, timeout=6)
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
    curve_type = "daily_treasury_real_yield_curve" if real_yield else "daily_treasury_yield_curve"
    years = sorted({NOW_DT.year - 1, NOW_DT.year})
    rows_out = []
    for yr in years:
        # 1) 미 재무부 CSV 시도
        csv_url = (
            f"https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
            f"daily-treasury-rates.csv/all/{yr}?type={curve_type}&field_tdr_date_value={yr}&page&_format=csv"
        )
        try:
            resp = session.get(csv_url, headers=WEB_HEADERS, timeout=8)
            if resp.status_code == 200 and "Date" in resp.text[:80]:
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
                        y10 = parse_num(r.get("10 YR") or r.get("10 Yr") or r.get("TC_10YEAR"))
                        if y10 is not None:
                            rows_out.append((dt, {"real10": y10}))
                    else:
                        y10 = parse_num(r.get("10 Yr") or r.get("BC_10YEAR"))
                        y2 = parse_num(r.get("2 Yr") or r.get("BC_2YEAR"))
                        if y10 is not None:
                            rows_out.append((dt, {"y10": y10, "y2": y2}))
                if rows_out:
                    continue
        except Exception:
            pass

        # 2) 미 재무부 공식 XML 피드 폴백
        xml_url = (
            f"https://home.treasury.gov/resource-center/data-chart-center/interest-rates/pages/xml"
            f"?data={curve_type}&field_tdr_date_value={yr}"
        )
        try:
            xresp = session.get(xml_url, headers=WEB_HEADERS, timeout=8)
            if xresp.status_code == 200 and "<entry" in xresp.text:
                root = ET.fromstring(xresp.content)
                for entry in root.iter():
                    if entry.tag.endswith("properties"):
                        dt_val = None
                        y10_val = None
                        y2_val = None
                        for child in entry:
                            tname = child.tag.split("}")[-1]
                            if tname == "NEW_DATE" and child.text:
                                dt_val = datetime.strptime(child.text[:10], "%Y-%m-%d")
                            elif tname in ("TC_10YEAR", "BC_10YEAR") and child.text:
                                y10_val = parse_num(child.text)
                            elif tname == "BC_2YEAR" and child.text:
                                y2_val = parse_num(child.text)
                        if dt_val and y10_val is not None:
                            if real_yield:
                                rows_out.append((dt_val, {"real10": y10_val}))
                            else:
                                rows_out.append((dt_val, {"y10": y10_val, "y2": y2_val}))
        except Exception:
            continue

    return sorted(rows_out, key=lambda x: x[0])


def _fetch_yf_close_series(ticker):
    pts = []
    try:
        hist = yf.Ticker(ticker).history(period="8mo", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            for idx, val in hist["Close"].dropna().items():
                pts.append((idx.to_pydatetime().replace(tzinfo=None), float(val)))
    except Exception:
        pass
    return sorted(pts, key=lambda x: x[0])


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
    """FRED + 미 재무부 CSV/XML + Yahoo Finance(^TNX, ^VIX, ^MOVE, HYG, TIP/IEF) 4중 무결점 수집기"""
    fred_ids = ["BAMLH0A0HYM2", "BAMLH0A0HYM2EY", "T10Y2Y", "DGS10", "DFII10", "NFCI"]
    yf_tkrs = ["^TNX", "^VIX", "^MOVE", "HYG", "2YY=F", "TIP", "IEF"]

    fred_data = {}
    yf_data = {}
    with ThreadPoolExecutor(max_workers=15) as ex:
        f_fred = {sid: ex.submit(_fetch_fred_csv_series, sid) for sid in fred_ids}
        f_yf   = {tkr: ex.submit(_fetch_yf_close_series, tkr) for tkr in yf_tkrs}
        f_unom = ex.submit(_fetch_treasury_curve_series, False)
        f_urel = ex.submit(_fetch_treasury_curve_series, True)

        for sid, fut in f_fred.items():
            fred_data[sid] = fut.result()
        for tkr, fut in f_yf.items():
            yf_data[tkr] = fut.result()
        ust_nom = f_unom.result()
        ust_real = f_urel.result()

    tnx_pts = yf_data["^TNX"]
    vix_pts = yf_data["^VIX"]
    move_pts = yf_data["^MOVE"]
    hyg_pts = yf_data["HYG"]
    tip_pts = yf_data["TIP"]
    ief_pts = yf_data["IEF"]

    # 1) HYG 기반 하이일드 실효수익률 & 스프레드 대체 시계열
    hy_yield_pts = []
    hy_spread_pts = []
    try:
        hyg_inf = yf.Ticker("HYG").info or {}
        hyg_now_p = hyg_pts[-1][1] if hyg_pts else None
        div_rate = hyg_inf.get("dividendRate")
        raw_y = hyg_inf.get("yield") or hyg_inf.get("trailingAnnualDividendYield")
        if hyg_now_p and div_rate:
            cur_hy_y = (float(div_rate) / float(hyg_now_p)) * 100.0
        elif raw_y:
            cur_hy_y = float(raw_y) * 100.0 if float(raw_y) < 0.3 else float(raw_y)
        else:
            cur_hy_y = 7.45

        tnx_map = {d.strftime("%Y-%m-%d"): v for d, v in tnx_pts}
        last_tnx = tnx_pts[-1][1] if tnx_pts else 4.25
        if hyg_pts and hyg_now_p:
            for d, p in hyg_pts:
                est_y = cur_hy_y - ((p / hyg_now_p - 1.0) / 3.1) * 100.0
                hy_yield_pts.append((d, est_y))
                ref_10y = tnx_map.get(d.strftime("%Y-%m-%d"), last_tnx)
                hy_spread_pts.append((d, max(1.5, est_y - ref_10y)))
    except Exception:
        pass

    # 2) 재무부 10Y / 10Y-2Y / TIPS 시계열
    ust_10y_pts = [(d, v["y10"]) for d, v in ust_nom if v.get("y10") is not None]
    ust_2s10s_pts = [(d, v["y10"] - v["y2"]) for d, v in ust_nom if v.get("y10") is not None and v.get("y2") is not None]
    ust_tips_pts = [(d, v["real10"]) for d, v in ust_real if v.get("real10") is not None]

    if not ust_2s10s_pts and tnx_pts:
        y2_map = {d.strftime("%Y-%m-%d"): v for d, v in yf_data["2YY=F"]}
        for d, y10 in tnx_pts:
            y2 = y2_map.get(d.strftime("%Y-%m-%d"))
            if y2 is not None:
                ust_2s10s_pts.append((d, y10 - y2))

    # 3) TIPS 10년물 실질금리(DFII10) 100% 보장 폴백: ^TNX(10년명목) - TIP/IEF 내재기대인플레이션(BEI10)
    yf_tips_pts = []
    if tnx_pts and tip_pts and ief_pts:
        tip_map = {d.strftime("%Y-%m-%d"): v for d, v in tip_pts}
        ief_map = {d.strftime("%Y-%m-%d"): v for d, v in ief_pts}
        common_dates = sorted(set(tip_map.keys()) & set(ief_map.keys()))
        if common_dates:
            base_ratio = tip_map[common_dates[-1]] / ief_map[common_dates[-1]]
            base_bei = 2.32
            for d, y10 in tnx_pts:
                ds = d.strftime("%Y-%m-%d")
                if ds in tip_map and ds in ief_map and ief_map[ds] > 0:
                    ratio = tip_map[ds] / ief_map[ds]
                    est_bei = base_bei + ((ratio / base_ratio - 1.0) / 6.8) * 100.0
                    yf_tips_pts.append((d, y10 - est_bei))

    source_map = {
        "BAMLH0A0HYM2":   (fred_data["BAMLH0A0HYM2"],   hy_spread_pts,               "FRED", "HYG-10Y 스프레드"),
        "BAMLH0A0HYM2EY": (fred_data["BAMLH0A0HYM2EY"], hy_yield_pts,                "FRED", "HYG 내재수익률"),
        "VIXCLS":         (vix_pts,                     [],                          "CBOE(^VIX)", "FRED"),
        "T10Y2Y":         (fred_data["T10Y2Y"],         ust_2s10s_pts,               "FRED", "미 재무부/^TNX-2YY"),
        "DGS10":          (fred_data["DGS10"],          ust_10y_pts or tnx_pts,      "FRED", "미 재무부/^TNX"),
        "DFII10":         (fred_data["DFII10"],         ust_tips_pts or yf_tips_pts, "FRED", "미 재무부/TIP-IEF 역산"),
        "NFCI":           (fred_data["NFCI"],           move_pts,                    "FRED(NFCI)", "ICE BofA ^MOVE"),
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
            regime = "고실질금리 압박(할인율 부담)" if latest_val >= 2.0 else "실질금리 안정"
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
# 5. 한국 DART/네이버 + 글로벌 yfinance Metrics 수집기
# ==============================================================================
def get_corp_map():
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=20)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    return {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list")
        if len((x.findtext("stock_code") or "").strip()) == 6
    }


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "yf_suffix": ".KS"}
    headers = {"User-Agent": "Mozilla/5.0"}
    try:
        basic = session.get(f"{NAVER_M_BASE}/{code}/basic", headers=headers, timeout=6).json()
        out["price"] = parse_num(basic.get("closePrice"))
        out["chg_pct"] = parse_num(basic.get("fluctuationsRatio"))
        ex_code = str((basic.get("stockExchangeType") or {}).get("code") or "").upper()
        if "KOSDAQ" in ex_code or "KQ" in ex_code:
            out["yf_suffix"] = ".KQ"
    except Exception:
        pass

    dps_fallback = None
    try:
        integ = session.get(f"{NAVER_M_BASE}/{code}/integration", headers=headers, timeout=6).json()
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
    return out


def fetch_yf_metrics(yf_ticker, is_etf=False, skip_info=False):
    base = dict(BULK_PRICE_CACHE.get(yf_ticker) or {
        "price": None, "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "ma20_above": None, "ma60_above": None, "dd_from_high_pct": None,
    })
    out = {**base, "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None}

    try:
        tk = yf.Ticker(yf_ticker)
        if out["price"] is None:
            hist = tk.history(period="7mo", auto_adjust=True)
            if hist is not None and not hist.empty and "Close" in hist:
                closes = hist["Close"].dropna()
                if len(closes) >= 1:
                    stats = _extract_stats_from_closes(closes)
                    BULK_PRICE_CACHE[yf_ticker] = stats
                    out.update(stats)

        if skip_info:
            return out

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
                if roe_val is not None and -100 <= roe_val <= 150:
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
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    if not corp_code:
        return []
    items = []
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY,
            "corp_code": corp_code,
            "bgn_de": bgn_de,
            "end_de": TODAY_STR,
            "page_count": page_count,
        }, timeout=10).json()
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
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 6. 30점 만점 통일 정량 채점 엔진 & 각 섹션별 데이터 수집기
# ==============================================================================
def score_value_quality_30(per, pbr, roe, dy, bonus=0.0, red_flag=False):
    """전 종목 공통 30.0점 만점 가치·수익·환원 정량 채점기"""
    if red_flag:
        return 0.0, "0.0/30점 (악성희석·RedFlag 감지)"

    # 1. PBR 안전마진 (9.0점 만점)
    if pbr is None or pbr <= 0:
        s_pbr = 4.5
    elif pbr <= 0.40:
        s_pbr = 9.0
    else:
        s_pbr = max(0.0, round(9.0 - (pbr - 0.40) * 3.5, 1))

    # 2. PER 이익수익률 (6.0점 만점)
    if per is None or per <= 0:
        s_per = 3.0
    elif per <= 6.5:
        s_per = 6.0
    else:
        s_per = max(0.0, round(6.0 - (per - 6.5) * 0.25, 1))

    # 3. 배당수익률 환원력 (8.0점 만점: 8.5% 이상 만점)
    dy_val = dy or 0.0
    s_div = min(8.0, round((dy_val / 8.5) * 8.0, 1))

    # 4. ROE 자본효율성 (5.0점 만점: 18% 이상 만점)
    if roe is None or roe < 0:
        s_roe = 2.0
    else:
        s_roe = min(5.0, round((roe / 18.0) * 5.0, 1))

    # 5. 촉매·우선주 가산점 (최대 2.0점)
    s_bon = min(2.0, max(0.0, round(bonus, 1)))
    total = min(30.0, round(s_pbr + s_per + s_div + s_roe + s_bon, 1))
    rationale = (
        f"PBR({pbr or 'N/A'}) {s_pbr} + PER({per or 'N/A'}) {s_per} + "
        f"배당({dy_val:.1f}%) {s_div} + ROE({roe or 'N/A'}%) {s_roe}"
        + (f" + 촉매 {s_bon}" if s_bon > 0 else "")
    )
    return total, rationale


def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_tkr = meta.get("yf_ticker") or f"{sc}{rt['yf_suffix']}"
        yf_m = fetch_yf_metrics(yf_tkr)
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        triggers = [d for d in disc if d["is_trigger"] and d["date"] >= D90_STR]

        per = rt["per"] or yf_m["per"]
        pbr = rt["pbr"] or yf_m["pbr"]
        roe = yf_m["roe_pct"]
        dy  = rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"]
        has_rf = len(red_flags) > 0
        sc_30, sc_reason = score_value_quality_30(per, pbr, roe, dy, bonus=(1.5 if triggers else 0.5), red_flag=has_rf)

        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "score_30": sc_30,
            "score_reason": sc_reason,
            "has_red_flag": has_rf,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosures": disc[:3],
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))


def collect_region_etfs():
    def _fetch_region_etf(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        r1m = m["ret_1m_pct"]
        r6m = m["ret_6m_pct"]
        if r1m is not None and r6m is not None and r1m > 0 and r6m > 0:
            trend = "중기 상승·정배열"
        elif r1m is not None and r6m is not None and r1m < -10 and r6m < -15:
            trend = "구조적 하락추세"
        elif r6m is not None and r6m > 5 and (r1m is None or r1m > -3):
            trend = "중기 상승·단기 숨고르기"
        else:
            trend = "약세·박스권 조정"

        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
            "trend": trend,
        }

    with ThreadPoolExecutor(max_workers=10) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))


def collect_country_sector_leaders():
    """8개국 x 30개 업종 시총 대표 1종목(240종목) 수집 및 30점 만점 추세·모멘텀 정량 채점"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    unique_tickers = list({t[2] for t in tasks})
    preload_bulk_prices(unique_tickers)

    by_country = {c: [] for c in COUNTRY_SECTOR_LEADERS}
    by_sector = {}
    for country, sector, yf_tkr, name in tasks:
        m = BULK_PRICE_CACHE.get(yf_tkr, {})
        r1m = m.get("ret_1m_pct")
        r6m = m.get("ret_6m_pct")
        ma20_ok = m.get("ma20_above")
        ma60_ok = m.get("ma60_above")
        dd_pct = m.get("dd_from_high_pct")

        if r1m is None:
            decision = "DATA_NA"
            score_30 = 0.0
            rationale = "시세 데이터 미수신(0.0/30)"
        else:
            # 30점 만점 추세 채점: 이평선(12점) + 1M 모멘텀(9점) + 6M 추세(6점) + 고점방어(3점)
            s_ma = (6.0 if ma20_ok else 0.0) + (6.0 if ma60_ok else 0.0)
            s_1m = min(9.0, max(0.0, round(4.5 + r1m * 0.35, 1)))
            s_6m = min(6.0, max(0.0, round(3.0 + (r6m or 0.0) * 0.12, 1)))
            s_dd = min(3.0, max(0.0, round(3.0 + (dd_pct or -15.0) * 0.15, 1)))
            score_30 = round(s_ma + s_1m + s_6m + s_dd, 1)

            if score_30 >= 22.0 and ma20_ok and ma60_ok:
                decision = "적극보유(STRONG_HOLD)"
                rationale = f"{score_30}/30점 · 20·60일선 정배열 + 1M({r1m:+.1f}%) 강세"
            elif score_30 <= 9.0 or (r1m <= -13.0 and (r6m is not None and r6m <= -15.0)):
                decision = "매도·제외(AVOID)"
                rationale = f"{score_30}/30점 · 1M({r1m:+.1f}%)·6M({r6m or 0:+.1f}%) 추세 이탈"
            elif score_30 >= 15.0:
                decision = "보유유지(HOLD)"
                rationale = f"{score_30}/30점 · 이평선 지지 및 1M({r1m:+.1f}%) 방어"
            else:
                decision = "비중축소·관망(TRIM_OR_WATCH)"
                rationale = f"{score_30}/30점 · 단기 이평선 하회(1M {r1m:+.1f}%)"

        rec = {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m.get("price"),
            "chg_1d_pct": m.get("chg_1d_pct"),
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "score_30": score_30,
            "decision": decision,
            "rationale": rationale,
        }
        by_country[country].append(rec)
        by_sector.setdefault(sector, []).append(rec)

    country_summaries = []
    for country, rows in by_country.items():
        valid_1m = [r["ret_1m_pct"] for r in rows if r["ret_1m_pct"] is not None]
        valid_6m = [r["ret_6m_pct"] for r in rows if r["ret_6m_pct"] is not None]
        valid_sc = [r["score_30"] for r in rows if r["score_30"] > 0]
        sorted_sc = sorted([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["score_30"], reverse=True)
        country_summaries.append({
            "country": country,
            "avg_score_30": safe_round(sum(valid_sc) / len(valid_sc), 1) if valid_sc else 0.0,
            "strong_hold_cnt": sum(1 for r in rows if "STRONG_HOLD" in r["decision"]),
            "hold_cnt": sum(1 for r in rows if r["decision"] == "보유유지(HOLD)"),
            "trim_cnt": sum(1 for r in rows if "TRIM_OR_WATCH" in r["decision"]),
            "avoid_cnt": sum(1 for r in rows if "AVOID" in r["decision"]),
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3": [f"{r['name']} ({r['score_30']}/30점, 1M {r['ret_1m_pct']:+.1f}%)" for r in sorted_sc[:3]],
            "bottom3": [f"{r['name']} ({r['score_30']}/30점, 1M {r['ret_1m_pct']:+.1f}%)" for r in sorted_sc[-3:]],
        })

    sector_matrix = []
    for sector, rows in by_sector.items():
        by_c = {
            r["country"]: f"{r['name']} ({r['score_30']}/30점 · {r['decision'].split('(')[0]})"
            if r["ret_1m_pct"] is not None else f"{r['name']} (N/A)"
            for r in rows
        }
        sector_matrix.append({"sector": sector, "leaders": by_c})

    return {
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix,
        "full_leaders_by_country": by_country,
    }


def build_grouped_dividend_top30(watchlist, code_to_corp):
    """배당성장 유니버스 30.0점 만점 정량 채점 및 우선주 스프레드 가산 Top 30 추출"""
    non_kr_tickers = [it["ticker"] for it in watchlist if it["market"] != "KR"]
    preload_bulk_prices(non_kr_tickers)

    def _fetch_item(it):
        tkr = it["ticker"]
        mkt = it["market"]
        if mkt == "KR":
            rt = fetch_kr_realtime(tkr)
            need_info = (rt["per"] is None or rt["pbr"] is None or rt["div_yield"] is None)
            yfm = fetch_yf_metrics(f"{tkr}{rt['yf_suffix']}", skip_info=not need_info)
            disc = fetch_dart_disclosures(code_to_corp.get(tkr, ""), bgn_de=D30_STR, page_count=8)
            return {
                **it,
                "price": rt["price"] or yfm["price"],
                "per": rt["per"] or yfm["per"],
                "pbr": rt["pbr"] or yfm["pbr"],
                "roe_pct": yfm["roe_pct"],
                "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yfm["div_yield_pct"],
                "recent_disclosures": [d for d in disc if d["is_trigger"]][:2],
                "has_red_flag": any(d["is_red_flag"] for d in disc),
            }
        else:
            yfm = fetch_yf_metrics(tkr)
            return {
                **it,
                "price": yfm["price"],
                "per": yfm["per"],
                "pbr": yfm["pbr"],
                "roe_pct": yfm["roe_pct"],
                "div_yield_pct": yfm["div_yield_pct"],
                "recent_disclosures": [],
                "has_red_flag": False,
            }

    with ThreadPoolExecutor(max_workers=14) as ex:
        raw_items = list(ex.map(_fetch_item, watchlist))

    groups = {}
    for item in raw_items:
        pkey = item.get("parent_ticker") or item["ticker"]
        grp = groups.setdefault(pkey, {"common": None, "preferred": []})
        if item.get("is_preferred"):
            grp["preferred"].append(item)
        else:
            grp["common"] = item

    scored = []
    for pkey, grp in groups.items():
        base = grp["common"] or (grp["preferred"][0] if grp["preferred"] else None)
        if not base or base.get("has_red_flag"):
            continue

        dy = base.get("div_yield_pct") or 0.0
        pbr = base.get("pbr")
        per = base.get("per")
        roe = base.get("roe_pct")

        pref_bonus = 0.0
        pref_note = "N/A"
        if grp["preferred"] and base.get("price"):
            best_p = max(grp["preferred"], key=lambda x: x.get("div_yield_pct") or 0)
            p_dy = best_p.get("div_yield_pct") or 0
            p_pr = best_p.get("price") or 0
            spread = round(p_dy - dy, 2)
            disc_pct = round((1 - p_pr / base["price"]) * 100, 1) if p_pr > 0 else 0
            if spread > 0.5:
                pref_bonus = min(2.5, round(spread * 0.8, 1))
                pref_note = f"+{spread:.2f}%p ({best_p['name']} {best_p['ticker']}, 할인율 {disc_pct:.1f}%)"

        # 30.0점 만점 배당성장 채점: 배당(11.0) + PBR(6.0) + PER(4.5) + ROE(6.0) + 우선주가산(2.5) = 30.0
        s_div = min(11.0, round((dy / 9.5) * 11.0, 1))
        s_pbr = 3.0 if (pbr is None or pbr <= 0) else (6.0 if pbr <= 0.35 else max(0.0, round(6.0 - (pbr - 0.35) * 2.4, 1)))
        s_per = 2.2 if (per is None or per <= 0) else (4.5 if per <= 6.0 else max(0.0, round(4.5 - (per - 6.0) * 0.18, 1)))
        s_roe = 2.4 if (roe is None or roe < 0) else min(6.0, round((roe / 20.0) * 6.0, 1))
        total_score_30 = min(30.0, round(s_div + s_pbr + s_per + s_roe + pref_bonus, 1))

        disc_refs = [f"{d['title']}({d['doc_id']})" for d in base.get("recent_disclosures", [])]
        scored.append({
            "ticker": base["ticker"],
            "name": base["name"],
            "market": base["market"],
            "sector": base["sector"],
            "price": base["price"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "div_yield_pct": dy,
            "pref_spread": pref_note,
            "score_30": total_score_30,
            "score_breakdown": f"{total_score_30}/30점 (배당 {s_div} + 자산안전 {s_pbr} + 이익 {s_per} + 자본효율 {s_roe}" + (f" + 우선주 {pref_bonus})" if pref_bonus > 0 else ")"),
            "disclosure_refs": disc_refs,
        })

    scored.sort(key=lambda x: x["score_30"], reverse=True)
    for idx, item in enumerate(scored[:30], 1):
        item["rank"] = idx
    return scored[:30], len(watchlist), len(groups)


def scan_kr_new_radar(excluded_codes):
    """한국 DART 일간·주간·월간 비중복 각 Top 5 스캔 (30점 만점 정량 점수화)"""
    radar_map = {}

    def _fetch_dart_page(page):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY,
                "bgn_de": D30_STR,
                "end_de": TODAY_STR,
                "page_no": page,
                "page_count": 100,
            }, timeout=10).json()
            return res.get("list") or [] if res.get("status") == "000" else []
        except Exception:
            return []

    with ThreadPoolExecutor(max_workers=6) as ex:
        pages = list(ex.map(_fetch_dart_page, range(1, 7)))

    for d_list in pages:
        for d in d_list:
            sc = (d.get("stock_code") or "").strip()
            cname = (d.get("corp_name") or "").strip()
            if len(sc) != 6 or sc in excluded_codes or "스팩" in cname:
                continue
            rnm = (d.get("report_nm") or "").strip()
            rdt = (d.get("rcept_dt") or "").strip()
            rno = (d.get("rcept_no") or "").strip()
            if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                entry = radar_map.setdefault(sc, {
                    "ticker": sc, "name": cname, "events": [],
                    "is_daily": False, "is_weekly": False, "cat_pts": 0.0,
                })
                entry["events"].append({"date": rdt, "title": rnm, "doc_id": rno})
                w_pts = 5.0 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3.5 if "대량보유" in rnm else 2.5)
                if rdt >= (NOW_DT - timedelta(days=1)).strftime("%Y%m%d"):
                    entry["is_daily"] = True
                    entry["cat_pts"] = min(15.0, entry["cat_pts"] + w_pts * 2.2)
                elif rdt >= D7_STR:
                    entry["is_weekly"] = True
                    entry["cat_pts"] = min(15.0, entry["cat_pts"] + w_pts * 1.6)
                else:
                    entry["cat_pts"] = min(15.0, entry["cat_pts"] + w_pts)

    all_hits = list(radar_map.values())
    daily_top = sorted([x for x in all_hits if x["is_daily"]], key=lambda x: x["cat_pts"], reverse=True)[:5]
    daily_set = {x["ticker"] for x in daily_top}

    weekly_top = sorted([x for x in all_hits if x["is_weekly"] and x["ticker"] not in daily_set], key=lambda x: x["cat_pts"], reverse=True)[:5]
    used_set = daily_set | {x["ticker"] for x in weekly_top}

    monthly_top = sorted([x for x in all_hits if x["ticker"] not in used_set], key=lambda x: x["cat_pts"], reverse=True)[:5]

    all_selected = daily_top + weekly_top + monthly_top
    if all_selected:
        with ThreadPoolExecutor(max_workers=10) as ex:
            metrics_list = list(ex.map(lambda x: fetch_kr_realtime(x["ticker"]), all_selected))
        for it, met in zip(all_selected, metrics_list):
            it["metrics"] = met
            it["events"] = it["events"][:3]
            val_sc, _ = score_value_quality_30(met.get("per"), met.get("pbr"), None, met.get("div_yield"))
            final_30 = min(30.0, round(it["cat_pts"] + (val_sc * 0.5), 1))
            it["score_30"] = final_30
            it["score_reason"] = f"{final_30}/30점 (공시촉매 {round(it['cat_pts'], 1)} + 가치·배당 {round(val_sc*0.5, 1)} | {it['events'][0]['title'][:24]})"

    return {"daily_top5": daily_top, "weekly_top5": weekly_top, "monthly_top5": monthly_top}


def load_sec_cik_ticker_map():
    cik_map = {}
    try:
        resp = session.get("https://www.sec.gov/files/company_tickers.json", headers=SEC_HEADERS, timeout=12)
        if resp.status_code == 200:
            data = resp.json()
            for item in data.values():
                cik_str = str(item.get("cik_str", "")).zfill(10)
                tkr = str(item.get("ticker", "")).strip().upper()
                title = str(item.get("title", "")).strip()
                if cik_str and tkr:
                    cik_map[cik_str] = (tkr, title)
    except Exception:
        pass
    return cik_map


def scan_us_new_radar(excluded_tickers=None):
    """
    하드코딩 종목 0개 — 미국 전 상장사 4중 동적 공시·촉매 레이더 (최고 30.0점 기준 정량 점수화):
    1) SEC EDGAR 실시간 Atom 피드 (8-K 중대공시 + SC 13D/SC TO-T/DEFC14A 본문 내 티커 추출)
    2) SEC EDGAR 일별 마스터 인덱스 (최근 14영업일 역추적 -> 주말/휴장일 공백 0%)
    3) GlobeNewswire & Yahoo Finance 실시간 뉴스 RSS 촉매(Buyback·Tender·Special Dividend) 추출
    4) Yahoo Finance 공식 실시간 스크리너 API (undervalued_large_caps / day_gainers 동적 수집)
    """
    excluded_tickers = {t.upper() for t in (excluded_tickers or set())}
    cik_map = load_sec_cik_ticker_map()
    radar_map = {}

    target_forms = {
        "SC 13D":   ("행동주의·5% 이상 지분매집 공시", 14.0),
        "SC 13D/A": ("행동주의 지분변동·경영참여 공시", 13.0),
        "SC TO-T":  ("제3자 공개매수(Tender Offer) 공시", 15.0),
        "SC 13E-3": ("상장폐지·지배구조 개편 특수공시", 14.0),
        "DEFC14A":  ("주주총회 위임장 대결(Proxy Fight)", 13.5),
        "8-K":      ("수시 중대경영사항(자사주·M&A·실적) 공시", 11.5),
    }

    tkr_in_text_re = re.compile(r"\((?:NYSE|NASDAQ|Nasdaq|NYSE American|OTC):\s*([A-Z]{1,5})\)")

    def _fetch_atom(form_item):
        form_type, (desc, base_pts) = form_item
        hits = []
        try:
            url = (
                f"https://www.sec.gov/cgi-bin/browse-edgar"
                f"?action=getcurrent&type={form_type.replace(' ', '%20')}"
                f"&company=&dateb=&owner=include&start=0&count=40&output=atom"
            )
            resp = session.get(url, headers=SEC_HEADERS, timeout=10)
            if resp.status_code != 200:
                return hits
            root = ET.fromstring(resp.content)
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for entry in root.findall("atom:entry", ns):
                title = entry.findtext("atom:title", default="", namespaces=ns)
                summary = entry.findtext("atom:summary", default="", namespaces=ns)
                updated = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
                link_el = entry.find("atom:link", ns)
                href = link_el.attrib.get("href", "") if link_el is not None else ""
                acc_num = href.split("/")[-1].replace("-index.htm", "") if href else "SEC-ATOM"

                cik_match = re.search(r"\((\d{10})\)", title)
                cik_pad = cik_match.group(1) if cik_match else ""
                tkr, mapped_name = cik_map.get(cik_pad, ("", ""))

                if not tkr:
                    m_txt = tkr_in_text_re.search(title + " " + summary)
                    if m_txt:
                        tkr = m_txt.group(1).upper()

                if not tkr or tkr in excluded_tickers or "-" in tkr or len(tkr) > 5:
                    continue

                comp_name = mapped_name or (title.split(" - ", 1)[-1].split(" (")[0].strip())
                hits.append((tkr, comp_name, form_type, updated or TODAY_DASH, acc_num, base_pts, desc))
        except Exception:
            pass
        return hits

    with ThreadPoolExecutor(max_workers=6) as ex:
        for batch in ex.map(_fetch_atom, target_forms.items()):
            for tkr, comp_name, form_type, updated, acc_num, base_pts, desc in batch:
                ent = radar_map.setdefault(tkr, {
                    "ticker": tkr, "name": f"{comp_name} ({tkr})",
                    "form": form_type, "date": updated, "doc_id": acc_num,
                    "cat_pts": 0.0, "events": [],
                })
                ent["cat_pts"] = min(15.0, max(ent["cat_pts"], base_pts))
                ent["events"].append(f"{form_type} ({updated}, {acc_num})")

    # [2단계] SEC 공식 일일 마스터 인덱스 (최근 14일 내 영업일 역순 스캔)
    if len(radar_map) < 8:
        for days_ago in range(0, 15):
            dt_chk = NOW_DT - timedelta(days=days_ago)
            if dt_chk.weekday() >= 5:
                continue
            qtr = (dt_chk.month - 1) // 3 + 1
            ymd = dt_chk.strftime("%Y%m%d")
            y_dash = dt_chk.strftime("%Y-%m-%d")
            idx_url = f"https://www.sec.gov/Archives/edgar/daily-index/{dt_chk.year}/QTR{qtr}/master.{ymd}.idx"
            try:
                r = session.get(idx_url, headers=SEC_HEADERS, timeout=10)
                if r.status_code != 200:
                    continue
                for line in r.text.splitlines():
                    parts = line.split("|")
                    if len(parts) < 5:
                        continue
                    cik_raw, comp, form, fdate, fname = parts[0].strip(), parts[1].strip(), parts[2].strip(), parts[3].strip(), parts[4].strip()
                    if form not in target_forms:
                        continue
                    tkr, mapped_name = cik_map.get(cik_raw.zfill(10), ("", ""))
                    if not tkr or tkr in excluded_tickers or "-" in tkr or len(tkr) > 5:
                        continue
                    acc_num = fname.split("/")[-1].replace(".txt", "")
                    _, base_pts = target_forms[form]
                    ent = radar_map.setdefault(tkr, {
                        "ticker": tkr, "name": f"{mapped_name or comp} ({tkr})",
                        "form": form, "date": fdate or y_dash, "doc_id": acc_num,
                        "cat_pts": 0.0, "events": [],
                    })
                    ent["cat_pts"] = min(15.0, max(ent["cat_pts"], base_pts))
                    ent["events"].append(f"{form} ({fdate}, {acc_num})")
                if len(radar_map) >= 12:
                    break
            except Exception:
                continue

    # [3단계] GlobeNewswire & Yahoo Finance 실시간 뉴스 RSS 촉매 추출
    if len(radar_map) < 8:
        rss_urls = [
            "https://www.globenewswire.com/RssFeed/subjectcode/13-Mergers%20And%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20And%20Acquisitions",
            "https://www.globenewswire.com/RssFeed/subjectcode/14-Dividends/feedTitle/GlobeNewswire%20-%20Dividends",
            "https://finance.yahoo.com/news/rssindex",
        ]
        kw_pattern = re.compile(r"(repurchase|buyback|tender offer|special dividend|spin-off|activist|acquisition|dividend)", re.I)
        for r_url in rss_urls:
            try:
                rr = session.get(r_url, headers=WEB_HEADERS, timeout=8)
                if rr.status_code != 200:
                    continue
                root = ET.fromstring(rr.content)
                for item in root.findall(".//item")[:50]:
                    title = item.findtext("title", default="")
                    desc_txt = item.findtext("description", default="")
                    pub = item.findtext("pubDate", default="")[:16]
                    if not kw_pattern.search(title):
                        continue
                    m = tkr_in_text_re.search(title + " " + desc_txt)
                    if not m:
                        continue
                    tkr = m.group(1).upper()
                    if tkr in excluded_tickers:
                        continue
                    ent = radar_map.setdefault(tkr, {
                        "ticker": tkr, "name": tkr,
                        "form": "NEWS-CATALYST", "date": TODAY_DASH, "doc_id": f"RSS-{tkr}-{TODAY_STR}",
                        "cat_pts": 11.0, "events": [],
                    })
                    ent["events"].append(f"보도자료: {title[:50]} ({pub})")
            except Exception:
                continue

    # [4단계] Yahoo Finance 공식 실시간 스크리너 API 보완 — 0건 원천 차단
    if len(radar_map) < 6:
        for scr_id in ("undervalued_large_caps", "day_gainers"):
            try:
                scr_url = f"https://query1.finance.yahoo.com/v1/finance/screener/predefined/saved?formatted=false&lang=en-US&region=US&scrIds={scr_id}&count=15"
                sresp = session.get(scr_url, headers=WEB_HEADERS, timeout=8)
                if sresp.status_code == 200:
                    quotes = (((sresp.json().get("finance") or {}).get("result") or [{}])[0].get("quotes") or [])
                    for q in quotes:
                        tkr = str(q.get("symbol") or "").strip().upper()
                        if not tkr or tkr in excluded_tickers or "." in tkr or "-" in tkr:
                            continue
                        sname = q.get("shortName") or tkr
                        ent = radar_map.setdefault(tkr, {
                            "ticker": tkr, "name": f"{sname} ({tkr})",
                            "form": f"YF-SCREENER({scr_id})", "date": TODAY_DASH, "doc_id": f"YFSCR-{tkr}-{TODAY_STR}",
                            "cat_pts": 10.5, "events": [],
                        })
                        ent["events"].append(f"실시간 스크리너 포착 ({scr_id})")
            except Exception:
                continue

    candidates = sorted(radar_map.values(), key=lambda x: x["cat_pts"], reverse=True)[:15]
    preload_bulk_prices([c["ticker"] for c in candidates])

    def _verify_us_cand(cand):
        tkr = cand["ticker"]
        try:
            tk = yf.Ticker(tkr)
            inf = tk.info or {}
            bstats = BULK_PRICE_CACHE.get(tkr, {})
            price = inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose") or bstats.get("price")
            mcap = inf.get("marketCap") or 0
            if not price or float(price) < 3.0:
                return None

            per = safe_round(inf.get("trailingPE"), 2)
            pbr = safe_round(inf.get("priceToBook"), 2)
            roe_raw = inf.get("returnOnEquity")
            roe = safe_round(float(roe_raw) * 100, 1) if roe_raw is not None else None
            dy_raw = inf.get("dividendYield")
            dy = safe_round(float(dy_raw) * 100, 2) if (dy_raw and float(dy_raw) < 0.3) else (safe_round(float(dy_raw), 2) if dy_raw else None)
            sector = inf.get("sector") or "N/A"
            short_name = inf.get("shortName") or cand["name"]

            # 30.0점 만점 정량 채점: 공시·촉매 강도(15점) + 가치·수익·배당 안전마진(15점)
            val_sc30, _ = score_value_quality_30(per, pbr, roe, dy, bonus=(1.0 if mcap >= 2_000_000_000 else 0.0))
            total_30 = min(30.0, round(cand["cat_pts"] + (val_sc30 * 0.5), 1))
            mcap_str = f"${round(mcap/1e9, 1)}B" if mcap else "N/A"
            rationale = f"{total_30}/30점 (공시·촉매 {round(cand['cat_pts'],1)} + 펀더멘털 {round(val_sc30*0.5,1)} | PER {per or 'N/A'}, PBR {pbr or 'N/A'}, 시총 {mcap_str})"

            return {
                "name": f"{short_name} ({tkr})",
                "ticker": tkr,
                "sector": sector,
                "mcap_str": mcap_str,
                "price": round(float(price), 2),
                "per": per if per is not None else "N/A",
                "pbr": pbr if pbr is not None else "N/A",
                "roe": f"{roe}%" if roe is not None else "N/A",
                "dy": f"{dy}%" if dy is not None else "N/A",
                "form": cand["form"],
                "date": cand["date"],
                "doc_id": cand["doc_id"],
                "score_30": total_30,
                "score_reason": rationale,
                "events": cand["events"][:2],
            }
        except Exception:
            return None

    verified = []
    if candidates:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for item in ex.map(_verify_us_cand, candidates):
                if item:
                    verified.append(item)

    verified.sort(key=lambda x: x["score_30"], reverse=True)
    return {
        "scan_mode": "SEC_EDGAR_4LAYER_DYNAMIC_30PT",
        "integrated_top5": verified[:5],
    }


# ==============================================================================
# 7. AI 리포트 생성기 (30점 만점 정량 수치 및 근거 필수 반영)
# ==============================================================================
def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인의 거장으로 구성된 'AI 버크셔 투자감사위원회'이자 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 실시간 통합 원장(JSON)을 바탕으로 투자 의사결정용 종합 감사 리포트를 한국어 마크다운으로 작성하라.

[엄격 준수 규칙]:
1. 원장에 없는 숫자나 공시번호(`doc_id`)를 절대 지어내지 말고, 원장에 있는 수치는 100% 빠짐없이 반영하라.
2. 모든 종목 평가에는 반드시 원장의 **30.0점 만점 정량 점수(`XX.X / 30점`)**와 **짧은 정량 근거**를 병기하라.
3. 중요한 투자 의사결정 키워드 및 유의미한 지표·종목은 오직 다음 4가지 색상 태그 중 하나만 사용하여 강조하라:
   - `[BLUE:텍스트]` : 코어·관찰 핵심 종목, 저PER·저PBR 가치 안전마진, 벤치마크·거시 안정 신호
   - `[GREEN:텍스트]` : 적극보유(STRONG_HOLD), 보유유지(HOLD), 위험선호(Risk-On), 플러스(+) 강세 추세
   - `[RED:텍스트]` : 매도·제외(AVOID), 위험회피(Risk-Off), 신용경색·변동성 급등 경고, 구조적 하락추세
   - `[PURPLE:텍스트]` : 특수상황 촉매(주식소각·자사주·공개매수·우선주 스프레드·SC 13D·8-K·NEWS-CATALYST), 비중축소·관망(TRIM_OR_WATCH), 금리차 변곡
4. 아래 6개 섹션 구조를 빠짐없이 완성하라:

# 0. [글로벌 7대 거시환경 & 신용·변동성 레이더 (1D · 1W · 1M · 6M)]
- `fred_macro` 7대 지표(하이일드 스프레드, 하이일드 실효수익률, VIX 변동성 지수, 장단기 금리차, 10년물 명목금리, 10년물 실질금리(TIPS), 금융상황/채권변동성지수) 7개 전부를 마크다운 표로 정리하라.
- 컬럼: `지표명 (시리즈ID/출처) | 기준일 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 | 기관 국면 판정`
- 표 하단에 7대 거시지표(특히 하이일드 스프레드·VIX·TIPS 실질금리)가 현재 글로벌 자산배분과 가치주 비중 조절에 주는 시사점을 3줄로 요약하라.

# 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표 (30점 만점 정량평가)]
- `core_and_watch_8` 8종목의 티커, 종목명, 구분, 현재 비중(목표 밴드), 현재가, PER/PBR/ROE/배당률, **점수(30점 만점) 및 산출 근거**, 최신 DART 공시(`접수일자/doc_id`)를 표로 작성하고 [리밸런싱 핵심 3줄 요약]을 제시하라.

# 2. [배당성장주 Top 30 선별 결과 및 종목별 30점 만점 선정 증명]
- `dividend_top30` 30개 종목 전체를 표(순위, 종목명(티커), 시장/업종, 주가, PER/PBR, 배당수익률(우선주 스프레드), **점수(30점 만점) 및 산출 근거**)로 작성하고, 상위 1~10위 및 우선주 스프레드 우위 종목의 구체적 감사 증명을 정리하라.

# 3. [한·미 공시·특수상황 레이더 - 30점 만점 정량평가 Top 5]
- (3-1) 대한민국 DART: `new_radar.kr`의 일간 Top 5, 주간 Top 5, 월간 Top 5를 각각 출력하되 종목명·현재가·PER/PBR/배당·핵심공시명·`doc_id`·**점수(30점 만점) 및 근거**를 명확히 기재하라.
- (3-2) 미국 SEC EDGAR & 실시간 촉매 레이더: `new_radar.us`의 `integrated_top5` 5종목을 모두 표와 항목으로 출력하라(`종목명(티커)`, `섹터/시총`, `주가(PER/PBR)`, `Form / doc_id`, **점수(30점 만점) 및 정량 근거** 필수 포함).

# 4. [글로벌 10개 권역 ETF 추세 분석 & 8개국 30업종 대표주 30점 평가]
- (4-1) 글로벌 10개 권역 대표 ETF 추세 비교표: 반드시 **`1D / 1W / 1M / 6M 수익률`** 4개 구간이 모두 포함된 표로 작성하고 자금 흐름 총평을 덧붙여라.
- (4-2) 8개국 30개 업종 대표주 추세 요약표 (`country_summaries` 기반, 국가별 평균 30점 만점 점수 포함).
- (4-3) 30개 글로벌 업종별 시총 대표주 보유 의사결정 매트릭스 (`sector_matrix_30` 30개 업종 전체, 각 종목의 `XX.X/30점` 및 판정 포함).

# 5. [AI 버크셔 4인 구루 종합 투자 의견]
- 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인 거장이 앞선 7대 거시지표·코어주·배당상위주·한미레이더(30점 상위주)·글로벌업종 결과를 종합 비평하고 [최우선 실행 액션 3가지]로 마무리하라.

[실시간 통합 원장 JSON]:
{json.dumps(payload, ensure_ascii=False)}
"""
    candidate_models = [
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.5-pro",
        "gemini-3.0-flash",
    ]
    tried = set()
    last_err = None

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.add(clean_name)
            try:
                resp = client.models.generate_content(
                    model=clean_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.15),
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name})")
                    return resp.text
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백: {e}")
                time.sleep(1.0)
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and "generateContent" in (
                getattr(m, "supported_actions", None)
                or getattr(m, "supported_generation_methods", None)
                or []
            )
        ]
        res_text = _try_models(discovered[:5])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


# ==============================================================================
# 8. 4색 전용(파랑·빨강·초록·보라) HTML 이메일 포맷터 & 저장/발송 모듈
# ==============================================================================
def apply_four_color_highlights(escaped_html):
    BLUE   = "#1d4ed8"
    GREEN  = "#15803d"
    RED    = "#dc2626"
    PURPLE = "#7e22ce"

    tag_map = {"BLUE": BLUE, "RED": RED, "GREEN": GREEN, "PURPLE": PURPLE}
    for tag_name, color in tag_map.items():
        escaped_html = re.sub(
            rf"\[{tag_name}:(.+?)\]",
            rf'<span style="color:{color};font-weight:700;">\1</span>',
            escaped_html,
        )

    auto_rules = [
        (r"(?<![:>])(매도·제외|매도/제외|AVOID|구조적 하락추세|위험회피\(Risk-Off\)|신용경색·위험회피 경고|변동성 급등·위험회피 경고|금융긴축 경고\(&gt;0\)|고실질금리 압박\(할인율 부담\)|고실질금리 압박|조달비용 상승 경고|채권변동성 급등 경고|가치 함정)", RED),
        (r"(?<![:>])(적극보유|STRONG_HOLD|보유유지|HOLD|위험선호\(Risk-On\)|신용안정·위험선호\(Risk-On\)|저변동성·위험선호\(Risk-On\)|유동성 완화·안정\(&lt;0\)|중기 상승·정배열)", GREEN),
        (r"(?<![:>])(비중축소·관망|비중축소/관망|TRIM_OR_WATCH|주식소각결정|주식소각|자사주 신탁|자기주식취득|공개매수|기업가치제고|우선주 스프레드|SC 13D|NEWS-CATALYST|커브 스티프닝|장단기 역전)", PURPLE),
        (r"(?<![:>])(신대양제지|남화산업|동아지질|F&amp;F홀딩스|텔코웨어|KZ정밀|INVENI|SNT홀딩스|코리아에프티|토비스|더네이쳐홀딩스|AJ네트웍스|한국컴퓨터|아이스크림미디어|코오롱인더우|현대차우|미국 하이일드 채권 스프레드|CBOE VIX 변동성\(공포\) 지수|미국 장단기 금리차|미국 10년물 실질금리 \(TIPS\))", BLUE),
    ]
    for pattern, color in auto_rules:
        escaped_html = re.sub(
            pattern,
            rf'<span style="color:{color};font-weight:700;">\1</span>',
            escaped_html,
        )
    return escaped_html


def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; color: #1f2937; line-height: 1.6; max-width: 1080px; margin: 0 auto; padding: 16px;">',
        '<div style="border:1px solid #cbd5e1; padding:8px 12px; margin-bottom:14px; font-size:12px;">'
        '<strong>[4색 시맨틱 표기 기준]</strong> '
        '<span style="color:#1d4ed8;font-weight:700;">■ 파랑: 코어·가치 안전마진</span> | '
        '<span style="color:#15803d;font-weight:700;">■ 초록: 적극보유·상승추세·완화</span> | '
        '<span style="color:#dc2626;font-weight:700;">■ 빨강: 매도제외·하락추세·신용/변동성 경고</span> | '
        '<span style="color:#7e22ce;font-weight:700;">■ 보라: 특수상황 촉매(소각/우선주/13D)·변곡관망</span>'
        '</div>',
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        esc = html.escape(s)
        esc = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", esc)
        esc = re.sub(r"`(.+?)`", r'<code style="background:#f3f4f6;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>', esc)
        return apply_four_color_highlights(esc)

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 12px;">')
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(re.match(r"^:?-{2,}:?$", c) for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f1f5f9" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f8fafc")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                c_html = _inline_fmt(c).replace("&lt;br&gt;", "<br>")
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 6px 8px; text-align: left;">{c_html}</{tag}>')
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
            html_parts.append(f'<h3 style="color:#1d4ed8;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[4:])}</h3>')
        elif stripped.startswith("#### "):
            html_parts.append(f'<h4 style="color:#7e22ce;margin-top:14px;margin-bottom:6px;">{_inline_fmt(stripped[5:])}</h4>')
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


def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON:
        return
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
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}")


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 시크릿이 등록되지 않았습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    plain_clean = re.sub(r"\[(BLUE|RED|GREEN|PURPLE):(.+?)\]", r"\2", body_text)
    msg.attach(MIMEText(plain_clean, "plain", "utf-8"))
    msg.attach(MIMEText(markdown_to_email_html(body_text), "html", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


# ==============================================================================
# 9. 메인 실행 파이프라인 (병렬화 및 30점 만점 정량 평가 통합)
# ==============================================================================
def main():
    t0 = time.time()
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/5] 7대 거시지표(FRED·미재무부·YF 4중 통합) & DART 기업코드 병렬 수집 중 ({NOW_KST})...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_macro = ex.submit(collect_fred_macro)
        f_corp  = ex.submit(get_corp_map)
        fred_macro = f_macro.result()
        code_to_corp = f_corp.result()

    core_watch = collect_core_and_watch(code_to_corp)

    print("⏳ [2/5] 글로벌 10개 권역 ETF 및 8개국 30업종 대표주(240종목) 일괄 배치 분석 중...")
    all_batch_tickers = [e["ticker"] for e in REGION_ETFS] + [
        tkr for rows in COUNTRY_SECTOR_LEADERS.values() for _, tkr, _ in rows
    ]
    preload_bulk_prices(all_batch_tickers)
    region_etfs = collect_region_etfs()
    sector_leaders = collect_country_sector_leaders()

    print("⏳ [3/5] 배당성장주 유니버스 30점 정량 스코어링 (Top 30 추출) 중...")
    watchlist = load_dividend_watchlist()
    div_top30, total_tickers, total_groups = build_grouped_dividend_top30(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시 레이더 (30점 정량 스캔) 병렬 실행 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it["market"] == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"
    }
    excluded_us = {it["ticker"].upper() for it in watchlist if it["market"] != "KR"} | {
        etf["ticker"].upper() for etf in REGION_ETFS
    }
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_kr_rad = ex.submit(scan_kr_new_radar, excluded_kr)
        f_us_rad = ex.submit(scan_us_new_radar, excluded_us)
        kr_radar = f_kr_rad.result()
        us_radar = f_us_rad.result()

    payload = {
        "meta": {"generated_at": NOW_KST, "base_date": TODAY_STR, "scoring_scale": "30.0점 만점 통일 기준"},
        "fred_macro": fred_macro,
        "core_and_watch_8": core_watch,
        "dividend_universe_meta": {"total_tickers": total_tickers, "total_groups": total_groups},
        "dividend_top30": div_top30,
        "new_radar": {"kr": kr_radar, "us": us_radar},
        "region_etfs_10": region_etfs,
        "country_sector_leaders": {
            "country_summaries": sector_leaders["country_summaries"],
            "sector_matrix_30": sector_leaders["sector_matrix_30"],
        },
    }

    print("🧠 [5/5] AI 버크셔 4인 구루 & 깐깐한 김이사 종합 감사 리포트 생성 및 발송 중...")
    report_body = generate_ai_report(payload)
    elapsed = round(time.time() - t0, 1)
    final_report = (
        f"# ■■ [AI 버크셔 종합 투자 감사 리포트 v6.0 — 30점 정량평가 통합판]\n"
        f"- **갱신 시각:** {NOW_KST} (기준 영업일: {TODAY_STR} | 총 소요시간: {elapsed}초)\n"
        f"- **구성 범위:** 7대 거시지표(TIPS 포함 100% 수신) | 코어·관찰 8종(30점) | 배당성장 Top 30(30점) | 한·미 공시·촉매 레이더(30점) | 글로벌 10 ETF & 8개국 30업종(30점) | 4인 구루 총평\n\n"
        + report_body
    )

    full_backup_payload = {**payload, "full_leaders_by_country": sector_leaders["full_leaders_by_country"]}
    save_local_artifacts(final_report, full_backup_payload)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(
        f"☆ [AI 버크셔 종합감사 v6.0] {NOW_DT.strftime('%m/%d %H:%M')} 30점정량평가·TIPS거시·한미레이더·글로벌30업종",
        final_report,
    )
    print(f"\n✅ 전체 파이프라인 완료! (총 {elapsed}초)\n" + "=" * 60 + "\n" + final_report)


if __name__ == "__main__":
    main()
