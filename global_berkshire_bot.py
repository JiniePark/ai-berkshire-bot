import os
import io
import re
import sys
import json
import math
import time
import zipfile
import smtplib
import contextlib
import requests
import yfinance as yf
import pandas as pd
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from concurrent.futures import ThreadPoolExecutor, as_completed
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# ==============================================================================
# 1. 환경변수 및 사용자 설정
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()
NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

SEC_HEADERS = {
    "User-Agent": f"GlobalBerkshireResearch/5.0 ({NAVER_EMAIL or 'research@berkshire-audit.org'})",
    "Accept-Encoding": "gzip, deflate",
}

DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
SEC_ARCH_BASE  = "https://" + "www.sec.gov/Archives/edgar"
SEC_FILES_BASE = "https://" + "www.sec.gov/files"
SEC_EFTS_URL   = "https://" + "efts.sec.gov/LATEST/search-index"

KST      = timezone(timedelta(hours=9))
NOW_DT   = datetime.now(KST)
NOW_KST  = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")

def get_prev_business_day(dt):
    d = dt - timedelta(days=1)
    while d.weekday() >= 5:
        d -= timedelta(days=1)
    return d

# 오전 09:00 KST 이전(자정·장 시작 전 배치) 실행 시 직전 영업일을 일간(Daily) 기준일로 자동 보정
EFFECTIVE_DAILY_DT = get_prev_business_day(NOW_DT) if NOW_DT.hour < 9 else NOW_DT
TODAY_STR          = NOW_DT.strftime("%Y%m%d")
DAILY_TARGET_STR   = EFFECTIVE_DAILY_DT.strftime("%Y%m%d")
D7_STR             = (EFFECTIVE_DAILY_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR            = (EFFECTIVE_DAILY_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR            = (EFFECTIVE_DAILY_DT - timedelta(days=90)).strftime("%Y%m%d")

REPORT_DIR = "reports"

# ==============================================================================
# 2. 마스터 유니버스 정의 (코어/관찰 8종목 + 10개 권역 ETF + 8개국 30업종 240종목)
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

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식취득", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "자기주식처분", "처분결과")
TARGET_SEC_FORMS  = {
    "SC TO-T", "SC TO-T/A", "SC TO-I", "SC TO-I/A",
    "SC 13E-3", "SC 13E-3/A", "SC 13D", "SC 13D/A",
    "DEFC14A", "PREC14A"
}

KNOWN_KOSDAQ_CODES = {
    "001540", "008370", "049520", "072870", "054040", "461300",
    "065710", "052330", "143160", "043370", "111710", "036560"
}

session = requests.Session()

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

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict) and "watchlist" in data:
            return data["watchlist"]
        if isinstance(data, list):
            return data

    return [
        {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
        {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
        {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False},
        {"ticker": "120115", "name": "코오롱인더우", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True},
        {"ticker": "001680", "name": "대상", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": False},
        {"ticker": "001685", "name": "대상우", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": True},
        {"ticker": "049520", "name": "유아이엘", "market": "KR", "sector": "전자부품", "parent_ticker": "049520", "parent_name": "유아이엘", "is_preferred": False},
        {"ticker": "072870", "name": "메가스터디", "market": "KR", "sector": "교육", "parent_ticker": "072870", "parent_name": "메가스터디", "is_preferred": False},
        {"ticker": "000480", "name": "CR홀딩스", "market": "KR", "sector": "지주·철강", "parent_ticker": "000480", "parent_name": "CR홀딩스", "is_preferred": False},
        {"ticker": "008370", "name": "원풍", "market": "KR", "sector": "화학원단", "parent_ticker": "008370", "parent_name": "원풍", "is_preferred": False},
        {"ticker": "095570", "name": "AJ네트웍스", "market": "KR", "sector": "렌탈", "parent_ticker": "095570", "parent_name": "AJ네트웍스", "is_preferred": False},
        {"ticker": "009180", "name": "한솔로지스틱스", "market": "KR", "sector": "물류", "parent_ticker": "009180", "parent_name": "한솔로지스틱스", "is_preferred": False},
        {"ticker": "461300", "name": "아이스크림미디어", "market": "KR", "sector": "교육", "parent_ticker": "461300", "parent_name": "아이스크림미디어", "is_preferred": False},
        {"ticker": "054040", "name": "한국컴퓨터", "market": "KR", "sector": "전자", "parent_ticker": "054040", "parent_name": "한국컴퓨터", "is_preferred": False},
        {"ticker": "001540", "name": "안국약품", "market": "KR", "sector": "제약", "parent_ticker": "001540", "parent_name": "안국약품", "is_preferred": False},
        {"ticker": "105560", "name": "KB금융", "market": "KR", "sector": "금융지주", "parent_ticker": "105560", "parent_name": "KB금융", "is_preferred": False},
        {"ticker": "086790", "name": "하나금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "086790", "parent_name": "하나금융지주", "is_preferred": False},
        {"ticker": "316140", "name": "우리금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "316140", "parent_name": "우리금융지주", "is_preferred": False},
        {"ticker": "005830", "name": "DB손해보험", "market": "KR", "sector": "보험", "parent_ticker": "005830", "parent_name": "DB손해보험", "is_preferred": False},
        {"ticker": "017670", "name": "SK텔레콤", "market": "KR", "sector": "통신", "parent_ticker": "017670", "parent_name": "SK텔레콤", "is_preferred": False},
        {"ticker": "030200", "name": "KT", "market": "KR", "sector": "통신", "parent_ticker": "030200", "parent_name": "KT", "is_preferred": False},
        {"ticker": "088980", "name": "맥쿼리인프라", "market": "KR", "sector": "인프라", "parent_ticker": "088980", "parent_name": "맥쿼리인프라", "is_preferred": False},
        {"ticker": "306200", "name": "세아제강", "market": "KR", "sector": "철강", "parent_ticker": "306200", "parent_name": "세아제강", "is_preferred": False},
        {"ticker": "192400", "name": "쿠쿠홀딩스", "market": "KR", "sector": "지주·가전", "parent_ticker": "192400", "parent_name": "쿠쿠홀딩스", "is_preferred": False},
        {"ticker": "CLX", "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
        {"ticker": "MO", "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
        {"ticker": "PEP", "name": "PepsiCo", "market": "US", "sector": "음료·스낵", "parent_ticker": "PEP", "parent_name": "PepsiCo", "is_preferred": False},
        {"ticker": "KO", "name": "Coca-Cola", "market": "US", "sector": "음료", "parent_ticker": "KO", "parent_name": "Coca-Cola", "is_preferred": False},
        {"ticker": "JNJ", "name": "Johnson & Johnson", "market": "US", "sector": "헬스케어", "parent_ticker": "JNJ", "parent_name": "Johnson & Johnson", "is_preferred": False},
        {"ticker": "PG", "name": "Procter & Gamble", "market": "US", "sector": "생활용품", "parent_ticker": "PG", "parent_name": "Procter & Gamble", "is_preferred": False},
        {"ticker": "PRU", "name": "Prudential Financial", "market": "US", "sector": "금융·보험", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False},
        {"ticker": "PFE", "name": "Pfizer", "market": "US", "sector": "제약", "parent_ticker": "PFE", "parent_name": "Pfizer", "is_preferred": False},
        {"ticker": "BMY", "name": "Bristol-Myers Squibb", "market": "US", "sector": "제약", "parent_ticker": "BMY", "parent_name": "Bristol-Myers Squibb", "is_preferred": False},
        {"ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False},
        {"ticker": "0941.HK", "name": "China Mobile", "market": "CN", "sector": "통신", "parent_ticker": "0941.HK", "parent_name": "China Mobile", "is_preferred": False},
        {"ticker": "0883.HK", "name": "CNOOC", "market": "CN", "sector": "에너지", "parent_ticker": "0883.HK", "parent_name": "CNOOC", "is_preferred": False},
    ]

# ==============================================================================
# 3. 실시간 시세 · 재무 · 공시 수집 모듈
# ==============================================================================
def get_corp_map():
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    code_to_corp = {}
    for x in root.findall("list"):
        sc = (x.findtext("stock_code") or "").strip()
        cc = (x.findtext("corp_code") or "").strip()
        if len(sc) == 6 and cc:
            code_to_corp[sc] = cc
    return code_to_corp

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
        "sma20": None, "sma60": None, "dd_52w_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None,
        "div_yield_pct": None, "payout_pct": None
    }
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            tk = yf.Ticker(yf_ticker)
            hist = tk.history(period="1y", auto_adjust=True)
            inf = tk.info or {}

        if not hist.empty and len(hist) >= 2:
            c = hist["Close"].dropna()
            if len(c) >= 2:
                out["price"] = safe_round(c.iloc[-1], 2)
                out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
            if len(c) >= 21:
                out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
                out["sma20"] = safe_round(c.iloc[-20:].mean(), 2)
            if len(c) >= 60:
                out["sma60"] = safe_round(c.iloc[-60:].mean(), 2)
            if len(c) >= 126:
                out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[-126] - 1) * 100, 2)
            elif len(c) >= 2:
                out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)
            hi52 = float(c.max())
            if hi52 > 0:
                out["dd_52w_pct"] = safe_round((c.iloc[-1] / hi52 - 1) * 100, 2)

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
            "crtfc_key": DART_API_KEY, "corp_code": corp_code,
            "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
        }, timeout=12).json()
        if isinstance(dl, dict) and dl.get("status") == "000":
            for d in (dl.get("list") or []):
                rdt = (d.get("rcept_dt") or "").strip()
                rnm = (d.get("report_nm") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                is_red = any(w in rnm for w in RED_FLAG_WORDS)
                is_pos = (not is_red) and any(w in rnm for w in POSITIVE_TRIGGERS)
                items.append({
                    "date": rdt, "title": rnm, "doc_id": rno,
                    "is_today": (rdt >= DAILY_TARGET_STR), "is_7d": (rdt >= D7_STR),
                    "is_positive": is_pos, "is_red_flag": is_red,
                    "url": f"{DART_VIEW_BASE}{rno}"
                })
    except Exception:
        pass
    return items

def collect_core_and_watch(code_to_corp):
    results = []
    for code, meta in CORE_WATCH_UNIVERSE.items():
        rt = fetch_kr_realtime(code)
        yf_m = fetch_yf_metrics(meta["yf_ticker"])
        if yf_m["price"] is None:
            alt = f"{code}.KQ" if meta["yf_ticker"].endswith(".KS") else f"{code}.KS"
            yf_m = fetch_yf_metrics(alt)
        disc = fetch_dart_disclosures(code_to_corp.get(code, ""), bgn_de=D90_STR, page_count=15)
        results.append({
            "ticker": code,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "per": rt["per"] or yf_m["per"],
            "pbr": rt["pbr"] or yf_m["pbr"],
            "roe_pct": yf_m["roe_pct"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "today_disclosures": [d for d in disc if d["is_today"]],
            "recent_triggers": [d for d in disc if d["is_positive"] or d["is_red_flag"]][:5],
        })
        time.sleep(0.08)
    return results

# ==============================================================================
# 4. 글로벌 10개 권역 ETF 추세 & 8개국 30개 업종 대표주(240종목) 보유 의사결정 엔진
# ==============================================================================
def evaluate_trend_and_decision(p, r1d, r1m, r6m, sma20, sma60, dd52):
    if p is None:
        return "데이터미확인", "관망(DATA_NA)", "시세 수신 지연으로 추세 판정 보류"

    above_20 = (sma20 is not None and p >= sma20)
    above_60 = (sma60 is not None and p >= sma60)
    m1 = r1m if r1m is not None else 0.0
    m6 = r6m if r6m is not None else 0.0
    dd = dd52 if dd52 is not None else 0.0

    if above_20 and above_60 and m1 > 0 and m6 > 0:
        return (
            "강한 상승추세(정배열)",
            "적극보유(STRONG_HOLD)",
            f"20일·60일 이평선 동시 상회 정배열 + 1M({m1:+.1f}%)/6M({m6:+.1f}%) 우상향 모멘텀 확인"
        )
    if above_20 and m1 > 0:
        return (
            "단기 반등추세",
            "보유유지(HOLD)",
            f"20일 이평선 상향 돌파 및 1M 수익률({m1:+.1f}%) 플러스 전환으로 추세 회복 진행"
        )
    if above_60 and m6 > 0:
        return (
            "중기 상승·단기 숨고르기",
            "보유유지(HOLD)",
            f"60일선 및 6M 중기 추세({m6:+.1f}%) 지지 유효, 단기 조정 소화 구간"
        )
    if m1 <= -12.0 and m6 <= -15.0:
        return (
            "구조적 하락추세",
            "매도·제외(AVOID)",
            f"1M({m1:+.1f}%)·6M({m6:+.1f}%) 동반 급락 및 이평선 하회(고점대비 {dd:.1f}%)로 추세 훼손"
        )
    return (
        "약세·박스권 조정",
        "비중축소·관망(TRIM_OR_WATCH)",
        f"단기 이평선 하회(1M {m1:+.1f}%, 고점대비 {dd:.1f}%)로 추세 반전 확인 전 보수적 대응"
    )

def collect_region_etfs():
    def _fetch_one(etf):
        m = fetch_yf_metrics(etf["ticker"])
        trend, _, _ = evaluate_trend_and_decision(
            m["price"], m["chg_1d_pct"], m["ret_1m_pct"], m["ret_6m_pct"],
            m["sma20"], m["sma60"], m["dd_52w_pct"]
        )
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
            "trend_status": trend,
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_one, REGION_ETFS))

def collect_country_sector_leaders():
    all_tickers = []
    for country, items in COUNTRY_SECTOR_LEADERS.items():
        for _, tkr, _ in items:
            all_tickers.append(tkr)

    hist_df = pd.DataFrame()
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            hist_df = yf.download(
                tickers=all_tickers,
                period="1y",
                interval="1d",
                group_by="ticker",
                auto_adjust=True,
                threads=True,
                progress=False,
            )
    except Exception as e:
        print(f"⚠️ 240종목 일괄 다운로드 경고: {e}")

    full_records = []
    country_summaries = []
    sector_matrix = {}

    for country, items in COUNTRY_SECTOR_LEADERS.items():
        c_rows = []
        for sector, tkr, name in items:
            p = r1d = r1m = r6m = sma20 = sma60 = dd52 = None
            try:
                if not hist_df.empty:
                    if isinstance(hist_df.columns, pd.MultiIndex) and tkr in hist_df.columns.get_level_values(0):
                        s = hist_df[tkr]["Close"].dropna()
                    elif "Close" in hist_df.columns:
                        s = hist_df["Close"].dropna()
                    else:
                        s = pd.Series(dtype=float)

                    if len(s) >= 2:
                        p = safe_round(s.iloc[-1], 2)
                        r1d = safe_round((s.iloc[-1] / s.iloc[-2] - 1) * 100, 2)
                    if len(s) >= 21:
                        r1m = safe_round((s.iloc[-1] / s.iloc[-21] - 1) * 100, 2)
                        sma20 = safe_round(s.iloc[-20:].mean(), 2)
                    if len(s) >= 60:
                        sma60 = safe_round(s.iloc[-60:].mean(), 2)
                    if len(s) >= 126:
                        r6m = safe_round((s.iloc[-1] / s.iloc[-126] - 1) * 100, 2)
                    elif len(s) >= 2:
                        r6m = safe_round((s.iloc[-1] / s.iloc[0] - 1) * 100, 2)
                    if len(s) >= 2 and float(s.max()) > 0:
                        dd52 = safe_round((s.iloc[-1] / float(s.max()) - 1) * 100, 2)
            except Exception:
                pass

            trend, decision, reason = evaluate_trend_and_decision(p, r1d, r1m, r6m, sma20, sma60, dd52)
            row = {
                "country": country,
                "sector": sector,
                "ticker": tkr,
                "name": name,
                "price": p,
                "chg_1d_pct": r1d,
                "ret_1m_pct": r1m,
                "ret_6m_pct": r6m,
                "sma20": sma20,
                "sma60": sma60,
                "dd_52w_pct": dd52,
                "trend": trend,
                "hold_decision": decision,
                "decision_rationale": reason,
            }
            c_rows.append(row)
            full_records.append(row)
            sector_matrix.setdefault(sector, {})[country] = {
                "name": name,
                "ticker": tkr,
                "ret_1m_pct": r1m,
                "ret_6m_pct": r6m,
                "decision": decision,
                "rationale": reason,
            }

        valid_1m = [x["ret_1m_pct"] for x in c_rows if x["ret_1m_pct"] is not None]
        valid_6m = [x["ret_6m_pct"] for x in c_rows if x["ret_6m_pct"] is not None]
        strong_cnt = sum(1 for x in c_rows if "적극보유" in x["hold_decision"])
        hold_cnt   = sum(1 for x in c_rows if "보유유지" in x["hold_decision"])
        avoid_cnt  = sum(1 for x in c_rows if "매도·제외" in x["hold_decision"])
        sorted_1m  = sorted([x for x in c_rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)

        country_summaries.append({
            "country": country,
            "total_sectors": len(c_rows),
            "strong_hold_cnt": strong_cnt,
            "hold_cnt": hold_cnt,
            "avoid_cnt": avoid_cnt,
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3_leaders": [
                {"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m": x["ret_1m_pct"], "decision": x["hold_decision"], "reason": x["decision_rationale"]}
                for x in sorted_1m[:3]
            ],
            "bottom3_laggards": [
                {"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m": x["ret_1m_pct"], "decision": x["hold_decision"], "reason": x["decision_rationale"]}
                for x in sorted_1m[-3:]
            ],
        })

    return {
        "country_summaries": country_summaries,
        "sector_matrix": sector_matrix,
        "all_240_leaders": full_records,
    }

# ==============================================================================
# 5. 배당성장주 Top 30 선별 & 종목별 선정 증명(Proof) 생성 모듈
# ==============================================================================
def build_dividend_top30_with_proof(watchlist, code_to_corp):
    kr_items = [it for it in watchlist if it["market"] == "KR"]
    kr_meta_map = {it["ticker"]: it for it in kr_items}
    all_kr_codes = sorted(kr_meta_map.keys())
    kr_cache = {}

    def _fetch_kr_div(sc):
        rt = fetch_kr_realtime(sc)
        meta = kr_meta_map.get(sc, {})
        yf_hint = meta.get("yf_ticker", "")
        is_kq = yf_hint.endswith(".KQ") or meta.get("exchange") == "KOSDAQ" or sc in KNOWN_KOSDAQ_CODES
        primary_suffix = ".KQ" if is_kq else ".KS"
        secondary_suffix = ".KS" if is_kq else ".KQ"

        yf_m = fetch_yf_metrics(f"{sc}{primary_suffix}")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}{secondary_suffix}")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_div, all_kr_codes):
            kr_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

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
        is_pref = it.get("is_preferred", False)

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": it.get("sector", ""),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "flags": [],
        })

        if mkt == "KR":
            if not grp["common_metrics"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pyf = pb.get("rt", {}), pb.get("yf", {})
                grp["common_metrics"] = {
                    "price": prt.get("price") or pyf.get("price"),
                    "chg_1d_pct": prt.get("chg_pct") if prt.get("chg_pct") is not None else pyf.get("chg_1d_pct"),
                    "per": prt.get("per") or pyf.get("per"),
                    "pbr": prt.get("pbr") or pyf.get("pbr"),
                    "roe_pct": pyf.get("roe_pct"),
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

        # 자본잠식(PBR <= 0) 또는 일회성 극단치(ROE > 100%) 왜곡 방지
        is_neg_equity = (pbr is not None and pbr <= 0)
        if pbr is not None and pbr > 0:
            s_pbr = 20.0 if pbr <= 0.35 else (17.0 if pbr <= 0.50 else (14.0 if pbr <= 0.80 else (10.0 if pbr <= 1.20 else 5.0)))
        else:
            s_pbr = 6.0

        if per is not None and per > 0:
            s_per = 15.0 if per <= 6.0 else (12.0 if per <= 10.0 else (9.0 if per <= 15.0 else (6.0 if per <= 22.0 else 3.0)))
        else:
            s_per = 4.0

        s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
        if is_neg_equity or (roe is not None and roe > 100.0):
            s_roe = 10.0
        else:
            s_roe = min(25.0, round(roe * 1.2, 1)) if (roe and roe > 0) else 10.0

        base_score = round(s_pbr + s_per + s_div + s_roe, 1)
        pref_bonus = max([pv["bonus"] for pv in g["preferred_variants"]], default=0.0)
        final_score = round(base_score + pref_bonus, 1)

        red_flags = [d["title"] for d in g["disclosures_30d"] if d.get("is_red_flag")]
        pos_events = [f"{d['title']}({d['doc_id']})" for d in g["disclosures_30d"] if d.get("is_positive")]

        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                g["flags"].append(f"RedFlag:{d['title']}")
        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")

        roe_note = f"{roe}% (자본잠식·이상치 중립보정)" if (is_neg_equity or (roe is not None and roe > 100.0)) else f"{roe if roe is not None else 'N/A'}%"
        proof_parts = [
            f"총점 {final_score}점 [배당 {s_div}/40({dy if dy is not None else 'N/A'}%), 자산안전마진 {s_pbr}/20(PBR {pbr if pbr is not None else 'N/A'}배), 이익수익률 {s_per}/15(PER {per if per is not None else 'N/A'}배), 자본효율 {s_roe}/25(ROE {roe_note})]"
        ]
        if pref_bonus > 0 and g["preferred_variants"]:
            top_pv = max(g["preferred_variants"], key=lambda x: x["bonus"])
            proof_parts.append(f"우선주({top_pv['name']}) 배당스프레드 +{top_pv['dy_spread_pct']}%p 확보(+{pref_bonus}점 가산)")
        if pos_events:
            proof_parts.append(f"주주환원 공시 트리거: {', '.join(pos_events[:2])}")
        if not red_flags:
            proof_parts.append("최근 30일 악성 자본희석(Red Flag) 0건 통과")
        else:
            proof_parts.append(f"주의 공시 존재({', '.join(red_flags)})")

        g["score_breakdown"] = {"div": s_div, "pbr": s_pbr, "per": s_per, "roe": s_roe, "pref_bonus": pref_bonus}
        g["base_score"] = base_score
        g["pref_bonus"] = pref_bonus
        g["final_score"] = final_score
        g["flags"] = list(dict.fromkeys(g["flags"]))
        g["selection_proof"] = " | ".join(proof_parts)
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    top30 = scored[:30]
    for idx, item in enumerate(top30, 1):
        item["rank"] = idx

    return top30, len(watchlist), len(grouped)

# ==============================================================================
# 6. 한·미 공시·특수상황 레이더 (일간 · 주간 · 월간 각 Top 5 비중복 우선순위 선별)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
    for page in range(1, 12):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=15).json()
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
                        "ticker": sc, "name": cname, "market": "KR",
                        "events": [], "daily_score": 0, "weekly_score": 0, "monthly_score": 0,
                        "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0,
                    })
                    w_pts = (
                        6 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고"))
                        else (4 if ("대량보유" in rnm or "최대주주변경" in rnm or "자기주식취득" in rnm) else 2)
                    )
                    entry["events"].append({
                        "date": rdt, "title": rnm, "doc_id": rno,
                        "weight": w_pts, "url": f"{DART_VIEW_BASE}{rno}"
                    })
                    entry["monthly_cnt"] += 1
                    entry["monthly_score"] += w_pts
                    if rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["weekly_score"] += w_pts * 2
                    if rdt >= DAILY_TARGET_STR:
                        entry["daily_cnt"] += 1
                        entry["daily_score"] += w_pts * 3
        except Exception:
            break

    hits = list(radar_map.values())
    # 일간 -> 주간(일간 제외) -> 월간(일간·주간 제외) 순으로 비중복 우선순위 선별하여 중복 제거
    daily_top   = sorted([x for x in hits if x["daily_cnt"] > 0], key=lambda x: (x["daily_score"], x["daily_cnt"]), reverse=True)[:5]
    daily_tkrs  = {x["ticker"] for x in daily_top}

    weekly_pool = [x for x in hits if x["weekly_cnt"] > 0 and x["ticker"] not in daily_tkrs]
    if len(weekly_pool) < 5:
        weekly_pool = [x for x in hits if x["weekly_cnt"] > 0]
    weekly_top  = sorted(weekly_pool, key=lambda x: (x["weekly_score"], x["weekly_cnt"]), reverse=True)[:5]
    weekly_tkrs = daily_tkrs | {x["ticker"] for x in weekly_top}

    monthly_pool = [x for x in hits if x["monthly_cnt"] > 0 and x["ticker"] not in weekly_tkrs]
    if len(monthly_pool) < 5:
        monthly_pool = [x for x in hits if x["monthly_cnt"] > 0]
    monthly_top  = sorted(monthly_pool, key=lambda x: (x["monthly_score"], x["monthly_cnt"]), reverse=True)[:5]

    enriched = {}
    for horizon, grp, score_key in [("일간(Daily)", daily_top, "daily_score"), ("주간(Weekly)", weekly_top, "weekly_score"), ("월간(Monthly)", monthly_top, "monthly_score")]:
        for rank_idx, it in enumerate(grp, 1):
            sc = it["ticker"]
            if sc not in enriched:
                enriched[sc] = fetch_kr_realtime(sc)
            it["priority_rank"] = rank_idx
            it["priority_score"] = it[score_key]
            it["metrics"] = enriched[sc]
            it["events"] = it["events"][:4]
            top_ev = it["events"][0] if it["events"] else {}
            it["priority_reason"] = (
                f"{horizon} {rank_idx}위 (우선순위 {it[score_key]}점, 누적공시 {it['monthly_cnt']}건) — "
                f"'{top_ev.get('title', '')}'({top_ev.get('date', '')}, doc_id:{top_ev.get('doc_id', '')})"
            )

    return {"daily_top5": daily_top, "weekly_top5": weekly_top, "monthly_top5": monthly_top}

def load_sec_cik_map():
    cik_map = {}
    for url in [f"{SEC_FILES_BASE}/company_tickers_exchange.json", f"{SEC_FILES_BASE}/company_tickers.json"]:
        try:
            r = session.get(url, headers=SEC_HEADERS, timeout=15)
            if r.status_code != 200:
                continue
            js = r.json()
            if isinstance(js, dict) and "fields" in js and "data" in js:
                fields = js["fields"]
                idx_cik = fields.index("cik")
                idx_name = fields.index("name")
                idx_tkr = fields.index("ticker")
                for row in js["data"]:
                    c10 = str(row[idx_cik]).zfill(10)
                    tkr = str(row[idx_tkr]).strip().upper()
                    if tkr:
                        cik_map[c10] = {"ticker": tkr, "name": str(row[idx_name]).strip()}
            elif isinstance(js, dict):
                for v in js.values():
                    c10 = str(v.get("cik_str", "")).zfill(10)
                    tkr = str(v.get("ticker", "")).strip().upper()
                    if tkr:
                        cik_map[c10] = {"ticker": tkr, "name": str(v.get("title", "")).strip()}
            if cik_map:
                return cik_map
        except Exception:
            continue
    return cik_map

def scan_us_new_radar(excluded_tickers):
    cik_map = load_sec_cik_map()
    us_map = {}
    start_dt_str = (EFFECTIVE_DAILY_DT - timedelta(days=30)).strftime("%Y-%m-%d")
    end_dt_str   = NOW_DT.strftime("%Y-%m-%d")
    daily_cut    = (EFFECTIVE_DAILY_DT - timedelta(days=1)).strftime("%Y-%m-%d")
    weekly_cut   = (EFFECTIVE_DAILY_DT - timedelta(days=7)).strftime("%Y-%m-%d")

    # 1차: SEC 공식 EFTS 전문검색 API로 최근 30일 SC 13D / SC TO / SC 13E-3 / DEFC14A 일괄 조회
    try:
        params = {
            "forms": "SC 13D,SC TO-T,SC TO-I,SC 13E-3,DEFC14A,PREC14A",
            "dateRange": "custom",
            "startdt": start_dt_str,
            "enddt": end_dt_str,
        }
        r = session.get(SEC_EFTS_URL, params=params, headers=SEC_HEADERS, timeout=15)
        if r.status_code == 200:
            hits_raw = (r.json().get("hits") or {}).get("hits") or []
            for h in hits_raw:
                src = h.get("_source") or {}
                form_up = str(src.get("form") or src.get("root_form") or "").upper().strip()
                f_date  = str(src.get("file_date") or "")[:10]
                adsh    = str(src.get("adsh") or h.get("_id") or "").split(":")[0].strip()
                ciks    = src.get("ciks") or []
                names   = src.get("display_names") or []

                mapped = None
                cik_10 = ""
                for c in ciks:
                    c10 = str(c).zfill(10)
                    if c10 in cik_map:
                        mapped = cik_map[c10]
                        cik_10 = c10
                        break
                if not mapped:
                    continue
                tkr = mapped["ticker"]
                if tkr in excluded_tickers or tkr.endswith("W") or tkr.endswith("U") or len(tkr) > 5:
                    continue

                cik_num = str(int(cik_10))
                doc_url = f"{SEC_ARCH_BASE}/data/{cik_num}/{adsh.replace('-', '')}/{adsh}-index.htm" if adsh else ""
                w_pts = (
                    6 if any(k in form_up for k in ("SC TO-T", "SC 13E-3"))
                    else (5 if "SC TO-I" in form_up else (4 if "SC 13D" in form_up else 3))
                )
                entry = us_map.setdefault(tkr, {
                    "ticker": tkr,
                    "name": mapped["name"] or (names[0] if names else tkr),
                    "market": "US",
                    "events": [],
                    "daily_score": 0, "weekly_score": 0, "monthly_score": 0,
                    "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0,
                })
                entry["events"].append({
                    "date": f_date, "form": form_up, "doc_id": adsh,
                    "weight": w_pts, "url": doc_url
                })
                entry["monthly_cnt"] += 1
                entry["monthly_score"] += w_pts
                if f_date >= weekly_cut:
                    entry["weekly_cnt"] += 1
                    entry["weekly_score"] += w_pts * 2
                if f_date >= daily_cut:
                    entry["daily_cnt"] += 1
                    entry["daily_score"] += w_pts * 3
    except Exception:
        pass

    # 2차 폴백: EFTS 응답이 비어있을 경우 최근 10거래일 master.idx 직접 스캔
    if not us_map:
        for d_offset in range(0, 12):
            dt_obj = NOW_DT - timedelta(days=d_offset)
            if dt_obj.weekday() >= 5:
                continue
            qtr = (dt_obj.month - 1) // 3 + 1
            ymd = dt_obj.strftime("%Y%m%d")
            f_dash = dt_obj.strftime("%Y-%m-%d")
            idx_url = f"{SEC_ARCH_BASE}/daily-index/{dt_obj.year}/QTR{qtr}/master.{ymd}.idx"
            try:
                resp = session.get(idx_url, headers=SEC_HEADERS, timeout=8)
                if resp.status_code != 200:
                    continue
                in_data = False
                for line in resp.text.splitlines():
                    if not in_data:
                        if line.startswith("-----"):
                            in_data = True
                        continue
                    parts = line.split("|")
                    if len(parts) < 5:
                        continue
                    cik_raw, cname, form_type, date_filed, fname = [p.strip() for p in parts[:5]]
                    ft_up = form_type.upper()
                    if ft_up not in TARGET_SEC_FORMS:
                        continue
                    cik_10 = cik_raw.zfill(10)
                    mapped = cik_map.get(cik_10)
                    if not mapped:
                        continue
                    tkr = mapped["ticker"]
                    if tkr in excluded_tickers or tkr.endswith("W") or tkr.endswith("U"):
                        continue
                    adsh = fname.rsplit("/", 1)[-1].replace(".txt", "")
                    cik_num = str(int(cik_10))
                    doc_url = f"{SEC_ARCH_BASE}/data/{cik_num}/{adsh.replace('-', '')}/{adsh}-index.htm"
                    w_pts = 5 if "SC TO" in ft_up or "13E-3" in ft_up else 3
                    entry = us_map.setdefault(tkr, {
                        "ticker": tkr, "name": mapped["name"] or cname, "market": "US",
                        "events": [], "daily_score": 0, "weekly_score": 0, "monthly_score": 0,
                        "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0,
                    })
                    entry["events"].append({"date": date_filed or f_dash, "form": ft_up, "doc_id": adsh, "weight": w_pts, "url": doc_url})
                    entry["monthly_cnt"] += 1
                    entry["monthly_score"] += w_pts
                    if d_offset <= 7:
                        entry["weekly_cnt"] += 1
                        entry["weekly_score"] += w_pts * 2
                    if d_offset <= 2:
                        entry["daily_cnt"] += 1
                        entry["daily_score"] += w_pts * 3
            except Exception:
                continue

    hits = list(us_map.values())
    daily_top   = sorted([x for x in hits if x["daily_cnt"] > 0], key=lambda x: (x["daily_score"], x["daily_cnt"]), reverse=True)[:5]
    daily_tkrs  = {x["ticker"] for x in daily_top}

    weekly_pool = [x for x in hits if x["weekly_cnt"] > 0 and x["ticker"] not in daily_tkrs]
    if len(weekly_pool) < 5:
        weekly_pool = [x for x in hits if x["weekly_cnt"] > 0]
    weekly_top  = sorted(weekly_pool, key=lambda x: (x["weekly_score"], x["weekly_cnt"]), reverse=True)[:5]
    weekly_tkrs = daily_tkrs | {x["ticker"] for x in weekly_top}

    monthly_pool = [x for x in hits if x["monthly_cnt"] > 0 and x["ticker"] not in weekly_tkrs]
    if len(monthly_pool) < 5:
        monthly_pool = [x for x in hits if x["monthly_cnt"] > 0]
    monthly_top  = sorted(monthly_pool, key=lambda x: (x["monthly_score"], x["monthly_cnt"]), reverse=True)[:5]

    enriched = {}
    for horizon, grp, score_key in [("일간(Daily)", daily_top, "daily_score"), ("주간(Weekly)", weekly_top, "weekly_score"), ("월간(Monthly)", monthly_top, "monthly_score")]:
        for rank_idx, it in enumerate(grp, 1):
            tkr = it["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_metrics(tkr)
            it["priority_rank"] = rank_idx
            it["priority_score"] = it[score_key]
            it["metrics"] = enriched[tkr]
            it["events"] = it["events"][:4]
            top_ev = it["events"][0] if it["events"] else {}
            it["priority_reason"] = (
                f"{horizon} {rank_idx}위 (우선순위 {it[score_key]}점, 누적공시 {it['monthly_cnt']}건) — "
                f"SEC {top_ev.get('form', '')}({top_ev.get('date', '')}, doc_id:{top_ev.get('doc_id', '')})"
            )

    return {"daily_top5": daily_top, "weekly_top5": weekly_top, "monthly_top5": monthly_top}

# ==============================================================================
# 7. 무중단 정량 폴백 리포트 생성기
# ==============================================================================
def build_deterministic_fallback_report(payload, err_reason=""):
    lines = []
    if err_reason:
        lines.append(f"> **[시스템 안내]** Gemini LLM 일시 응답 지연({err_reason})으로 인해 수집된 실시간 원장 데이터를 기반으로 **정량 무중단 엔진이 전체 리포트를 완결 생성**했습니다.\n")

    lines.append("### 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표]")
    lines.append("| 구분 | 종목명 (티커) | 목표 비중 밴드 | 현재가 | PER / PBR | 배당률 | 최신 공시(doc_id) | 전략 트랙 |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for c in payload.get("core_and_watch_8", []):
        ev = (c.get("today_disclosures") or c.get("recent_triggers") or [{}])[0]
        ev_str = f"{ev.get('title', '없음')} ({ev.get('date', '-')}, {ev.get('doc_id', '-')})" if ev.get("title") else "특이공시 없음"
        lines.append(
            f"| {c['group']} | {c['name']} ({c['ticker']}) | {c['weight_band']} | {c['price']} | "
            f"{c['per']} / {c['pbr']} | {c['div_yield_pct']}% | {ev_str} | {c['track']} |"
        )
    lines.append("")

    lines.append("### 2. [배당성장주 Top 30 선별 결과 및 종목별 선정 증명]")
    lines.append("| 순위 | 종목명 (티커) | 시장/업종 | 주가 | PER / PBR | 배당률(우선주) | 최종점수 | 선정 증명 근거 |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for item in payload.get("dividend_top30", []):
        cm = item.get("common_metrics", {})
        pv_str = ""
        if item.get("preferred_variants"):
            top_pv = max(item["preferred_variants"], key=lambda x: x["bonus"])
            pv_str = f" (우:{top_pv['div_yield_pct']}%)"
        lines.append(
            f"| {item['rank']}위 | {item['parent_name']} ({item['parent_ticker']}) | {item['market']}/{item['sector']} | "
            f"{cm.get('price')} | {cm.get('per')} / {cm.get('pbr')} | {cm.get('div_yield_pct')}%{pv_str} | "
            f"**{item['final_score']}점** | {item['selection_proof']} |"
        )
    lines.append("")

    lines.append("### 3. [한·미 공시·특수상황 레이더 — 일간 · 주간 · 월간 각 Top 5 우선순위 선별]")
    for mkt_label, mkt_key in [("한국 DART", "kr"), ("미국 SEC EDGAR", "us")]:
        mkt_radar = payload.get("new_radar", {}).get(mkt_key, {})
        for h_label, h_key in [("일간(Daily) Top 5", "daily_top5"), ("주간(Weekly) Top 5", "weekly_top5"), ("월간(Monthly) Top 5", "monthly_top5")]:
            lines.append(f"#### • {mkt_label} — {h_label}")
            items = mkt_radar.get(h_key, [])
            if not items:
                lines.append("- 해당 기간 내 필터 조건을 충족하는 신규 특이공시 포착 건수 0건\n")
                continue
            lines.append("| 우선순위 | 종목명 (티커) | 주가 | 핵심 공시 & 일자 | doc_id | 우선순위 선별 근거 |")
            lines.append("| :--- | :--- | :--- | :--- | :--- | :--- |")
            for it in items:
                ev = (it.get("events") or [{}])[0]
                ev_title = ev.get("title") or ev.get("form") or "-"
                lines.append(
                    f"| {it['priority_rank']}위 | {it['name']} ({it['ticker']}) | {it.get('metrics', {}).get('price')} | "
                    f"{ev_title} ({ev.get('date', '-')}) | {ev.get('doc_id', '-')} | {it['priority_reason']} |"
                )
            lines.append("")

    lines.append("### 4. [글로벌 10개 권역 ETF 추세 & 8개국 30개 업종 시총 대표주 보유 의사결정]")
    lines.append("| 권역 | 티커 | ETF명 | 현재가 | 1D(%) | 1M(%) | 6M(%) | PER | 배당률(%) | 추세 판정 |")
    lines.append("| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |")
    for e in payload.get("region_etfs_10", []):
        lines.append(
            f"| {e['region']} | {e['ticker']} | {e['name']} | {e['price']} | {e['chg_1d_pct']} | "
            f"{e['ret_1m_pct']} | {e['ret_6m_pct']} | {e['per']} | {e['div_yield_pct']} | **{e['trend_status']}** |"
        )
    lines.append("\n#### • 8개 핵심국(30개 업종) 국가별 추세 및 보유 의사결정 요약")
    for cs in payload.get("country_sector_30_summary", []):
        top_str = ", ".join([f"{x['sector']}:{x['name']}({x['ret_1m']:+.1f}%, {x['decision']})" for x in cs.get("top3_leaders", [])])
        bot_str = ", ".join([f"{x['sector']}:{x['name']}({x['ret_1m']:+.1f}%, {x['decision']})" for x in cs.get("bottom3_laggards", [])])
        lines.append(
            f"- **{cs['country']}**: 적극보유 {cs['strong_hold_cnt']}개 / 보유유지 {cs['hold_cnt']}개 / 매도·제외 {cs['avoid_cnt']}개 "
            f"(1M 평균 {cs['avg_1m_pct']}%, 6M 평균 {cs['avg_6m_pct']}%) | 강세 Top3: [{top_str}] | 약세 Bottom3: [{bot_str}]"
        )
    lines.append("\n#### • 30개 글로벌 업종별 시총 대표주 보유 의사결정 매트릭스 (KR · US · JP · CN 대표 기준)")
    lines.append("| 업종 | 한국 (KR) 의사결정 & 근거 | 미국 (US) 의사결정 & 근거 | 일본 (JP) 의사결정 & 근거 | 중국 (CN) 의사결정 & 근거 |")
    lines.append("| :--- | :--- | :--- | :--- | :--- |")
    for sec, cmap in payload.get("sector_30_leaders_decision_matrix", {}).items():
        cells = []
        for c_code in ("KR", "US", "JP", "CN"):
            d = cmap.get(c_code, {})
            cells.append(f"**{d.get('name','-')}** [{d.get('decision','-')}]: {d.get('rationale','-')}")
        lines.append(f"| {sec} | {' | '.join(cells)} |")

    top3_div = [f"{x['parent_name']}({x['final_score']}점)" for x in payload.get("dividend_top30", [])[:3]]
    lines.append("\n### 5. [AI 버크셔 4인 구루(워렌 버핏 · 찰리 멍거 · 단융핑 · 리루) 종합 투자 의견]")
    lines.append(f"- **워렌 버핏 (해자·자본배치):** 배당성장 최상위권({', '.join(top3_div)})과 코어 무차입 현금창출 기업처럼 잉여현금흐름(FCF)을 주주환원으로 직결하는 기업은 장기 복리의 핵심입니다.")
    lines.append("- **찰리 멍거 (역발상·인센티브):** PBR 0.5배 미만 자산주라도 대주주가 소액주주 이익을 희석하는 자사주 처분·CB 발행을 일삼으면 반드시 피해야 하며, DART/SEC 레이더의 소각·공개매수 트리거가 작동하는 종목만 선별하십시오.")
    lines.append("- **단융핑 (사업 본질·주주 대우):** 우선주 배당 스프레드가 크고 배당성향을 상향하는 기업은 경영진이 주주를 동업자로 대우한다는 증거이므로 조정 시마다 비중을 늘릴 근거가 명확합니다.")
    lines.append("- **리루 (10년 거버넌스·글로벌 비교우위):** 8개국 30개 업종 중 20일·60일 정배열(`적극보유`)을 유지하는 글로벌 리더와 한국 저PBR 주주환원주를 병행 보유하면 체제 전환기 방어력과 상승 탄력을 동시에 확보할 수 있습니다.")
    return "\n".join(lines)

# ==============================================================================
# 8. AI 버크셔 4인 구루 + 깐깐한 김이사 통합 감사 리포트 생성기
# ==============================================================================
def discover_active_gemini_models(client):
    bad_tokens = (
        "image", "tts", "audio", "embedding", "aqa", "vision",
        "2.0", "2.5", "1.5", "1.0", "argon", "carbon", "hydrogen", "neon", "nano"
    )
    discovered = []
    try:
        for m in client.models.list():
            m_name = getattr(m, "name", "")
            methods = getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or []
            if "gemini" in m_name.lower() and (not methods or "generateContent" in methods):
                clean = m_name.replace("models/", "").strip()
                if not any(b in clean.lower() for b in bad_tokens):
                    discovered.append(clean)
    except Exception:
        pass

    # API 키에서 실제 조회된 최신 모델을 최우선 배치하고 검증된 현역 3.x 모델을 후순위로 보강
    fallback_3x = ["gemini-3.8-flash", "gemini-3.5-flash-lite", "gemini-3.8-pro", "gemini-3.1-flash-lite"]
    merged = sorted(list(dict.fromkeys(discovered)), reverse=True) + fallback_3x
    return list(dict.fromkeys(merged))

def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    candidate_models = discover_active_gemini_models(client)

    prompt = f"""
너는 가치투자 대가 4인(**워렌 버핏 · 찰리 멍거 · 단융핑 · 리루**)으로 구성된 'AI 버크셔 투자감사위원회'이자,
증거기반 회계·공시 감사관(**'깐깐한 김이사'**)이다.

[절대 준수 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 오직 **상대 비중(%) · 멀티플(PER/PBR) · 배당률(%) · 수익률(%)** 기준으로만 작성하라.
2. 아래 JSON 원장에 없는 수치는 절대 추정하거나 지어내지 말고 반드시 `'N/A'`로 표기하라.
3. 공시 이벤트를 인용할 때는 반드시 원장의 접수일자 및 `doc_id`를 병기하라.

[기준 시각]: {NOW_KST} (일간 레이더 기준 영업일: {DAILY_TARGET_STR})
[실시간 통합 원장 데이터]:
{json.dumps(payload, ensure_ascii=False, indent=2)}

아래 **5개 섹션 구조**를 빠짐없이 디테일하게 작성하라:

### 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표]
- 종목명(티커), 역할, 현재 비중(목표 밴드), 현재가·PER·PBR·배당률, 최신 DART 공시(`doc_id` 및 일자), 실행 의견(비중확대/유지/일부순환매)을 마크다운 표로 정리하고 리밸런싱 포인트를 3줄로 요약하라.

### 2. [배당성장주 Top 30 선별 결과 및 종목별 선정 증명]
- `dividend_top30`에 수록된 **30개 종목 전체**를 순위(1~30위)대로 마크다운 표에 빠짐없이 출력하라.
  * 표 컬럼: `순위 | 종목명(티커) | 시장/업종 | 주가 | PER / PBR | 배당률(우선주 스프레드) | 최종점수 | 선정 증명 근거(핵심 사유)`
- 표 하단에 **상위 핵심 선별주(1~10위 및 우선주 스프레드 우위주)에 대해 왜 이 종목들이 골라졌는지 팩터 득점·안전마진·주주환원 공시 근거를 들어 구체적으로 증명**하라.

### 3. [한·미 공시·특수상황 레이더 — 일간 · 주간 · 월간 각 Top 5 우선순위 선별]
- 기존 유니버스와 중복되지 않은 신규 포착 종목을 **한국(DART) 일간 5개 · 주간 5개 · 월간 5개**와 **미국(SEC EDGAR) 일간 5개 · 주간 5개 · 월간 5개**로 구분하여 우선순위(1~5위)별로 출력하라. (데이터가 5개 미만인 구간은 포착된 건수만큼 표기하고 사유 명시)
  * 각 종목마다 `우선순위 | 종목명(티커) | 현재가 · 멀티플/배당률 | 핵심 공시명(Form) & 일자 | doc_id | 우선순위 선별 근거`를 명확히 제시하라.

### 4. [글로벌 10개 권역 ETF 추세 분석 & 8개국 30개 업종 시총 대표주 보유 의사결정]
- **(4-1) 글로벌 10개 권역 대표 ETF 추세 비교표**: `EWY, SPY, EWJ, MCHI, EWT, EWH, VNM, INDA, ILF, ASEA`의 현재가, 1D/1M/6M 수익률, PER, 배당률, **추세 판정** 및 글로벌 자금 흐름 해석.
- **(4-2) 8개국(KR·US·CN·JP·TW·HK·VN·IN) 국가별 30개 업종 대표주 추세 요약**: 국가별 `적극보유(STRONG_HOLD)` vs `매도·제외(AVOID)` 분포, 1M/6M 평균 수익률, 강세 Top 3 및 약세 Bottom 3 대표주와 보유 의사결정 근거.
- **(4-3) 30개 글로벌 업종별 시총 대표주 보유 의사결정 매트릭스**: 30개 업종 전체에 대해 주요국 대표주의 추세 지표와 **`적극보유` / `보유유지` / `비중축소·관망` / `매도·제외` 의사결정 및 정량 근거**를 체계적으로 정리하라.

### 5. [AI 버크셔 4인 구루(워렌 버핏 · 찰리 멍거 · 단융핑 · 리루) 종합 투자 의견]
- 본 리포트 전반(코어·관찰주, 배당성장주 Top 30, 한·미 레이더 Top 5, 8개국 업종 대표주)에서 언급된 **구체적 종목명과 수치를 직접 인용**하여 4인 거장 각각의 고유 투자 철학 기준 심층 의견으로 마무리하라:
  1. **워렌 버핏 (Warren Buffett — 경제적 해자·자본배치·FCF):** 언급된 핵심 종목 중 영구적 경쟁우위와 주주환원 자본배치가 입증된 최선호 종목과 경계 종목 평론.
  2. **찰리 멍거 (Charlie Munger — 역발상·인센티브·회피 원칙):** 대주주·경영진의 인센티브 정렬도, 밸류에이션 안전마진, 그리고 반드시 피해야 할 가치함정(Value Trap) 종목 지적.
  3. **단융핑 (Duan Yongping — 사업 본질·스톱 두잉·주주 대우):** 소액주주를 동업자로 대우하는 기업 vs 지배구조 디스카운트가 고착된 기업 구분 및 장기 보유 관점.
  4. **리루 (Li Lu — 10년 거버넌스 내구도 & 아시아·글로벌 비교우위):** 글로벌 8개국 업종 대표주 및 한국·아시아 저PBR 가치주 간 상대 매력도와 10년 복리 성장 잠재력 평가.
  5. **[AI 버크셔 위원회 최종 합의 결론]:** 현 시점 계좌 운용의 최우선 실행 액션(비중 조절 · 신규 편입 검토 · 추세 이탈 제외) 3가지를 명확히 선언하며 마무리하라.
"""

    last_err = None
    for m_name in candidate_models[:8]:
        for attempt in range(1, 3):
            try:
                resp = client.models.generate_content(
                    model=m_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.15)
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {m_name})")
                    return resp.text.strip()
            except Exception as e:
                last_err = e
                err_s = str(e)
                print(f"⚠️ 모델 {m_name} 호출 (시도 {attempt}/2): {err_s[:150]}")
                if "404" in err_s or "NOT_FOUND" in err_s:
                    break
                if any(k in err_s for k in ("503", "UNAVAILABLE", "429", "RESOURCE_EXHAUSTED")) and attempt < 2:
                    time.sleep(5.0 * attempt)
                    continue
                break

    print(f"⚠️ 모든 Gemini API 일시 지연으로 정량 무중단 엔진 리포트로 전환합니다: {last_err}")
    return build_deterministic_fallback_report(payload, err_reason=str(last_err)[:120])

# ==============================================================================
# 9. 아티팩트 저장 · Google Docs 동기화 · 네이버 메일(HTML+Text) 발송
# ==============================================================================
def save_ledger_json(payload):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    print(f"✅ [원장 JSON 선행 백업 완료] {json_path}")
    return json_path

def save_report_md(report_text):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    print(f"✅ [최종 리포트 MD 저장 완료] {md_path}")
    return md_path

def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON:
        return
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
        print("✅ [Google Docs 동기화 완료]")
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}")

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.55; max-width: 1160px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []

    def _format_inline(txt):
        return re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", txt)

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 12.5px; table-layout: auto;">')
        for idx, r in enumerate(table_rows):
            cells = [c.strip() for c in r.strip("|").split("|")]
            if idx == 1 and all(set(c) <= {"-", ":"} for c in cells if c):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f3f4f6" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f9fafb")
            row_cells = []
            for c_idx, c in enumerate(cells):
                # 좁은 수치/순위 컬럼은 한 글자씩 세로 줄바꿈되지 않도록 nowrap 적용
                nowrap = "white-space: nowrap;" if (idx == 0 or c_idx < len(cells) - 1) else "min-width: 240px;"
                row_cells.append(
                    f'<{tag} style="border: 1px solid #d1d5db; padding: 6px 8px; background: {bg}; text-align: left; {nowrap}">{_format_inline(c)}</{tag}>'
                )
            html_parts.append(f"<tr>{''.join(row_cells)}</tr>")
        html_parts.append("</table>")
        in_table = False
        table_rows = []

    for line in lines:
        s = line.strip()
        if s.startswith("|") and s.endswith("|"):
            in_table = True
            table_rows.append(s)
            continue
        if in_table:
            _flush_table()
        if s.startswith("#### "):
            html_parts.append(f'<h4 style="color: #1f2937; margin-top: 16px;">{_format_inline(s[5:])}</h4>')
        elif s.startswith("### "):
            html_parts.append(f'<h3 style="color: #111827; border-bottom: 1px solid #e5e7eb; padding-bottom: 4px; margin-top: 22px;">{_format_inline(s[4:])}</h3>')
        elif s.startswith("## "):
            html_parts.append(f'<h2 style="color: #1e3a8a; margin-top: 26px;">{_format_inline(s[3:])}</h2>')
        elif s.startswith("# "):
            html_parts.append(f'<h1 style="color: #1e3a8a;">{_format_inline(s[2:])}</h1>')
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin-left: 12px; margin-bottom: 4px;">• {_format_inline(s[2:])}</div>')
        elif s:
            html_parts.append(f"<p style='margin: 6px 0;'>{_format_inline(s)}</p>")

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
        print("ℹ️ NAVER_APP_PASS 미입력 — 네이버 메일 발송 건너뜀")
        return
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
# 10. 메인 실행 파이프라인
# ==============================================================================
def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("DART_API_KEY와 GEMINI_API_KEY 환경변수(또는 상단 설정값)를 먼저 입력하세요.")

    print(f"⏳ [1/5] 코어·관찰 8종목 및 글로벌 10개 권역 ETF 추세 수집 중 ({NOW_KST}, 일간기준:{DAILY_TARGET_STR})...")
    code_to_corp = get_corp_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("⏳ [2/5] 8개 핵심국 × 30개 업종 시총 대표주(240종목) 추세 및 보유 의사결정 산출 중...")
    leaders_data = collect_country_sector_leaders()

    print("⏳ [3/5] 배당성장주 유니버스 채점 및 Top 30 선정 증명 생성 중...")
    watchlist = load_dividend_watchlist()
    div_top30, total_tickers, total_groups = build_dividend_top30_with_proof(watchlist, code_to_corp)

    print("⏳ [4/5] 한·미 공시·특수상황 레이더(일간·주간·월간 각 Top 5 비중복 우선순위 선별) 스캔 중...")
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

    ai_payload = {
        "core_and_watch_8": core_watch,
        "dividend_universe_meta": {"total_tickers": total_tickers, "total_groups": total_groups},
        "dividend_top30": div_top30,
        "new_radar": {"kr": kr_radar, "us": us_radar},
        "region_etfs_10": region_etfs,
        "country_sector_30_summary": leaders_data["country_summaries"],
        "sector_30_leaders_decision_matrix": leaders_data["sector_matrix"],
    }
    full_ledger_payload = dict(ai_payload, all_240_country_sector_leaders=leaders_data["all_240_leaders"])

    save_ledger_json(full_ledger_payload)

    print("🧠 [5/5] AI 버크셔 4인 구루 종합 감사 리포트 생성 및 배포 중...")
    report_body = generate_ai_report(ai_payload)
    final_report = (
        f"# 📊 [AI 버크셔 종합 투자 감사 리포트 v5.0]\n"
        f"- **갱신 시각:** {NOW_KST} (일간 레이더 기준 영업일: {DAILY_TARGET_STR})\n"
        f"- **구성 범위:** 코어·관찰 8종 | 배당성장 Top 30 & 선정 증명 | 한·미 공시 레이더(일·주·월 각 Top 5) | 글로벌 10 ETF & 8개국 30업종 대표주 보유 의사결정 | 4인 구루 총평\n\n"
        + report_body
    )

    save_report_md(final_report)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(f"[AI 버크셔 종합감사 v5.0] {NOW_DT.strftime('%m/%d %H:%M')} 배당Top30·한미레이더·글로벌30업종·4인구루 총평", final_report)
    print("\n" + "=" * 72 + "\n" + final_report)

if __name__ == "__main__":
    main()
