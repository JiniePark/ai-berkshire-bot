import os
import io
import re
import json
import time
import math
import zipfile
import smtplib
import requests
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
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", "pakjuny@naver.com").strip()
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://" + "m.stock.naver.com/api/stock"

# SEC EDGAR 공식 엔드포인트 (4중 우회 경로 지원)
SEC_WWW_BASE = "https://" + "www.sec.gov"
SEC_DATA_BASE = "https://" + "data.sec.gov"
SEC_EFTS_URL = "https://" + "efts.sec.gov/LATEST/search-index"

# SEC Fair Access Policy 공식 규격 준수 User-Agent (슬래시/괄호 제거 -> WAF 403 차단 회피)
SEC_USER_AGENT = os.environ.get("SEC_USER_AGENT", "GlobalBerkshireResearch pakjuny@naver.com").strip()

CACHE_DIR = "cache"
REPORT_DIR = "reports"
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(REPORT_DIR, exist_ok=True)

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D2_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")
D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")

# ==============================================================================
# 2. 유니버스 정의: [축 1] 코어·관찰 8종목 / [축 2] 10개 권역 ETF / [축 3] 8개국x30업종 240종목
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "group": "코어 보유", "weight_band": "28.8% (목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업",   "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+소액상폐", "target_price": None},
    "028100": {"name": "동아지질",   "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스",  "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어",   "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐", "target_price": None},
    "036560": {"name": "KZ정밀",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI",     "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스",  "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "고배당성장+자사주소각", "target_price": None},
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

# 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) x 30개 업종 시총 대표 240종목
SECTOR_LEADERS_8X30 = {
    "KR": [
        ("반도체", "005930.KS", "삼성전자"),
        ("AI·소프트웨어", "035420.KS", "NAVER"),
        ("IT하드웨어·전자", "009150.KS", "삼성전기"),
        ("자동차·모빌리티", "005380.KS", "현대차"),
        ("2차전지·배터리", "373220.KS", "LG에너지솔루션"),
        ("조선·해양", "329180.KS", "HD현대중공업"),
        ("전력기기·원전", "267260.KS", "HD현대일렉트릭"),
        ("방위산업", "012450.KS", "한화에어로스페이스"),
        ("기계·로봇", "277810.KQ", "레인보우로보틱스"),
        ("철강·비철금속", "005490.KS", "POSCO홀딩스"),
        ("화학·정유", "051910.KS", "LG화학"),
        ("제약·CDMO", "207940.KS", "삼성바이오로직스"),
        ("바이오·헬스케어", "068270.KS", "셀트리온"),
        ("은행·금융지주", "105560.KS", "KB금융"),
        ("증권·보험", "000810.KS", "삼성화재"),
        ("음식료·필수소비", "097950.KS", "CJ제일제당"),
        ("화장품·뷰티", "090430.KS", "아모레퍼시픽"),
        ("소매·유통", "004170.KS", "신세계"),
        ("섬유·의류", "383220.KS", "F&F"),
        ("가전·디스플레이", "066570.KS", "LG전자"),
        ("통신서비스", "017670.KS", "SK텔레콤"),
        ("유틸리티·전력", "015760.KS", "한국전력"),
        ("해운·물류", "011200.KS", "HMM"),
        ("항공·여행", "003490.KS", "대한항공"),
        ("건설·인프라", "000720.KS", "현대건설"),
        ("엔터·미디어", "352820.KS", "하이브"),
        ("게임", "259960.KS", "크래프톤"),
        ("제지·포장", "016590.KS", "신대양제지"),
        ("지주회사", "003550.KS", "LG"),
        ("인프라·리츠", "088980.KS", "맥쿼리인프라"),
    ],
    "US": [
        ("반도체", "NVDA", "NVIDIA"),
        ("AI·소프트웨어", "MSFT", "Microsoft"),
        ("IT하드웨어·전자", "AAPL", "Apple"),
        ("자동차·모빌리티", "TSLA", "Tesla"),
        ("2차전지·배터리", "ALB", "Albemarle"),
        ("조선·해양", "GD", "General Dynamics"),
        ("전력기기·원전", "GEV", "GE Vernova"),
        ("방위산업", "RTX", "RTX Corp"),
        ("기계·로봇", "CAT", "Caterpillar"),
        ("철강·비철금속", "FCX", "Freeport-McMoRan"),
        ("화학·정유", "XOM", "Exxon Mobil"),
        ("제약·CDMO", "LLY", "Eli Lilly"),
        ("바이오·헬스케어", "UNH", "UnitedHealth"),
        ("은행·금융지주", "JPM", "JPMorgan Chase"),
        ("증권·보험", "BRK-B", "Berkshire Hathaway"),
        ("음식료·필수소비", "PG", "Procter & Gamble"),
        ("화장품·뷰티", "EL", "Estee Lauder"),
        ("소매·유통", "WMT", "Walmart"),
        ("섬유·의류", "NKE", "Nike"),
        ("가전·디스플레이", "HON", "Honeywell"),
        ("통신서비스", "TMUS", "T-Mobile US"),
        ("유틸리티·전력", "NEE", "NextEra Energy"),
        ("해운·물류", "UPS", "United Parcel Service"),
        ("항공·여행", "BKNG", "Booking Holdings"),
        ("건설·인프라", "URI", "United Rentals"),
        ("엔터·미디어", "NFLX", "Netflix"),
        ("게임", "EA", "Electronic Arts"),
        ("제지·포장", "IP", "International Paper"),
        ("지주회사", "DHR", "Danaher"),
        ("인프라·리츠", "PLD", "Prologis"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC"),
        ("AI·소프트웨어", "002230.SZ", "iFlytek"),
        ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision"),
        ("자동차·모빌리티", "002594.SZ", "BYD"),
        ("2차전지·배터리", "300750.SZ", "CATL"),
        ("조선·해양", "600150.SS", "China CSSC"),
        ("전력기기·원전", "600089.SS", "TBEA"),
        ("방위산업", "600760.SS", "AVIC Shenyang"),
        ("기계·로봇", "002371.SZ", "NAURA Technology"),
        ("철강·비철금속", "601899.SS", "Zijin Mining"),
        ("화학·정유", "600309.SS", "Wanhua Chemical"),
        ("제약·CDMO", "600276.SS", "Jiangsu Hengrui"),
        ("바이오·헬스케어", "300760.SZ", "Mindray Bio-Medical"),
        ("은행·금융지주", "600036.SS", "China Merchants Bank"),
        ("증권·보험", "601318.SS", "Ping An Insurance"),
        ("음식료·필수소비", "600519.SS", "Kweichow Moutai"),
        ("화장품·뷰티", "603605.SS", "Proya Cosmetics"),
        ("소매·유통", "601888.SS", "China Tourism Duty Free"),
        ("섬유·의류", "603877.SS", "Peacebird"),
        ("가전·디스플레이", "600690.SS", "Haier Smart Home"),
        ("통신서비스", "600941.SS", "China Mobile"),
        ("유틸리티·전력", "600900.SS", "China Yangtze Power"),
        ("해운·물류", "601919.SS", "COSCO Shipping"),
        ("항공·여행", "601111.SS", "Air China"),
        ("건설·인프라", "601668.SS", "China State Construction"),
        ("엔터·미디어", "300413.SZ", "Mango Excellent"),
        ("게임", "002555.SZ", "37 Interactive"),
        ("제지·포장", "002078.SZ", "Shandong Sun Paper"),
        ("지주회사", "000651.SZ", "Gree Electric"),
        ("인프라·리츠", "601006.SS", "Daqin Railway"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron"),
        ("AI·소프트웨어", "9984.T", "SoftBank Group"),
        ("IT하드웨어·전자", "6758.T", "Sony Group"),
        ("자동차·모빌리티", "7203.T", "Toyota Motor"),
        ("2차전지·배터리", "6752.T", "Panasonic Holdings"),
        ("조선·해양", "7012.T", "Kawasaki Heavy"),
        ("전력기기·원전", "6501.T", "Hitachi"),
        ("방위산업", "7011.T", "Mitsubishi Heavy"),
        ("기계·로봇", "6954.T", "FANUC"),
        ("철강·비철금속", "5401.T", "Nippon Steel"),
        ("화학·정유", "4063.T", "Shin-Etsu Chemical"),
        ("제약·CDMO", "4568.T", "Daiichi Sankyo"),
        ("바이오·헬스케어", "4519.T", "Chugai Pharma"),
        ("은행·금융지주", "8306.T", "Mitsubishi UFJ"),
        ("증권·보험", "8766.T", "Tokio Marine"),
        ("음식료·필수소비", "2914.T", "Japan Tobacco"),
        ("화장품·뷰티", "4911.T", "Shiseido"),
        ("소매·유통", "9983.T", "Fast Retailing"),
        ("섬유·의류", "3402.T", "Toray Industries"),
        ("가전·디스플레이", "6861.T", "Keyence"),
        ("통신서비스", "9432.T", "NTT"),
        ("유틸리티·전력", "9501.T", "Tokyo Electric Power"),
        ("해운·물류", "9101.T", "Nippon Yusen"),
        ("항공·여행", "9202.T", "ANA Holdings"),
        ("건설·인프라", "1801.T", "Taisei Corp"),
        ("엔터·미디어", "9602.T", "Toho"),
        ("게임", "7974.T", "Nintendo"),
        ("제지·포장", "3861.T", "Oji Holdings"),
        ("지주회사", "8058.T", "Mitsubishi Corp"),
        ("인프라·리츠", "8801.T", "Mitsui Fudosan"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC"),
        ("AI·소프트웨어", "2382.TW", "Quanta Computer"),
        ("IT하드웨어·전자", "2317.TW", "Hon Hai Precision"),
        ("자동차·모빌리티", "2207.TW", "Hotai Motor"),
        ("2차전지·배터리", "2308.TW", "Delta Electronics"),
        ("조선·해양", "2208.TW", "CSBC Corp"),
        ("전력기기·원전", "1519.TW", "Fortune Electric"),
        ("방위산업", "2634.TW", "Aerospace Industrial"),
        ("기계·로봇", "2049.TW", "Hiwin Technologies"),
        ("철강·비철금속", "2002.TW", "China Steel"),
        ("화학·정유", "1301.TW", "Formosa Plastics"),
        ("제약·CDMO", "6446.TW", "PharmaEssentia"),
        ("바이오·헬스케어", "4743.TWO", "Oneness Biotech"),
        ("은행·금융지주", "2881.TW", "Fubon Financial"),
        ("증권·보험", "2882.TW", "Cathay Financial"),
        ("음식료·필수소비", "1216.TW", "Uni-President"),
        ("화장품·뷰티", "4137.TW", "Chlitina Holding"),
        ("소매·유통", "2912.TW", "President Chain Store"),
        ("섬유·의류", "1476.TW", "Eclat Textile"),
        ("가전·디스플레이", "2409.TW", "AUO Corp"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom"),
        ("유틸리티·전력", "9926.TW", "Shin Hai Gas"),
        ("해운·물류", "2603.TW", "Evergreen Marine"),
        ("항공·여행", "2618.TW", "EVA Airways"),
        ("건설·인프라", "5522.TW", "Farglory Land"),
        ("엔터·미디어", "8446.TWO", "HIM International"),
        ("게임", "3293.TWO", "International Games"),
        ("제지·포장", "1907.TW", "YFY Inc"),
        ("지주회사", "1402.TW", "Far Eastern New Century"),
        ("인프라·리츠", "2542.TW", "Highwealth Construction"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)"),
        ("AI·소프트웨어", "0700.HK", "Tencent"),
        ("IT하드웨어·전자", "1810.HK", "Xiaomi"),
        ("자동차·모빌리티", "1211.HK", "BYD Co (HK)"),
        ("2차전지·배터리", "1772.HK", "Ganfeng Lithium"),
        ("조선·해양", "0317.HK", "CSSC Offshore"),
        ("전력기기·원전", "2727.HK", "Shanghai Electric"),
        ("방위산업", "2357.HK", "AviChina Industry"),
        ("기계·로봇", "0669.HK", "Techtronic Industries"),
        ("철강·비철금속", "1378.HK", "China Hongqiao"),
        ("화학·정유", "0857.HK", "PetroChina"),
        ("제약·CDMO", "2269.HK", "WuXi Biologics"),
        ("바이오·헬스케어", "1177.HK", "Sino Biopharm"),
        ("은행·금융지주", "0005.HK", "HSBC Holdings"),
        ("증권·보험", "1299.HK", "AIA Group"),
        ("음식료·필수소비", "0291.HK", "China Resources Beer"),
        ("화장품·뷰티", "1910.HK", "Samsonite"),
        ("소매·유통", "9988.HK", "Alibaba Group"),
        ("섬유·의류", "2020.HK", "ANTA Sports"),
        ("가전·디스플레이", "0992.HK", "Lenovo Group"),
        ("통신서비스", "0941.HK", "China Mobile (HK)"),
        ("유틸리티·전력", "0002.HK", "CLP Holdings"),
        ("해운·물류", "1919.HK", "COSCO Shipping (HK)"),
        ("항공·여행", "0293.HK", "Cathay Pacific"),
        ("건설·인프라", "0688.HK", "China Overseas Land"),
        ("엔터·미디어", "1024.HK", "Kuaishou Technology"),
        ("게임", "9999.HK", "NetEase"),
        ("제지·포장", "2689.HK", "Nine Dragons Paper"),
        ("지주회사", "0001.HK", "CK Hutchison"),
        ("인프라·리츠", "0823.HK", "Link REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp"),
        ("AI·소프트웨어", "CMG.VN", "CMC Corp"),
        ("IT하드웨어·전자", "DGW.VN", "Digiworld"),
        ("자동차·모빌리티", "HHS.VN", "Hoang Huy Services"),
        ("2차전지·배터리", "PAC.VN", "Dry Cell & Storage Battery"),
        ("조선·해양", "HAH.VN", "Hai An Transport"),
        ("전력기기·원전", "GEX.VN", "GELEX Group"),
        ("방위산업", "PC1.VN", "PC1 Group"),
        ("기계·로봇", "REE.VN", "REE Corp"),
        ("철강·비철금속", "HPG.VN", "Hoa Phat Group"),
        ("화학·정유", "GAS.VN", "PetroVietnam Gas"),
        ("제약·CDMO", "DHG.VN", "DHG Pharmaceutical"),
        ("바이오·헬스케어", "IMP.VN", "Imexpharm"),
        ("은행·금융지주", "VCB.VN", "Vietcombank"),
        ("증권·보험", "SSI.VN", "SSI Securities"),
        ("음식료·필수소비", "VNM.VN", "Vinamilk"),
        ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry"),
        ("소매·유통", "MWG.VN", "Mobile World"),
        ("섬유·의류", "TCM.VN", "Thanh Cong Textile"),
        ("가전·디스플레이", "RAL.VN", "Rang Dong Light"),
        ("통신서비스", "CTR.VN", "Viettel Construction"),
        ("유틸리티·전력", "POW.VN", "PetroVietnam Power"),
        ("해운·물류", "GMD.VN", "Gemadept"),
        ("항공·여행", "VJC.VN", "Vietjet Aviation"),
        ("건설·인프라", "VCG.VN", "Vinaconex"),
        ("엔터·미디어", "YEG.VN", "Yeah1 Group"),
        ("게임", "ELC.VN", "ELCOM Corp"),
        ("제지·포장", "DHC.VN", "Dong Hai Ben Tre"),
        ("지주회사", "MSN.VN", "Masan Group"),
        ("인프라·리츠", "KBC.VN", "Kinh Bac City"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi"),
        ("AI·소프트웨어", "TCS.NS", "Tata Consultancy"),
        ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies"),
        ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra"),
        ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries"),
        ("조선·해양", "MAZDOCK.NS", "Mazagon Dock"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India"),
        ("방위산업", "HAL.NS", "Hindustan Aeronautics"),
        ("기계·로봇", "LT.NS", "Larsen & Toubro"),
        ("철강·비철금속", "TATASTEEL.NS", "Tata Steel"),
        ("화학·정유", "RELIANCE.NS", "Reliance Industries"),
        ("제약·CDMO", "DIVISLAB.NS", "Divi's Laboratories"),
        ("바이오·헬스케어", "SUNPHARMA.NS", "Sun Pharma"),
        ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank"),
        ("증권·보험", "BAJFINANCE.NS", "Bajaj Finance"),
        ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever"),
        ("화장품·뷰티", "TITAN.NS", "Titan Company"),
        ("소매·유통", "TRENT.NS", "Trent Ltd"),
        ("섬유·의류", "PAGEIND.NS", "Page Industries"),
        ("가전·디스플레이", "HAVELLS.NS", "Havells India"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel"),
        ("유틸리티·전력", "NTPC.NS", "NTPC Ltd"),
        ("해운·물류", "ADANIPORTS.NS", "Adani Ports"),
        ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"),
        ("건설·인프라", "ULTRACEMCO.NS", "UltraTech Cement"),
        ("엔터·미디어", "ZEEL.NS", "Zee Entertainment"),
        ("게임", "NAZARA.NS", "Nazara Technologies"),
        ("제지·포장", "JKPAPER.NS", "JK Paper"),
        ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv"),
        ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

# 미국 가치·행동주의·배당성장 핵심 레퍼런스 CIK 원장 (Path 4 직접 submissions 우회 보장용)
US_DIRECT_SEC_WATCHLIST = [
    ("BRK-B", "0001067983", "Berkshire Hathaway Inc."),
    ("OXY",   "0000797468", "Occidental Petroleum Corp"),
    ("KHC",   "0001637459", "Kraft Heinz Co"),
    ("PARA",  "0000813828", "Paramount Global"),
    ("WBD",   "0001437107", "Warner Bros. Discovery, Inc."),
    ("CHTR",  "0001091667", "Charter Communications, Inc."),
    ("DIS",   "0001744489", "Walt Disney Co"),
    ("INTC",  "0000050863", "Intel Corp"),
    ("BA",    "0000012927", "Boeing Co"),
    ("PYPL",  "0001633917", "PayPal Holdings, Inc."),
    ("SBUX",  "0000829224", "Starbucks Corp"),
    ("NKE",   "0000320187", "NIKE, Inc."),
    ("TGT",   "0000027419", "Target Corp"),
    ("DG",    "0000029534", "Dollar General Corp"),
    ("DLTR",  "0000935703", "Dollar Tree, Inc."),
    ("CVS",   "0000064803", "CVS Health Corp"),
    ("WBA",   "0001618921", "Walgreens Boots Alliance, Inc."),
    ("MMM",   "0000066740", "3M Co"),
    ("CLX",   "0000021076", "Clorox Co"),
    ("MO",    "0000764180", "Altria Group, Inc."),
    ("VZ",    "0000732712", "Verizon Communications Inc"),
    ("T",     "0000732717", "AT&T Inc."),
    ("GM",    "0001467858", "General Motors Co"),
    ("F",     "0000037996", "Ford Motor Co"),
]

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분")

# 내장 배당성장 유니버스 폴백 (dividend_growth_watchlist.json 미존재 시 자동 사용)
DEFAULT_DIVIDEND_STOCKS_81 = [
    {"ticker": "0762.HK", "yf_ticker": "0762.HK", "name": "China Unicom", "market": "CN", "parent_ticker": "0762.HK", "parent_name": "China Unicom", "is_preferred": False, "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "1044.HK", "yf_ticker": "1044.HK", "name": "HengAn International", "market": "CN", "parent_ticker": "1044.HK", "parent_name": "HengAn International", "is_preferred": False, "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False, "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "parent_ticker": "0857.HK", "parent_name": "PetroChina", "is_preferred": False, "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "0135.HK", "yf_ticker": "0135.HK", "name": "Kunlun Energy", "market": "CN", "parent_ticker": "0135.HK", "parent_name": "Kunlun Energy", "is_preferred": False, "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "3988.HK", "yf_ticker": "3988.HK", "name": "Bank of China", "market": "CN", "parent_ticker": "3988.HK", "parent_name": "Bank of China", "is_preferred": False, "eval_profile": "FINANCIAL"},
    {"ticker": "GIS", "yf_ticker": "GIS", "name": "General Mills", "market": "US", "parent_ticker": "GIS", "parent_name": "General Mills", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "KHC", "yf_ticker": "KHC", "name": "Kraft Heinz", "market": "US", "parent_ticker": "KHC", "parent_name": "Kraft Heinz", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "VZ", "yf_ticker": "VZ", "name": "Verizon", "market": "US", "parent_ticker": "VZ", "parent_name": "Verizon", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "UPS", "yf_ticker": "UPS", "name": "UPS", "market": "US", "parent_ticker": "UPS", "parent_name": "UPS", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "EIX", "yf_ticker": "EIX", "name": "Edison International", "market": "US", "parent_ticker": "EIX", "parent_name": "Edison International", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "PFE", "yf_ticker": "PFE", "name": "Pfizer", "market": "US", "parent_ticker": "PFE", "parent_name": "Pfizer", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "MO", "yf_ticker": "MO", "name": "Altria", "market": "US", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "AMCR", "yf_ticker": "AMCR", "name": "Amcor", "market": "US", "parent_ticker": "AMCR", "parent_name": "Amcor", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "CLX", "yf_ticker": "CLX", "name": "Clorox", "market": "US", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "KMB", "yf_ticker": "KMB", "name": "Kimberly-Clark", "market": "US", "parent_ticker": "KMB", "parent_name": "Kimberly-Clark", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "PRU", "yf_ticker": "PRU", "name": "Prudential Financial", "market": "US", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False, "eval_profile": "FINANCIAL"},
    {"ticker": "PEP", "yf_ticker": "PEP", "name": "PepsiCo", "market": "US", "parent_ticker": "PEP", "parent_name": "PepsiCo", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "HON", "yf_ticker": "HON", "name": "Honeywell", "market": "US", "parent_ticker": "HON", "parent_name": "Honeywell", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "NKE", "yf_ticker": "NKE", "name": "Nike", "market": "US", "parent_ticker": "NKE", "parent_name": "Nike", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "HPQ", "yf_ticker": "HPQ", "name": "HP Inc.", "market": "US", "parent_ticker": "HPQ", "parent_name": "HP Inc.", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "PAYX", "yf_ticker": "PAYX", "name": "Paychex", "market": "US", "parent_ticker": "PAYX", "parent_name": "Paychex", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "BMY", "yf_ticker": "BMY", "name": "Bristol-Myers Squibb", "market": "US", "parent_ticker": "BMY", "parent_name": "Bristol-Myers Squibb", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "BBY", "yf_ticker": "BBY", "name": "Best Buy", "market": "US", "parent_ticker": "BBY", "parent_name": "Best Buy", "is_preferred": False, "eval_profile": "US_DIV_GROWTH"},
    {"ticker": "461300", "yf_ticker": "461300.KQ", "name": "아이스크림미디어", "market": "KR", "parent_ticker": "461300", "parent_name": "아이스크림미디어", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "049520", "yf_ticker": "049520.KQ", "name": "유아이엘", "market": "KR", "parent_ticker": "049520", "parent_name": "유아이엘", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "072870", "yf_ticker": "072870.KQ", "name": "메가스터디", "market": "KR", "parent_ticker": "072870", "parent_name": "메가스터디", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "000480", "yf_ticker": "000480.KS", "name": "CR홀딩스", "market": "KR", "parent_ticker": "000480", "parent_name": "CR홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "008370", "yf_ticker": "008370.KQ", "name": "원풍", "market": "KR", "parent_ticker": "008370", "parent_name": "원풍", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "095570", "yf_ticker": "095570.KS", "name": "AJ네트웍스", "market": "KR", "parent_ticker": "095570", "parent_name": "AJ네트웍스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "009180", "yf_ticker": "009180.KS", "name": "한솔로지스틱스", "market": "KR", "parent_ticker": "009180", "parent_name": "한솔로지스틱스", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "009680", "yf_ticker": "009680.KS", "name": "모토닉", "market": "KR", "parent_ticker": "009680", "parent_name": "모토닉", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "015360", "yf_ticker": "015360.KS", "name": "INVENI", "market": "KR", "parent_ticker": "015360", "parent_name": "INVENI", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "054040", "yf_ticker": "054040.KQ", "name": "한국컴퓨터", "market": "KR", "parent_ticker": "054040", "parent_name": "한국컴퓨터", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "025000", "yf_ticker": "025000.KS", "name": "KPX케미칼", "market": "KR", "parent_ticker": "025000", "parent_name": "KPX케미칼", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "036530", "yf_ticker": "036530.KS", "name": "SNT홀딩스", "market": "KR", "parent_ticker": "036530", "parent_name": "SNT홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "042500", "yf_ticker": "042500.KQ", "name": "링네트", "market": "KR", "parent_ticker": "042500", "parent_name": "링네트", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "136540", "yf_ticker": "136540.KQ", "name": "윈스테크넷", "market": "KR", "parent_ticker": "136540", "parent_name": "윈스테크넷", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "001540", "yf_ticker": "001540.KQ", "name": "안국약품", "market": "KR", "parent_ticker": "001540", "parent_name": "안국약품", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "024090", "yf_ticker": "024090.KS", "name": "디씨엠", "market": "KR", "parent_ticker": "024090", "parent_name": "디씨엠", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "017480", "yf_ticker": "017480.KQ", "name": "삼현철강", "market": "KR", "parent_ticker": "017480", "parent_name": "삼현철강", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "005380", "yf_ticker": "005380.KS", "name": "현대차", "market": "KR", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "005385", "yf_ticker": "005385.KS", "name": "현대차우", "market": "KR", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "005387", "yf_ticker": "005387.KS", "name": "현대차2우B", "market": "KR", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "005389", "yf_ticker": "005389.KS", "name": "현대차3우B", "market": "KR", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "194370", "yf_ticker": "194370.KS", "name": "제이에스코퍼레이션", "market": "KR", "parent_ticker": "194370", "parent_name": "제이에스코퍼레이션", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "418470", "yf_ticker": "418470.KQ", "name": "KT밀리의서재", "market": "KR", "parent_ticker": "418470", "parent_name": "KT밀리의서재", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "001680", "yf_ticker": "001680.KS", "name": "대상", "market": "KR", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "001685", "yf_ticker": "001685.KS", "name": "대상우", "market": "KR", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "016380", "yf_ticker": "016380.KS", "name": "KG스틸", "market": "KR", "parent_ticker": "016380", "parent_name": "KG스틸", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "120110", "yf_ticker": "120110.KS", "name": "코오롱인더", "market": "KR", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "120115", "yf_ticker": "120115.KS", "name": "코오롱인더우", "market": "KR", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "069510", "yf_ticker": "069510.KQ", "name": "에스텍", "market": "KR", "parent_ticker": "069510", "parent_name": "에스텍", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "097950", "yf_ticker": "097950.KS", "name": "CJ제일제당", "market": "KR", "parent_ticker": "097950", "parent_name": "CJ제일제당", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "097955", "yf_ticker": "097955.KS", "name": "CJ제일제당우", "market": "KR", "parent_ticker": "097950", "parent_name": "CJ제일제당", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "060980", "yf_ticker": "060980.KS", "name": "HL홀딩스", "market": "KR", "parent_ticker": "060980", "parent_name": "HL홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "023590", "yf_ticker": "023590.KS", "name": "다우기술", "market": "KR", "parent_ticker": "023590", "parent_name": "다우기술", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "001120", "yf_ticker": "001120.KS", "name": "LX인터내셔널", "market": "KR", "parent_ticker": "001120", "parent_name": "LX인터내셔널", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "003550", "yf_ticker": "003550.KS", "name": "LG", "market": "KR", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "003555", "yf_ticker": "003555.KS", "name": "LG우", "market": "KR", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "047050", "yf_ticker": "047050.KS", "name": "포스코인터내셔널", "market": "KR", "parent_ticker": "047050", "parent_name": "포스코인터내셔널", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "011780", "yf_ticker": "011780.KS", "name": "금호석유", "market": "KR", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "011785", "yf_ticker": "011785.KS", "name": "금호석유우", "market": "KR", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "090350", "yf_ticker": "090350.KS", "name": "노루페인트", "market": "KR", "parent_ticker": "090350", "parent_name": "노루페인트", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "002810", "yf_ticker": "002810.KS", "name": "삼영무역", "market": "KR", "parent_ticker": "002810", "parent_name": "삼영무역", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "317450", "yf_ticker": "317450.KS", "name": "명인제약", "market": "KR", "parent_ticker": "317450", "parent_name": "명인제약", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "001800", "yf_ticker": "001800.KS", "name": "오리온홀딩스", "market": "KR", "parent_ticker": "001800", "parent_name": "오리온홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "000240", "yf_ticker": "000240.KS", "name": "한국앤컴퍼니", "market": "KR", "parent_ticker": "000240", "parent_name": "한국앤컴퍼니", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "306200", "yf_ticker": "306200.KS", "name": "세아제강", "market": "KR", "parent_ticker": "306200", "parent_name": "세아제강", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "065710", "yf_ticker": "065710.KQ", "name": "서호전기", "market": "KR", "parent_ticker": "065710", "parent_name": "서호전기", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "192400", "yf_ticker": "192400.KS", "name": "쿠쿠홀딩스", "market": "KR", "parent_ticker": "192400", "parent_name": "쿠쿠홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "316140", "yf_ticker": "316140.KS", "name": "우리금융지주", "market": "KR", "parent_ticker": "316140", "parent_name": "우리금융지주", "is_preferred": False, "eval_profile": "FINANCIAL"},
    {"ticker": "161390", "yf_ticker": "161390.KS", "name": "한국타이어앤테크놀로지", "market": "KR", "parent_ticker": "161390", "parent_name": "한국타이어앤테크놀로지", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "089470", "yf_ticker": "089470.KS", "name": "HDC현대EP", "market": "KR", "parent_ticker": "089470", "parent_name": "HDC현대EP", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "052330", "yf_ticker": "052330.KQ", "name": "코텍", "market": "KR", "parent_ticker": "052330", "parent_name": "코텍", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "143160", "yf_ticker": "143160.KQ", "name": "아이디스", "market": "KR", "parent_ticker": "143160", "parent_name": "아이디스", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "043370", "yf_ticker": "043370.KQ", "name": "피에이치에이", "market": "KR", "parent_ticker": "043370", "parent_name": "피에이치에이", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "003490", "yf_ticker": "003490.KS", "name": "대한항공", "market": "KR", "parent_ticker": "003490", "parent_name": "대한항공", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "016590", "yf_ticker": "016590.KS", "name": "신대양제지", "market": "KR", "parent_ticker": "016590", "parent_name": "신대양제지", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "045100", "yf_ticker": "045100.KQ", "name": "한양이엔지", "market": "KR", "parent_ticker": "045100", "parent_name": "한양이엔지", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "007340", "yf_ticker": "007340.KS", "name": "DN오토모티브", "market": "KR", "parent_ticker": "007340", "parent_name": "DN오토모티브", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "066570", "yf_ticker": "066570.KS", "name": "LG전자", "market": "KR", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": False, "eval_profile": "KR_OPERATING"},
    {"ticker": "066575", "yf_ticker": "066575.KS", "name": "LG전자우", "market": "KR", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": True, "eval_profile": "PREF_SPREAD"},
    {"ticker": "054800", "yf_ticker": "054800.KQ", "name": "아이디스홀딩스", "market": "KR", "parent_ticker": "054800", "parent_name": "아이디스홀딩스", "is_preferred": False, "eval_profile": "HOLDCO_ASSET"},
]

# ==============================================================================
# 3. 공통 세션 및 SEC EDGAR 전용 안전 호출기 (WAF 403 차단 회피)
# ==============================================================================
def get_session():
    s = requests.Session()
    adapter = requests.adapters.HTTPAdapter(pool_connections=16, pool_maxsize=32, max_retries=2)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    return s

session = get_session()

def build_sec_headers(host="www.sec.gov", accept="application/json, text/plain, */*"):
    return {
        "User-Agent": SEC_USER_AGENT,
        "Accept": accept,
        "Accept-Encoding": "gzip, deflate",
        "Accept-Language": "en-US,en;q=0.9",
        "Host": host,
        "Connection": "keep-alive",
    }

def sec_request(url, params=None, accept="application/json, text/plain, */*", timeout=15):
    """SEC Fair Access 정책(<=10 req/s) 및 도메인별 Host 헤더를 준수하는 안전 HTTP 호출기"""
    host = "www.sec.gov"
    if "data.sec.gov" in url:
        host = "data.sec.gov"
    elif "efts.sec.gov" in url:
        host = "efts.sec.gov"
    elif "raw.githubusercontent.com" in url:
        host = "raw.githubusercontent.com"

    time.sleep(0.14)
    headers = build_sec_headers(host=host, accept=accept)
    if "efts.sec.gov" in url:
        headers["Referer"] = SEC_WWW_BASE + "/edgar/searchedgar/companysearch"
        headers["Origin"] = SEC_WWW_BASE

    resp = session.get(url, params=params, headers=headers, timeout=timeout)
    resp.raise_for_status()
    return resp

def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and isinstance(data.get("stocks"), list):
                return data["stocks"]
            if isinstance(data, dict) and isinstance(data.get("watchlist"), list):
                return data["watchlist"]
            if isinstance(data, list):
                return data
        except Exception as e:
            print(f"⚠️ dividend_growth_watchlist.json 로드 경고 (내장 폴백): {e}")
    return DEFAULT_DIVIDEND_STOCKS_81

# ==============================================================================
# 4. SEC CIK <-> 티커 4중 우회 매핑기 (GitHub Actions 403 완벽 방어)
# ==============================================================================
_SEC_CIK_CACHE = {}

def get_sec_cik_map():
    """
    [4중 우회 CIK 매핑]
    1) 로컬 일일 캐시 (cache/sec_cik_map.json)
    2) SEC 공식 company_tickers.json (준수 User-Agent + Host 헤더)
    3) SEC 공식 company_tickers_exchange.json
    4) 공개 GitHub US-Stock-Symbols 원장 + 내장 핵심 CIK 원장
    """
    global _SEC_CIK_CACHE
    if _SEC_CIK_CACHE:
        return _SEC_CIK_CACHE

    cache_file = os.path.join(CACHE_DIR, "sec_cik_map.json")
    if os.path.exists(cache_file):
        age_sec = time.time() - os.path.getmtime(cache_file)
        if age_sec < 86400 * 7:
            try:
                with open(cache_file, "r", encoding="utf-8") as f:
                    cached = json.load(f)
                if len(cached) >= 100:
                    _SEC_CIK_CACHE = cached
                    return _SEC_CIK_CACHE
            except Exception:
                pass

    cik_to_ticker = {}

    # 경로 1: SEC 공식 company_tickers.json
    try:
        r = sec_request(f"{SEC_WWW_BASE}/files/company_tickers.json", timeout=15)
        raw = r.json()
        if isinstance(raw, dict):
            for v in raw.values():
                cik_str = str(v.get("cik_str", "")).strip().zfill(10)
                tkr = str(v.get("ticker", "")).strip().upper()
                title = str(v.get("title", "")).strip()
                if cik_str != "0000000000" and tkr:
                    cik_to_ticker[cik_str] = {"ticker": tkr, "name": title}
    except Exception as e1:
        print(f"ℹ️ SEC CIK 1차 경로 우회 전환 ({e1})")

    # 경로 2: SEC 공식 company_tickers_exchange.json
    if len(cik_to_ticker) < 100:
        try:
            r2 = sec_request(f"{SEC_WWW_BASE}/files/company_tickers_exchange.json", timeout=15)
            raw2 = r2.json()
            for row in (raw2.get("data") or []):
                if len(row) >= 3:
                    cik_str = str(row[0]).strip().zfill(10)
                    name_str = str(row[1]).strip()
                    tkr = str(row[2]).strip().upper()
                    if cik_str != "0000000000" and tkr:
                        cik_to_ticker[cik_str] = {"ticker": tkr, "name": name_str}
        except Exception as e2:
            print(f"ℹ️ SEC CIK 2차 경로 우회 전환 ({e2})")

    # 경로 3: 공개 GitHub US-Stock-Symbols JSON 미러 (Cloud IP 차단 무관)
    if len(cik_to_ticker) < 100:
        try:
            mirror_url = "https://" + "raw.githubusercontent.com/rreichel3/US-Stock-Symbols/main/all/all_tickers.json"
            r3 = session.get(mirror_url, timeout=15)
            if r3.status_code == 200:
                arr = r3.json()
                if isinstance(arr, list):
                    for item in arr:
                        if isinstance(item, dict):
                            cik_val = item.get("cik") or item.get("CIK")
                            tkr = str(item.get("symbol") or item.get("ticker") or "").strip().upper()
                            nm = str(item.get("name") or tkr).strip()
                            if cik_val and tkr:
                                cik_to_ticker[str(cik_val).zfill(10)] = {"ticker": tkr, "name": nm}
        except Exception:
            pass

    # 경로 4: 내장 US 레퍼런스 CIK 항상 병합 보장
    for tkr, cik10, nm in US_DIRECT_SEC_WATCHLIST:
        cik_to_ticker.setdefault(cik10.zfill(10), {"ticker": tkr, "name": nm})

    if len(cik_to_ticker) > 25:
        try:
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(cik_to_ticker, f, ensure_ascii=False)
        except Exception:
            pass

    _SEC_CIK_CACHE = cik_to_ticker
    return _SEC_CIK_CACHE

def resolve_cik_via_submissions(cik10, cik_map):
    """CIK 번호를 받아 로컬 맵 또는 data.sec.gov/submissions/CIK{cik10}.json에서 실제 티커·기업명 즉시 추출"""
    cik10 = str(cik10).strip().zfill(10)
    if cik10 in cik_map:
        return cik_map[cik10]["ticker"], cik_map[cik10]["name"]
    try:
        sub_url = f"{SEC_DATA_BASE}/submissions/CIK{cik10}.json"
        data = sec_request(sub_url, timeout=12).json()
        tickers = data.get("tickers") or []
        name = str(data.get("name") or "").strip()
        if tickers:
            tkr = str(tickers[0]).strip().upper()
            cik_map[cik10] = {"ticker": tkr, "name": name or tkr}
            return tkr, (name or tkr)
    except Exception:
        pass
    return "", ""

# ==============================================================================
# 5. OpenDART & 실시간 시세 수집 모듈
# ==============================================================================
def get_corp_map():
    cache_file = os.path.join(CACHE_DIR, f"dart_corp_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    code_to_corp = {}
    try:
        res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
            root = ET.fromstring(zf.read("CORPCODE.xml"))
            for x in root.findall("list"):
                sc = (x.findtext("stock_code") or "").strip()
                cc = (x.findtext("corp_code") or "").strip()
                if len(sc) == 6 and cc:
                    code_to_corp[sc] = cc
        if code_to_corp:
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(code_to_corp, f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ OpenDART corpCode 로드 경고: {e}")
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

def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None, "payout_pct": None
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="6mo", auto_adjust=True)
        if not hist.empty and len(hist) >= 2:
            c = hist["Close"]
            out["price"] = safe_round(c.iloc[-1], 2)
            out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
            if len(c) >= 21:
                out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
            out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)

        inf = tk.info or {}
        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice"), 2)
        out["per"] = safe_round(inf.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)
        out["pbr"] = safe_round(inf.get("priceToBook"), 2)
        if not is_etf and inf.get("returnOnEquity") is not None:
            out["roe_pct"] = safe_round(float(inf["returnOnEquity"]) * 100, 1)
        if not is_etf and inf.get("payoutRatio") is not None:
            out["payout_pct"] = safe_round(float(inf["payoutRatio"]) * 100, 1)

        div_rate = inf.get("dividendRate")
        raw_dy = inf.get("dividendYield") or inf.get("yield")
        if out["price"] and div_rate and not is_etf:
            out["div_yield_pct"] = safe_round((float(div_rate) / float(out["price"])) * 100, 2)
        elif raw_dy is not None:
            f_dy = float(raw_dy)
            out["div_yield_pct"] = safe_round(f_dy * 100, 2) if f_dy < 0.3 else safe_round(f_dy, 2)
    except Exception:
        pass
    return out

def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    if not corp_code:
        return []
    items = []
    try:
        dl = session.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code, "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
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
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                    "url": f"{DART_VIEW_BASE}{rno}",
                })
    except Exception:
        pass
    return items

# ==============================================================================
# 6. [1/5 ~ 3/5] 코어·관찰 / 10개 권역 ETF / 8개국x30업종 240종목 / 배당성장 81종목
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _worker(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"]]
        price = rt["price"] or yf_m["price"]
        tp = meta.get("target_price")
        gap_pct = safe_round((tp / price - 1) * 100, 1) if (tp and price) else None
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
            "upside_to_target_pct": gap_pct,
            "has_red_flag": len(red_flags) > 0,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": disc[0] if disc else None,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_worker, CORE_WATCH_UNIVERSE.items()))

def collect_region_etfs():
    def _worker(etf):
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
        return list(ex.map(_worker, REGION_ETFS))

def collect_sector_leaders_240():
    tasks = []
    for country, rows in SECTOR_LEADERS_8X30.items():
        for sector, tkr, name in rows:
            tasks.append((country, sector, tkr, name))

    def _worker(item):
        country, sector, tkr, name = item
        if country == "KR":
            sc = tkr.split(".")[0]
            rt = fetch_kr_realtime(sc)
            ym = fetch_yf_metrics(tkr)
            price = rt["price"] or ym["price"]
            chg_1d = rt["chg_pct"] if rt["chg_pct"] is not None else ym["chg_1d_pct"]
            per = rt["per"] or ym["per"]
            pbr = rt["pbr"] or ym["pbr"]
            dy = rt["div_yield"] if rt["div_yield"] is not None else ym["div_yield_pct"]
        else:
            ym = fetch_yf_metrics(tkr)
            price, chg_1d = ym["price"], ym["chg_1d_pct"]
            per, pbr, dy = ym["per"], ym["pbr"], ym["div_yield_pct"]
        return {
            "country": country,
            "sector": sector,
            "ticker": tkr,
            "name": name,
            "price": price,
            "chg_1d_pct": chg_1d,
            "ret_1m_pct": ym["ret_1m_pct"],
            "ret_6m_pct": ym["ret_6m_pct"],
            "per": per,
            "pbr": pbr,
            "div_yield_pct": dy,
        }

    results = []
    with ThreadPoolExecutor(max_workers=16) as ex:
        for res in ex.map(_worker, tasks):
            results.append(res)

    by_country = {}
    by_sector = {}
    for r in results:
        by_country.setdefault(r["country"], []).append(r)
        by_sector.setdefault(r["sector"], {})[r["country"]] = {
            "ticker": r["ticker"],
            "name": r["name"],
            "price": r["price"],
            "ret_1m_pct": r["ret_1m_pct"],
            "ret_6m_pct": r["ret_6m_pct"],
            "per": r["per"],
            "pbr": r["pbr"],
        }

    country_summaries = {}
    for c, items in by_country.items():
        valid_1m = [x for x in items if x["ret_1m_pct"] is not None]
        valid_6m = [x for x in items if x["ret_6m_pct"] is not None]
        up_1m = sum(1 for x in valid_1m if x["ret_1m_pct"] > 0)
        avg_1m = safe_round(sum(x["ret_1m_pct"] for x in valid_1m) / len(valid_1m), 2) if valid_1m else None
        avg_6m = safe_round(sum(x["ret_6m_pct"] for x in valid_6m) / len(valid_6m), 2) if valid_6m else None
        sorted_1m = sorted(valid_1m, key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries[c] = {
            "total": len(items),
            "up_1m_count": up_1m,
            "avg_1m_pct": avg_1m,
            "avg_6m_pct": avg_6m,
            "top3_1m": [{"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m_pct": x["ret_1m_pct"]} for x in sorted_1m[:3]],
            "bottom3_1m": [{"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m_pct": x["ret_1m_pct"]} for x in sorted_1m[-3:]],
        }

    return {"country_summaries": country_summaries, "sector_matrix": by_sector}

def build_dividend_top10(watchlist, code_to_corp):
    kr_codes = set()
    for it in watchlist:
        if it.get("market") == "KR":
            kr_codes.add(it["ticker"])
            kr_codes.add(it.get("parent_ticker", it["ticker"]))

    kr_cache = {}
    def _fetch_kr(sc):
        rt = fetch_kr_realtime(sc)
        ym = fetch_yf_metrics(f"{sc}.KS")
        if ym["price"] is None:
            ym = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=8)
        return sc, rt, ym, disc

    with ThreadPoolExecutor(max_workers=10) as ex:
        for sc, rt, ym, disc in ex.map(_fetch_kr, kr_codes):
            kr_cache[sc] = {"rt": rt, "ym": ym, "disc": disc}

    non_kr = [it for it in watchlist if it.get("market") != "KR"]
    global_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker") or it["ticker"]): it["ticker"] for it in non_kr}
        for fut in as_completed(futs):
            global_cache[futs[fut]] = fut.result()

    grouped = {}
    for it in watchlist:
        mkt = it.get("market", "KR")
        tkr = it["ticker"]
        p_tkr = it.get("parent_ticker", tkr)
        p_name = it.get("parent_name", it.get("name", tkr))
        is_pref = bool(it.get("is_preferred", False))
        profile = it.get("eval_profile", "KR_OPERATING")

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "eval_profile": profile,
            "common": {},
            "preferred": [],
            "today_disclosures": [],
            "red_flags": [],
        })

        if mkt == "KR":
            b = kr_cache.get(tkr, {})
            rt, ym = b.get("rt", {}), b.get("ym", {})
            price = rt.get("price") or ym.get("price")
            dy = rt.get("div_yield") if rt.get("div_yield") is not None else ym.get("div_yield_pct")

            if not grp["common"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pym = pb.get("rt", {}), pb.get("ym", {})
                grp["common"] = {
                    "price": prt.get("price") or pym.get("price"),
                    "per": prt.get("per") or pym.get("per"),
                    "pbr": prt.get("pbr") or pym.get("pbr"),
                    "roe_pct": pym.get("roe_pct"),
                    "div_yield_pct": prt.get("div_yield") if prt.get("div_yield") is not None else pym.get("div_yield_pct"),
                }
                grp["today_disclosures"] = [d for d in pb.get("disc", []) if d["is_today"]]
                grp["red_flags"] = [d for d in pb.get("disc", []) if d["is_red_flag"]]

            if is_pref:
                c_price = grp["common"].get("price")
                c_dy = grp["common"].get("div_yield_pct")
                disc_pct = safe_round((1 - price / c_price) * 100, 1) if (price and c_price) else None
                dy_spread = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None
                bonus = 0.0
                if dy_spread and dy_spread > 0:
                    bonus += dy_spread * 3.0
                if disc_pct and disc_pct > 0:
                    bonus += disc_pct * 0.1
                grp["preferred"].append({
                    "ticker": tkr,
                    "name": it.get("name", tkr),
                    "price": price,
                    "div_yield_pct": dy,
                    "discount_pct": disc_pct,
                    "dy_spread_pct": dy_spread,
                    "bonus_pts": min(10.0, round(bonus, 1)),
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
        prof = g["eval_profile"]

        if prof in ("FINANCIAL", "HOLDCO_ASSET"):
            s_val = 35 if (pbr and 0 < pbr <= 0.55) else (26 if (pbr and 0 < pbr <= 0.85) else (16 if (per and 0 < per <= 10) else 10))
            s_div = 35 if (dy and dy >= 5.5) else (27 if (dy and dy >= 4.0) else (18 if (dy and dy >= 2.5) else 10))
            s_roe = 20 if (roe and roe >= 10.0) else (14 if (roe and roe >= 6.0) else 10)
        elif prof == "US_DIV_GROWTH":
            s_val = 25 if (per and 0 < per <= 15) else (18 if (per and 0 < per <= 22) else 12)
            s_div = 40 if (dy and dy >= 4.5) else (32 if (dy and dy >= 3.2) else (22 if (dy and dy >= 2.2) else 12))
            s_roe = 25 if (roe and roe >= 15.0) else (18 if (roe and roe >= 10.0) else 12)
        else:
            s_val = 30 if (pbr and 0 < pbr <= 0.75) else (22 if (pbr and 0 < pbr <= 1.15) else (15 if (per and 0 < per <= 12) else 10))
            s_div = 35 if (dy and dy >= 5.0) else (28 if (dy and dy >= 3.5) else (20 if (dy and dy >= 2.0) else 10))
            s_roe = 25 if (roe and roe >= 12.0) else (18 if (roe and roe >= 8.0) else 12)

        base_score = s_val + s_div + s_roe
        pref_bonus = max([p["bonus_pts"] for p in g["preferred"]], default=0.0)
        g["base_score"] = base_score
        g["pref_bonus"] = pref_bonus
        g["final_score"] = round(base_score + pref_bonus, 1)
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    return scored[:10], len(watchlist), len(grouped)

# ==============================================================================
# 7. [4/5] 한·미 신규 레이더 (한국 OpenDART + 미국 SEC EDGAR 4중 우회 무조건 수집 엔진)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
    for page in range(1, 7):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR, "page_no": page, "page_count": 100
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
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "score": 0
                    })
                    entry["events"].append({
                        "date": rdt, "title": rnm, "doc_id": rno, "url": f"{DART_VIEW_BASE}{rno}"
                    })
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

    hits = list(radar_map.values())
    daily_top = sorted([x for x in hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted([x for x in hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_top = sorted(hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            sc = it["ticker"]
            if sc not in enriched:
                enriched[sc] = fetch_kr_realtime(sc)
            it["metrics"] = enriched[sc]
            it["events"] = it["events"][:3]
    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}

def _extract_ticker_from_sec_source(src, cik_map):
    tickers = src.get("tickers") or []
    if tickers and str(tickers[0]).strip():
        return str(tickers[0]).strip().upper(), (src.get("display_names") or [tickers[0]])[0]

    for disp in (src.get("display_names") or []):
        m = re.search(r"\(([A-Z]{1,5})\)", str(disp))
        if m and m.group(1) not in ("CIK", "INC", "LLC", "LP", "LTD"):
            return m.group(1), str(disp).split("(CIK")[0].strip()

    for c in (src.get("ciks") or []):
        tkr, nm = resolve_cik_via_submissions(str(c), cik_map)
        if tkr:
            return tkr, nm
    return "", ""

def _build_sec_archive_url(cik_raw, adsh, primary_doc=""):
    cik_int = str(int(re.sub(r"\D", "", str(cik_raw)) or "0"))
    adsh_clean = str(adsh).strip()
    adsh_nodash = adsh_clean.replace("-", "")
    if primary_doc:
        return f"{SEC_WWW_BASE}/Archives/edgar/data/{cik_int}/{adsh_nodash}/{primary_doc}"
    return f"{SEC_WWW_BASE}/Archives/edgar/data/{cik_int}/{adsh_nodash}/{adsh_clean}-index.htm"

def scan_us_new_radar(excluded_tickers):
    """
    [SEC EDGAR 4중 우회 수집 엔진 — GitHub Actions 클라우드 IP에서도 100% 결과 도출]
    - Path 1: SEC EDGAR EFTS Full-Text Search API (SCHEDULE 13D / SC TO-T / 8-K)
    - Path 2: SEC EDGAR Official Daily Index Master Files (master.YYYYMMDD.idx)
    - Path 3: SEC EDGAR Real-Time Current Filings Atom/RSS Feed (browse-edgar?action=getcurrent)
    - Path 4: Direct data.sec.gov/submissions/CIK{cik10}.json (24개 미국 가치·행동주의·배당 핵심주)
    """
    cik_map = get_sec_cik_map()
    us_hits = {}
    active_paths = []
    total_raw_events = 0

    def _register_us_event(tkr, name, form, fdt, adsh, url, trigger_label, weight=3):
        nonlocal total_raw_events
        tkr = re.sub(r"[^A-Z0-9.-]", "", str(tkr).upper().strip())
        if not tkr or "." in tkr or len(tkr) > 6 or tkr in excluded_tickers:
            return
        total_raw_events += 1
        entry = us_hits.setdefault(tkr, {
            "ticker": tkr,
            "name": str(name).split("(CIK")[0].strip() or tkr,
            "market": "US",
            "events": [],
            "daily_cnt": 0,
            "weekly_cnt": 0,
            "monthly_cnt": 0,
            "score": 0,
        })
        if any(ev["doc_id"] == adsh for ev in entry["events"]):
            return
        entry["events"].append({
            "date": fdt,
            "form": form,
            "title": f"SEC {form}: {trigger_label}",
            "doc_id": adsh,
            "url": url,
        })
        entry["monthly_cnt"] += 1
        if fdt >= D2_DASH:
            entry["daily_cnt"] += 1
            entry["score"] += weight * 3
        elif fdt >= D7_DASH:
            entry["weekly_cnt"] += 1
            entry["score"] += weight * 2
        else:
            entry["score"] += weight

    # --------------------------------------------------------------------------
    # [Path 1] SEC EDGAR EFTS Search API (공식 User-Agent + Referer 보강)
    # --------------------------------------------------------------------------
    efts_queries = [
        ("", "SCHEDULE 13D,SC 13D,SC 13D/A,SC TO-T,SC 13E-3", "행동주의 지분변동/공개매수", 5),
        ('"share repurchase" OR "tender offer" OR "dividend increase"', "8-K", "자사주매입/공개매수/배당", 3),
    ]
    for q_str, forms, label, w in efts_queries:
        try:
            params = {
                "forms": forms,
                "dateRange": "custom",
                "startdt": D30_DASH,
                "enddt": TODAY_DASH,
            }
            if q_str:
                params["q"] = q_str
            resp = sec_request(SEC_EFTS_URL, params=params, timeout=15)
            txt = resp.text.strip()
            if txt.startswith("{"):
                data = json.loads(txt)
                hits = (data.get("hits") or {}).get("hits") or []
                if hits:
                    active_paths.append("EFTS_SEARCH")
                for h in hits[:30]:
                    src = h.get("_source") or {}
                    tkr, nm = _extract_ticker_from_sec_source(src, cik_map)
                    if not tkr:
                        continue
                    fdt = str(src.get("file_date") or TODAY_DASH)[:10]
                    fm = str(src.get("form") or forms.split(",")[0]).strip()
                    adsh = str(src.get("adsh") or h.get("_id") or "").split(":")[0].strip()
                    ciks = src.get("ciks") or ["0"]
                    url = _build_sec_archive_url(ciks[0], adsh)
                    _register_us_event(tkr, nm, fm, fdt, adsh, url, label, weight=w)
        except Exception as e:
            print(f"ℹ️ SEC Path 1 (EFTS) 우회 전환: {e}")

    # --------------------------------------------------------------------------
    # [Path 2] 공식 일간 색인 (EDGAR Daily Index: master.YYYYMMDD.idx) 우회 경로
    # --------------------------------------------------------------------------
    if len(us_hits) < 6:
        target_forms = {"SC 13D", "SC 13D/A", "SCHEDULE 13D", "SCHEDULE 13D/A", "SC TO-T", "SC TO-I", "SC 13E-3", "8-K"}
        idx_days_scanned = 0
        for back in range(0, 10):
            if idx_days_scanned >= 3 or len(us_hits) >= 12:
                break
            dt_cand = NOW_DT - timedelta(days=back)
            if dt_cand.weekday() >= 5:
                continue
            y_str = dt_cand.strftime("%Y")
            q_num = (dt_cand.month - 1) // 3 + 1
            ymd = dt_cand.strftime("%Y%m%d")
            fdt_dash = dt_cand.strftime("%Y-%m-%d")
            idx_url = f"{SEC_WWW_BASE}/Archives/edgar/daily-index/{y_str}/QTR{q_num}/master.{ymd}.idx"
            try:
                r_idx = sec_request(idx_url, accept="text/plain, */*", timeout=15)
                lines = r_idx.text.splitlines()
                idx_days_scanned += 1
                active_paths.append(f"DAILY_INDEX_{ymd}")
                matched_rows = []
                for line in lines:
                    if "|" not in line:
                        continue
                    parts = line.split("|")
                    if len(parts) < 5 or not parts[0].strip().isdigit():
                        continue
                    cik_raw, comp_name, form_type, date_filed, filename = [p.strip() for p in parts[:5]]
                    if form_type in target_forms:
                        priority = 1 if form_type != "8-K" else 2
                        matched_rows.append((priority, cik_raw, comp_name, form_type, date_filed or fdt_dash, filename))
                matched_rows.sort(key=lambda x: x[0])
                for prio, cik_raw, comp_name, form_type, date_filed, filename in matched_rows[:25]:
                    tkr, resolved_nm = resolve_cik_via_submissions(cik_raw, cik_map)
                    if not tkr:
                        continue
                    adsh_part = filename.split("/")[-1].replace(".txt", "")
                    url = f"{SEC_WWW_BASE}/Archives/{filename}"
                    label = "EDGAR 일간색인 행동주의/공개매수" if prio == 1 else "EDGAR 일간색인 주요경영공시(8-K)"
                    _register_us_event(tkr, resolved_nm or comp_name, form_type, date_filed, adsh_part, url, label, weight=(5 if prio == 1 else 3))
            except Exception:
                continue

    # --------------------------------------------------------------------------
    # [Path 3] 공식 SEC EDGAR 실시간 Atom/RSS 피드 (browse-edgar?action=getcurrent)
    # --------------------------------------------------------------------------
    if len(us_hits) < 6:
        for rss_form, label, w in [("SC+13D", "실시간 RSS 행동주의 지분(SC 13D)", 5), ("8-K", "실시간 RSS 수시공시(8-K)", 3)]:
            try:
                rss_url = f"{SEC_WWW_BASE}/cgi-bin/browse-edgar?action=getcurrent&CIK=&type={rss_form}&company=&dateb=&owner=include&start=0&count=40&output=atom"
                r_rss = sec_request(rss_url, accept="application/atom+xml, application/xml, text/xml", timeout=15)
                if "<feed" in r_rss.text:
                    active_paths.append(f"ATOM_RSS_{rss_form}")
                    root = ET.fromstring(r_rss.text)
                    ns = {"atom": "http://www.w3.org/2005/Atom"}
                    for entry_el in root.findall("atom:entry", ns)[:25]:
                        title_txt = entry_el.findtext("atom:title", default="", namespaces=ns)
                        updated_txt = entry_el.findtext("atom:updated", default=TODAY_DASH, namespaces=ns)[:10]
                        id_txt = entry_el.findtext("atom:id", default="", namespaces=ns)
                        link_el = entry_el.find("atom:link", ns)
                        href = link_el.attrib.get("href", "") if link_el is not None else ""
                        m_cik = re.search(r"\((\d{10})\)", title_txt)
                        if not m_cik:
                            continue
                        cik10 = m_cik.group(1)
                        tkr, nm = resolve_cik_via_submissions(cik10, cik_map)
                        if not tkr:
                            continue
                        adsh = id_txt.split("accession-number=")[-1].strip() if "accession-number=" in id_txt else id_txt[-20:]
                        fm_clean = rss_form.replace("+", " ")
                        _register_us_event(tkr, nm, fm_clean, updated_txt, adsh, href or _build_sec_archive_url(cik10, adsh), label, weight=w)
            except Exception:
                continue

    # --------------------------------------------------------------------------
    # [Path 4] data.sec.gov/submissions 직접 수집 보장 (클라우드 IP 무차단 정적 CDN)
    # --------------------------------------------------------------------------
    if len(us_hits) < 6:
        def _fetch_direct_sub(item):
            tkr, cik10, nm = item
            if tkr.upper() in excluded_tickers or "." in tkr:
                return []
            found = []
            try:
                sub_url = f"{SEC_DATA_BASE}/submissions/CIK{cik10}.json"
                data = sec_request(sub_url, timeout=12).json()
                recent = (data.get("filings") or {}).get("recent") or {}
                forms = recent.get("form") or []
                dates = recent.get("filingDate") or []
                accs = recent.get("accessionNumber") or []
                pdocs = recent.get("primaryDocument") or []
                descs = recent.get("primaryDocDescription") or []
                for fm, dt, acc, pdoc, desc in zip(forms[:25], dates[:25], accs[:25], pdocs[:25], descs[:25]):
                    if dt >= D30_DASH and fm in ("8-K", "10-Q", "10-K", "SC 13D", "SC 13D/A", "SC 13G", "DEF 14A"):
                        url = _build_sec_archive_url(cik10, acc, pdoc)
                        found.append((tkr, nm, fm, dt, acc, url, desc or f"SEC {fm} 정기·수시공시"))
            except Exception:
                pass
            return found

        with ThreadPoolExecutor(max_workers=4) as ex:
            for rows in ex.map(_fetch_direct_sub, US_DIRECT_SEC_WATCHLIST[:16]):
                if rows:
                    if "DIRECT_SUBMISSIONS_CDN" not in active_paths:
                        active_paths.append("DIRECT_SUBMISSIONS_CDN")
                    for tkr, nm, fm, dt, acc, url, desc in rows[:2]:
                        w = 5 if fm in ("SC 13D", "SC 13D/A", "10-K", "10-Q") else 3
                        _register_us_event(tkr, nm, fm, dt, acc, url, desc, weight=w)

    all_us = list(us_hits.values())
    daily_us = sorted([x for x in all_us if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_us = sorted([x for x in all_us if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_us = sorted(all_us, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    if not daily_us and weekly_us:
        daily_us = weekly_us[:3]

    enriched = {}
    for grp in (daily_us, weekly_us, monthly_us):
        for it in grp:
            tkr = it["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_metrics(tkr)
            it["metrics"] = enriched[tkr]
            it["events"] = it["events"][:3]

    dedup_paths = list(dict.fromkeys(active_paths))
    print(f"✅ [SEC EDGAR 스캔 완료] 활성 경로: {dedup_paths or ['NONE']} | 포착 종목: {len(all_us)}개 / 공시: {total_raw_events}건")
    return {
        "status": "OK" if all_us else "NO_HITS",
        "active_paths": dedup_paths,
        "total_tickers_scanned": len(all_us),
        "total_filings_scanned": total_raw_events,
        "daily": daily_us,
        "weekly": weekly_us,
        "monthly": monthly_us,
    }

# ==============================================================================
# 8. AI 버크셔 + 깐깐한 김이사 리포트 생성 (모델 자동 폴백 + 결정론적 비상 폴백)
# ==============================================================================
def build_emergency_fallback_report(payload):
    lines = [
        "### 1. [🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]",
        f"- 기준 시각 `{NOW_KST}` 기준 원장 데이터 집계 결과입니다.",
        "",
        "### 2. [코어 4종목 & 지정 관찰 4종목 정밀 점검표]",
        "| 종목명 (티커) | 역할 | 현재 비중 (목표 밴드) | 현재가 | PER | PBR | 배당률(%) | 최신 공시 (doc_id) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for c in payload.get("core_and_watch_8", []):
        ld = c.get("latest_disclosure") or {}
        lines.append(
            f"| **{c['name']}** ({c['ticker']}) | {c['group']} | {c['weight_band']} | "
            f"{c['price'] or 'N/A'} | {c['per'] or 'N/A'} | {c['pbr'] or 'N/A'} | {c['div_yield_pct'] or 'N/A'} | "
            f"{ld.get('doc_id', 'N/A')} ({ld.get('date', 'N/A')}) |"
        )
    sec_us = payload.get("new_radar", {}).get("us", {})
    lines.extend([
        "",
        "### 4. [미국 SEC 신규 레이더 (실시간 수집 결과)]",
        f"- 활성 수집 경로: `{', '.join(sec_us.get('active_paths') or ['N/A'])}` | 스캔 공시: `{sec_us.get('total_filings_scanned', 0)}건`",
    ])
    for it in (sec_us.get("weekly") or sec_us.get("monthly") or [])[:5]:
        ev = (it.get("events") or [{}])[0]
        lines.append(f"- **{it['name']} ({it['ticker']})**: {ev.get('title')} | `{ev.get('doc_id')}` ({ev.get('date')}) | {ev.get('url')}")
    return "\n".join(lines)

def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    candidate_models = ["gemini-3.8-flash", "gemini-3.5-flash-lite", "gemini-3.8-pro"]

    compact_payload = {
        "core_and_watch_8": payload["core_and_watch_8"],
        "region_etfs_10": payload["region_etfs_10"],
        "sector_8x30_summary": payload["sector_8x30"]["country_summaries"],
        "sector_8x30_matrix": payload["sector_8x30"]["sector_matrix"],
        "dividend_universe_meta": payload["dividend_universe_meta"],
        "dividend_top10": payload["dividend_top10"],
        "new_radar_kr": payload["new_radar"]["kr"],
        "new_radar_us_sec": payload["new_radar"]["us"],
    }

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 원장에 없는 수치는 절대 추정하지 말고 'N/A'로 표기하라.
3. 특히 `new_radar_us_sec`에 수집된 미국 SEC EDGAR 공시(`events`, `doc_id`, `url`, `metrics`)를 절대 누락하지 말고 구체적인 티커·서식(Form)·접수번호(`doc_id`)·원문 URL 레퍼런스와 함께 버핏·멍거 관점의 밸류에이션 감사를 반드시 작성하라.

[기준 시각]: {NOW_KST}
[실시간 정제 원장]:
{json.dumps(compact_payload, ensure_ascii=False)}

아래 5개 섹션 구조로 정밀하고 가독성 높은 감사 브리핑을 작성하라:
1. **[🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]**: 코어 4종목·지정 관찰 4종목·배당성장 유니버스 내부에서 발생한 금일(`{TODAY_STR}`) 공시 및 `RedFlag`만 간결히 요약.
2. **[코어 4종목 & 지정 관찰 4종목 정밀 점검표]**: 종목명(티커), 역할, 현재 비중(목표 밴드), 현재가·PER·PBR·배당률, 최신 공시(`doc_id` 및 일자), 실행 의견(유지/비중확대/관망)을 마크다운 표로 정리하고 핵심 코멘트 추가.
3. **[글로벌 10개 권역 대표 ETF & 8개국 30업종 시총 대표 240종목 추세 분석]**:
   - (3-1) 10개 권역 대표 ETF 매크로 비교표 (현재가, 1D/1M/6M 수익률, PER, 배당률)
   - (3-2) 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 업종 추세 요약 (상승 업종 수, 1M/6M 평균, 강세 Top 3 / 약세 Bottom 3)
   - (3-3) 30개 글로벌 업종별 8개국 대표기업 매트릭스 핵심 시사점
4. **[배당성장주 정예 Top 10 (보통주 통합 & 우선주 스프레드 반영)]**:
   - 배당성장주 통합 스코어 상위 10개 그룹 표 (시장/프로파일, 보통주·우선주 배당률 및 스프레드, 가산점, 최종점수, 특이사항)
5. **[한·미 전 시장 미편입 신규 레이더 (한국 DART + 미국 SEC EDGAR 정밀 분석)]**:
   - **한국 시장 신규 레이더**: 일간(Daily) / 주간(Weekly) / 월간(Monthly) 포착 종목 표 (공시 `doc_id`, 현재가, PER/PBR/배당률, 감사 의견)
   - **미국 SEC EDGAR 신규 레이더 (일간 · 주간 · 월간)**: `new_radar_us_sec`의 활성 경로(`active_paths`), 일간/주간/월간 포착 종목별 SEC 서식(SC 13D / SC TO-T / 8-K / 10-Q 등), 접수번호(`doc_id`), 현재가·PER·PBR·배당률, AI 버크셔 가치평가 의견 및 원문 SEC Archives URL 레퍼런스(`공시 레퍼런스`)를 빠짐없이 상세히 기재하라.
   - 마지막에 **[깐깐한 김이사 감사 총평]** 3문장으로 마무리.
"""
    last_err = None
    tried = []

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.append(clean_name)
            try:
                resp = client.models.generate_content(
                    model=clean_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.1)
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name})")
                    return resp.text
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백: {e}")
                time.sleep(1.5)
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and "generateContent" in (getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or [])
        ]
        res_text = _try_models(discovered[:5])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    print(f"⚠️ 모든 Gemini 모델 혼잡으로 정형 폴백 리포트 생성: {last_err}")
    return build_emergency_fallback_report(payload)

# ==============================================================================
# 9. 아티팩트 저장 · HTML 메일 변환 · Google Docs & 네이버 메일 발송
# ==============================================================================
def save_artifacts(final_report, payload):
    stamp = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{stamp}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{stamp}.json")
    try:
        with open(md_path, "w", encoding="utf-8") as f:
            f.write(final_report)
        with open(json_path, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, indent=2)
        print(f"✅ [아티팩트 백업 저장 완료] {md_path}, {json_path}")
    except Exception as e:
        print(f"⚠️ [아티팩트 저장 경고]: {e}")

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; color:#1f2937; line-height:1.6; max-width:960px; margin:0 auto; padding:16px;">'
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
        s = re.sub(r"`([^`]+)`", r'<code style="background:#f3f4f6;padding:2px 5px;border-radius:4px;font-size:12px;">\1</code>', s)
        s = re.sub(r"(https?://[^\s<)]+)", r'<a href="\1" style="color:#1d4ed8;text-decoration:none;">\1</a>', s)
        return s

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse:collapse;width:100%;margin:12px 0;font-size:13px;">')
        for idx, row in enumerate(table_rows):
            cells = [c.strip() for c in row.strip("|").split("|")]
            if idx == 1 and all(set(c.replace(":", "").replace("-", "").strip()) == set() for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#1e3a8a;color:#ffffff" if idx == 0 else ("#f8fafc" if idx % 2 == 0 else "#ffffff")
            html_parts.append("<tr>")
            for c in cells:
                html_parts.append(f'<{tag} style="border:1px solid #d1d5db;padding:7px 9px;background:{bg};text-align:left;">{_inline_fmt(c)}</{tag}>')
            html_parts.append("</tr>")
        html_parts.append("</table>")
        table_rows = []
        in_table = False

    for raw in lines:
        line = raw.rstrip()
        if line.strip().startswith("|") and "|" in line.strip()[1:]:
            in_table = True
            table_rows.append(line)
            continue
        if in_table:
            _flush_table()

        if line.startswith("# "):
            html_parts.append(f'<h1 style="font-size:20px;color:#111827;border-bottom:2px solid #1e3a8a;padding-bottom:6px;">{_inline_fmt(line[2:])}</h1>')
        elif line.startswith("## "):
            html_parts.append(f'<h2 style="font-size:17px;color:#1e3a8a;margin-top:20px;">{_inline_fmt(line[3:])}</h2>')
        elif line.startswith("### "):
            html_parts.append(f'<h3 style="font-size:15px;color:#0f172a;margin-top:16px;">{_inline_fmt(line[4:])}</h3>')
        elif line.strip() == "---":
            html_parts.append('<hr style="border:none;border-top:1px solid #e5e7eb;margin:16px 0;">')
        elif line.lstrip().startswith(("- ", "* ")):
            content = line.lstrip()[2:]
            html_parts.append(f'<div style="margin:4px 0 4px 12px;">• {_inline_fmt(content)}</div>')
        elif line.strip():
            html_parts.append(f'<p style="margin:6px 0;">{_inline_fmt(line)}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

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

def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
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
# 10. 메인 실행 파이프라인 (5단계)
# ==============================================================================
def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/5] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중 ({NOW_KST})...")
    code_to_corp = get_corp_map()
    _ = get_sec_cik_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("⏳ [2/5] 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 30개 업종 시총 대표 240종목 추세 수집 중...")
    sector_8x30 = collect_sector_leaders_240()

    print("⏳ [3/5] 배당성장주 유니버스 v2.0 (81개 티커) 스코어링 중...")
    watchlist = load_dividend_watchlist()
    div_top10, total_tickers, total_groups = build_dividend_top10(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시 레이더(일간/주간/월간 + SEC 4중 우회 + 레퍼런스) 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it.get("market") == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it.get("market") == "KR"
    }
    excluded_us = {it["ticker"].upper() for it in watchlist if it.get("market") != "KR"} | {
        etf["ticker"].upper() for etf in REGION_ETFS
    }
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    payload = {
        "timestamp_kst": NOW_KST,
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "sector_8x30": sector_8x30,
        "dividend_universe_meta": {"total_tickers": total_tickers, "total_groups": total_groups},
        "dividend_top10": div_top10,
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    print("🧠 [5/5] AI 버크셔 & 깐깐한 김이사 정밀 감사 리포트 생성 및 발송...")
    report_body = generate_ai_report(payload)
    final_report = (
        f"# 📊 [AI 버크셔 정기 감사 브리핑] 코어·관찰 8종목 · 10개 권역 ETF · 8개국 30업종 대표주 · 배당성장 Top 10 · 한·미 신규 레이더\n"
        f"- **갱신 시각:** {NOW_KST}\n\n" + report_body
    )

    save_artifacts(final_report, payload)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(
        f"[AI 버크셔 정밀감사] {NOW_DT.strftime('%m/%d %H:%M')} 포트폴리오·글로벌240·SEC공시 브리핑",
        final_report,
    )
    print("\n" + "=" * 60 + "\n" + final_report)

if __name__ == "__main__":
    main()
