import os, io, re, json, time, math, hashlib, zipfile, smtplib, requests
import pandas as pd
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
# 1. 환경 변수 · 실행 메타데이터 · API 설정
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

RUN_ID = os.environ.get("GITHUB_RUN_ID", f"local-{int(time.time())}")
COMMIT_SHA = os.environ.get("GITHUB_SHA", "local")[:8]
EVENT_NAME = os.environ.get("GITHUB_EVENT_NAME", "manual")

REPORT_DIR = "reports"
CACHE_DIR = ".cache_berkshire"
WATCHLIST_CANDIDATES = [
    "dividend_growth_watchlist.json",
    "dividend_growth_watchlist (1).json",
    "portfolio_config.json",
]

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"
SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"
TREASURY_CSV_BASE = "https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv"

SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit/7.0 (contact: pakjuny@naver.com)",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json, text/xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")

session = requests.Session()
session.headers.update({"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"})

# ==============================================================================
# 2. 기준 포트폴리오 / 권역 ETF / 8개국 30업종 매핑 (DIRECT / PROXY 명시)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "role": "코어 보유", "is_held": True, "weight_band": "목표 25~29% (기준 28.8%)", "track": "공개매수/소각잠재"},
    "111710": {"name": "남화산업", "yf_ticker": "111710.KQ", "role": "코어 1순위", "is_held": True, "weight_band": "목표 24~30% (기준 29.7%)", "track": "고배당+소액상폐"},
    "028100": {"name": "동아지질", "yf_ticker": "028100.KS", "role": "코어 2순위", "is_held": True, "weight_band": "목표 21~24% (기준 23.7%)", "track": "PEF회수+소각실행"},
    "007700": {"name": "F&F홀딩스", "yf_ticker": "007700.KS", "role": "코어 3순위", "is_held": True, "weight_band": "목표 18~20% (기준 17.8%)", "track": "매도청구+배당성장"},
    "078000": {"name": "텔코웨어", "yf_ticker": "078000.KS", "role": "지정 관찰", "is_held": False, "weight_band": "관찰 (목표 0~5%)", "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀", "yf_ticker": "036560.KQ", "role": "지정 관찰", "is_held": False, "weight_band": "관찰 (목표 0~5%)", "track": "자산가치+배당성장"},
    "015360": {"name": "INVENI", "yf_ticker": "015360.KS", "role": "지정 관찰", "is_held": False, "weight_band": "관찰 (목표 0~5%)", "track": "지주밸류업+배당성장"},
    "036530": {"name": "SNT홀딩스", "yf_ticker": "036530.KS", "role": "지정 관찰", "is_held": False, "weight_band": "관찰 (목표 0~5%)", "track": "고배당성장+자사주소각"},
}

REGION_ETFS = [
    {"region": "한국", "ticker": "EWY", "name": "iShares MSCI South Korea"},
    {"region": "미국", "ticker": "SPY", "name": "SPDR S&P 500"},
    {"region": "일본", "ticker": "EWJ", "name": "iShares MSCI Japan"},
    {"region": "중국", "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만", "ticker": "EWT", "name": "iShares MSCI Taiwan"},
    {"region": "홍콩", "ticker": "EWH", "name": "iShares MSCI Hong Kong"},
    {"region": "베트남", "ticker": "VNM", "name": "VanEck Vietnam"},
    {"region": "인도", "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "중남미", "ticker": "ILF", "name": "iShares Latin America 40"},
    {"region": "아세안", "ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
]

COUNTRY_BENCHMARKS = {
    "KR": "^KS11", "US": "^GSPC", "CN": "000300.SS", "JP": "^N225",
    "TW": "^TWII", "HK": "^HSI", "VN": "VNM", "IN": "^BSESN",
}

# (업종, 티커, 종목명, 매핑구분: DIRECT/PROXY/UNAVAILABLE, 발행사그룹키)
COUNTRY_SECTOR_LEADERS = {
    "KR": [
        ("반도체", "005930.KS", "삼성전자", "DIRECT", "SAMSUNG_ELEC"),
        ("AI·소프트웨어", "035420.KS", "NAVER", "DIRECT", "NAVER"),
        ("자동차·모빌리티", "005380.KS", "현대차", "DIRECT", "HYUNDAI_MOTOR"),
        ("2차전지·배터리", "373220.KS", "LG에너지솔루션", "DIRECT", "LGES"),
        ("조선·해양", "329180.KS", "HD현대중공업", "DIRECT", "HD_HHI"),
        ("방위산업", "012450.KS", "한화에어로스페이스", "DIRECT", "HANWHA_AERO"),
        ("전력기기·원전", "267260.KS", "HD현대일렉트릭", "DIRECT", "HD_ELEC"),
        ("철강·비철금속", "005490.KS", "POSCO홀딩스", "DIRECT", "POSCO"),
        ("화학·정유", "051910.KS", "LG화학", "DIRECT", "LG_CHEM"),
        ("바이오·헬스케어", "207940.KS", "삼성바이오로직스", "DIRECT", "SAMSUNG_BIO"),
        ("은행·금융지주", "105560.KS", "KB금융", "DIRECT", "KB_FIN"),
        ("증권·보험", "032830.KS", "삼성생명", "DIRECT", "SAMSUNG_LIFE"),
        ("통신서비스", "017670.KS", "SK텔레콤", "DIRECT", "SKT"),
        ("유틸리티·전력", "015760.KS", "한국전력", "DIRECT", "KEPCO"),
        ("음식료·필수소비", "097950.KS", "CJ제일제당", "DIRECT", "CJ_CJ"),
        ("화장품·뷰티", "090430.KS", "아모레퍼시픽", "DIRECT", "AMOREPACIFIC"),
        ("엔터·미디어", "352820.KS", "하이브", "DIRECT", "HYBE"),
        ("해운·물류", "011200.KS", "HMM", "DIRECT", "HMM"),
        ("건설·인프라", "000720.KS", "현대건설", "DIRECT", "HYUNDAI_EC"),
        ("기계·로봇", "277810.KQ", "레인보우로보틱스", "DIRECT", "RAINBOW_ROB"),
        ("지주회사", "003550.KS", "LG", "DIRECT", "LG_CORP"),
        ("소매·유통", "139480.KS", "이마트", "DIRECT", "EMART"),
        ("제약·CDMO", "068270.KS", "셀트리온", "DIRECT", "CELLTRION"),
        ("IT하드웨어·전자", "009150.KS", "삼성전기", "DIRECT", "SEMCO"),
        ("게임", "259960.KS", "크래프톤", "DIRECT", "KRAFTON"),
        ("항공·여행", "003490.KS", "대한항공", "DIRECT", "KOREAN_AIR"),
        ("섬유·의류", "383220.KS", "F&F", "DIRECT", "FNF"),
        ("제지·포장", "016590.KS", "신대양제지", "DIRECT", "SHINDAEYANG"),
        ("가전·디스플레이", "066570.KS", "LG전자", "DIRECT", "LGE"),
        ("인프라·리츠", "088980.KS", "맥쿼리인프라", "DIRECT", "MKIF"),
    ],
    "US": [
        ("반도체", "NVDA", "NVIDIA", "DIRECT", "NVDA"),
        ("AI·소프트웨어", "MSFT", "Microsoft", "DIRECT", "MSFT"),
        ("자동차·모빌리티", "TSLA", "Tesla", "DIRECT", "TSLA"),
        ("2차전지·배터리", "ALB", "Albemarle", "PROXY", "ALB"),
        ("조선·해양", "HII", "Huntington Ingalls", "DIRECT", "HII"),
        ("방위산업", "RTX", "RTX Corp", "DIRECT", "RTX"),
        ("전력기기·원전", "GEV", "GE Vernova", "DIRECT", "GEV"),
        ("철강·비철금속", "FCX", "Freeport-McMoRan", "DIRECT", "FCX"),
        ("화학·정유", "XOM", "Exxon Mobil", "DIRECT", "XOM"),
        ("바이오·헬스케어", "LLY", "Eli Lilly", "DIRECT", "LLY"),
        ("은행·금융지주", "JPM", "JPMorgan Chase", "DIRECT", "JPM"),
        ("증권·보험", "BRK-B", "Berkshire Hathaway", "DIRECT", "BRK"),
        ("통신서비스", "TMUS", "T-Mobile US", "DIRECT", "TMUS"),
        ("유틸리티·전력", "NEE", "NextEra Energy", "DIRECT", "NEE"),
        ("음식료·필수소비", "PG", "Procter & Gamble", "DIRECT", "PG"),
        ("화장품·뷰티", "EL", "Estee Lauder", "DIRECT", "EL"),
        ("엔터·미디어", "NFLX", "Netflix", "DIRECT", "NFLX"),
        ("해운·물류", "UPS", "UPS", "DIRECT", "UPS"),
        ("건설·인프라", "URI", "United Rentals", "DIRECT", "URI"),
        ("기계·로봇", "CAT", "Caterpillar", "DIRECT", "CAT"),
        ("지주회사", "HON", "Honeywell", "PROXY", "HON"),
        ("소매·유통", "WMT", "Walmart", "DIRECT", "WMT"),
        ("제약·CDMO", "JNJ", "Johnson & Johnson", "DIRECT", "JNJ"),
        ("IT하드웨어·전자", "AAPL", "Apple", "DIRECT", "AAPL"),
        ("게임", "TTWO", "Take-Two Interactive", "DIRECT", "TTWO"),
        ("항공·여행", "DAL", "Delta Air Lines", "DIRECT", "DAL"),
        ("섬유·의류", "NKE", "Nike", "DIRECT", "NKE"),
        ("제지·포장", "IP", "International Paper", "DIRECT", "IP"),
        ("가전·디스플레이", "WHR", "Whirlpool", "DIRECT", "WHR"),
        ("인프라·리츠", "PLD", "Prologis", "DIRECT", "PLD"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC", "DIRECT", "SMIC_GROUP"),
        ("AI·소프트웨어", "002230.SZ", "iFlytek", "DIRECT", "IFLYTEK"),
        ("자동차·모빌리티", "002594.SZ", "BYD", "DIRECT", "BYD_GROUP"),
        ("2차전지·배터리", "300750.SZ", "CATL", "DIRECT", "CATL"),
        ("조선·해양", "600150.SS", "China CSSC", "DIRECT", "CSSC"),
        ("방위산업", "600760.SS", "AVIC Shenyang", "DIRECT", "AVIC_SHENYANG"),
        ("전력기기·원전", "601985.SS", "China Nat Nuclear", "DIRECT", "CNNP"),
        ("철강·비철금속", "601899.SS", "Zijin Mining", "DIRECT", "ZIJIN"),
        ("화학·정유", "600938.SS", "CNOOC", "DIRECT", "CNOOC_GROUP"),
        ("바이오·헬스케어", "603259.SS", "WuXi AppTec", "DIRECT", "WUXI_APP"),
        ("은행·금융지주", "601398.SS", "ICBC", "DIRECT", "ICBC"),
        ("증권·보험", "601318.SS", "Ping An Insurance", "DIRECT", "PINGAN"),
        ("통신서비스", "600941.SS", "China Mobile", "DIRECT", "CHINA_MOBILE_GROUP"),
        ("유틸리티·전력", "600900.SS", "Yangtze Power", "DIRECT", "YANGTZE_PWR"),
        ("음식료·필수소비", "600519.SS", "Kweichow Moutai", "DIRECT", "MOUTAI"),
        ("화장품·뷰티", "603605.SS", "Proya Cosmetics", "DIRECT", "PROYA"),
        ("엔터·미디어", "300413.SZ", "Mango Excellent", "DIRECT", "MANGO"),
        ("해운·물류", "601919.SS", "COSCO Shipping", "DIRECT", "COSCO_GROUP"),
        ("건설·인프라", "601668.SS", "China State Const", "DIRECT", "CSCEC"),
        ("기계·로봇", "300124.SZ", "Shenzhen Inovance", "DIRECT", "INOVANCE"),
        ("지주회사", "600690.SS", "Haier Smart Home", "PROXY", "HAIER"),
        ("소매·유통", "601888.SS", "China Duty Free", "DIRECT", "CDFG"),
        ("제약·CDMO", "600276.SS", "Jiangsu Hengrui", "DIRECT", "HENGRUI"),
        ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision", "DIRECT", "LUXSHARE"),
        ("게임", "002602.SZ", "Century Huatong", "DIRECT", "HUATONG"),
        ("항공·여행", "601111.SS", "Air China", "DIRECT", "AIR_CHINA"),
        ("섬유·의류", "603877.SS", "Peacebird", "DIRECT", "PEACEBIRD"),
        ("제지·포장", "002078.SZ", "Shandong Sun Paper", "DIRECT", "SUN_PAPER"),
        ("가전·디스플레이", "000333.SZ", "Midea Group", "DIRECT", "MIDEA"),
        ("인프라·리츠", "600048.SS", "Poly Developments", "DIRECT", "POLY_DEV"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron", "DIRECT", "TEL"),
        ("AI·소프트웨어", "9984.T", "SoftBank Group", "PROXY", "SBG"),
        ("자동차·모빌리티", "7203.T", "Toyota Motor", "DIRECT", "TOYOTA"),
        ("2차전지·배터리", "6752.T", "Panasonic", "DIRECT", "PANASONIC"),
        ("조선·해양", "7011.T", "Mitsubishi Heavy", "DIRECT", "MHI"),
        ("방위산업", "7012.T", "Kawasaki Heavy", "DIRECT", "KHI"),
        ("전력기기·원전", "6501.T", "Hitachi", "DIRECT", "HITACHI"),
        ("철강·비철금속", "5401.T", "Nippon Steel", "DIRECT", "NIPPON_STEEL"),
        ("화학·정유", "4063.T", "Shin-Etsu Chemical", "DIRECT", "SHINETSU"),
        ("바이오·헬스케어", "4568.T", "Daiichi Sankyo", "DIRECT", "DAIICHI_SANKYO"),
        ("은행·금융지주", "8306.T", "Mitsubishi UFJ", "DIRECT", "MUFG"),
        ("증권·보험", "8766.T", "Tokio Marine", "DIRECT", "TOKIO_MARINE"),
        ("통신서비스", "9432.T", "NTT", "DIRECT", "NTT"),
        ("유틸리티·전력", "9501.T", "TEPCO", "DIRECT", "TEPCO"),
        ("음식료·필수소비", "2914.T", "Japan Tobacco", "DIRECT", "JT"),
        ("화장품·뷰티", "4911.T", "Shiseido", "DIRECT", "SHISEIDO"),
        ("엔터·미디어", "6758.T", "Sony Group", "DIRECT", "SONY"),
        ("해운·물류", "9101.T", "Nippon Yusen", "DIRECT", "NYK"),
        ("건설·인프라", "1801.T", "Taisei Corp", "DIRECT", "TAISEI"),
        ("기계·로봇", "6861.T", "Keyence", "DIRECT", "KEYENCE"),
        ("지주회사", "8058.T", "Mitsubishi Corp", "DIRECT", "MITSUBISHI_CORP"),
        ("소매·유통", "9983.T", "Fast Retailing", "DIRECT", "FAST_RETAILING"),
        ("제약·CDMO", "4502.T", "Takeda Pharma", "DIRECT", "TAKEDA"),
        ("IT하드웨어·전자", "6981.T", "Murata Mfg", "DIRECT", "MURATA"),
        ("게임", "7974.T", "Nintendo", "DIRECT", "NINTENDO"),
        ("항공·여행", "9202.T", "ANA Holdings", "DIRECT", "ANA"),
        ("섬유·의류", "3402.T", "Toray Industries", "DIRECT", "TORAY"),
        ("제지·포장", "3861.T", "Oji Holdings", "DIRECT", "OJI"),
        ("가전·디스플레이", "6503.T", "Mitsubishi Electric", "DIRECT", "MELCO"),
        ("인프라·리츠", "8801.T", "Mitsui Fudosan", "DIRECT", "MITSUI_FUDOSAN"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC", "DIRECT", "TSMC"),
        ("AI·소프트웨어", "2382.TW", "Quanta Computer", "PROXY", "QUANTA"),
        ("자동차·모빌리티", "2207.TW", "Hotai Motor", "DIRECT", "HOTAI"),
        ("2차전지·배터리", "2308.TW", "Delta Electronics", "DIRECT", "DELTA_TW"),
        ("조선·해양", "2208.TW", "CSBC Corp", "DIRECT", "CSBC"),
        ("방위산업", "2634.TW", "Aerospace Ind", "DIRECT", "AIDC"),
        ("전력기기·원전", "1519.TW", "Fortune Electric", "DIRECT", "FORTUNE_ELEC"),
        ("철강·비철금속", "2002.TW", "China Steel", "DIRECT", "CHINA_STEEL"),
        ("화학·정유", "6505.TW", "Formosa Petrochem", "DIRECT", "FPCC"),
        ("바이오·헬스케어", "6446.TW", "PharmaEssentia", "DIRECT", "PHARMAESSENTIA"),
        ("은행·금융지주", "2881.TW", "Fubon Financial", "DIRECT", "FUBON"),
        ("증권·보험", "2882.TW", "Cathay Financial", "DIRECT", "CATHAY_FIN"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom", "DIRECT", "CHT"),
        ("유틸리티·전력", None, "상장 전력유틸리티 부재", "UNAVAILABLE", "TW_UTIL_NONE"),
        ("음식료·필수소비", "1216.TW", "Uni-President", "DIRECT", "UNIPRESIDENT"),
        ("화장품·뷰티", "4137.TW", "Chlitina Holding", "DIRECT", "CHLITINA"),
        ("엔터·미디어", "3045.TW", "Taiwan Mobile", "PROXY", "TW_MOBILE"),
        ("해운·물류", "2603.TW", "Evergreen Marine", "DIRECT", "EVERGREEN"),
        ("건설·인프라", "2542.TW", "Highwealth Const", "DIRECT", "HIGHWEALTH"),
        ("기계·로봇", "2049.TW", "Hiwin Technologies", "DIRECT", "HIWIN"),
        ("지주회사", "1301.TW", "Formosa Plastics", "PROXY", "FPC"),
        ("소매·유통", "2912.TW", "President Chain Store", "DIRECT", "PCSC"),
        ("제약·CDMO", "4743.TWO", "Oneness Biotech", "DIRECT", "ONENESS"),
        ("IT하드웨어·전자", "2317.TW", "Hon Hai Precision", "DIRECT", "HONHAI"),
        ("게임", "3293.TWO", "Int Games System", "DIRECT", "IGS"),
        ("항공·여행", "2618.TW", "EVA Airways", "DIRECT", "EVA_AIR"),
        ("섬유·의류", "1476.TW", "Eclat Textile", "DIRECT", "ECLAT"),
        ("제지·포장", "1907.TW", "YFY Inc", "DIRECT", "YFY"),
        ("가전·디스플레이", "2357.TW", "ASUSTeK", "DIRECT", "ASUS"),
        ("인프라·리츠", "5522.TW", "Farglory Land", "DIRECT", "FARGLORY"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)", "DIRECT", "SMIC_GROUP"),
        ("AI·소프트웨어", "0700.HK", "Tencent Holdings", "DIRECT", "TENCENT"),
        ("자동차·모빌리티", "1211.HK", "BYD Co (HK)", "DIRECT", "BYD_GROUP"),
        ("2차전지·배터리", "1772.HK", "Ganfeng Lithium", "DIRECT", "GANFENG"),
        ("조선·해양", "0316.HK", "OOIL", "PROXY", "OOIL"),
        ("방위산업", "2357.HK", "AviChina", "DIRECT", "AVICHINA"),
        ("전력기기·원전", "1816.HK", "CGN Power", "DIRECT", "CGN_POWER"),
        ("철강·비철금속", "1378.HK", "China Hongqiao", "DIRECT", "HONGQIAO"),
        ("화학·정유", "0883.HK", "CNOOC (HK)", "DIRECT", "CNOOC_GROUP"),
        ("바이오·헬스케어", "2269.HK", "WuXi Biologics", "DIRECT", "WUXI_BIO"),
        ("은행·금융지주", "0005.HK", "HSBC Holdings", "DIRECT", "HSBC"),
        ("증권·보험", "1299.HK", "AIA Group", "DIRECT", "AIA"),
        ("통신서비스", "0941.HK", "China Mobile (HK)", "DIRECT", "CHINA_MOBILE_GROUP"),
        ("유틸리티·전력", "0002.HK", "CLP Holdings", "DIRECT", "CLP"),
        ("음식료·필수소비", "0291.HK", "China Resources Beer", "DIRECT", "CR_BEER"),
        ("화장품·뷰티", "1929.HK", "Chow Tai Fook", "PROXY", "CTF"),
        ("엔터·미디어", "1024.HK", "Kuaishou Technology", "DIRECT", "KUAISHOU"),
        ("해운·물류", "1919.HK", "COSCO Shipping (HK)", "DIRECT", "COSCO_GROUP"),
        ("건설·인프라", "0688.HK", "China Overseas Land", "DIRECT", "COLI"),
        ("기계·로봇", "0669.HK", "Techtronic Industries", "DIRECT", "TTI"),
        ("지주회사", "0001.HK", "CK Hutchison", "DIRECT", "CKH"),
        ("소매·유통", "9988.HK", "Alibaba Group", "DIRECT", "ALIBABA"),
        ("제약·CDMO", "1177.HK", "Sino Biopharm", "DIRECT", "SINO_BIO"),
        ("IT하드웨어·전자", "1810.HK", "Xiaomi Corp", "DIRECT", "XIAOMI"),
        ("게임", "9999.HK", "NetEase", "DIRECT", "NETEASE"),
        ("항공·여행", "0293.HK", "Cathay Pacific", "DIRECT", "CATHAY_PAC"),
        ("섬유·의류", "2313.HK", "Shenzhou Int", "DIRECT", "SHENZHOU"),
        ("제지·포장", "2689.HK", "Nine Dragons Paper", "DIRECT", "NINE_DRAGONS"),
        ("가전·디스플레이", "0992.HK", "Lenovo Group", "DIRECT", "LENOVO"),
        ("인프라·리츠", "0823.HK", "Link REIT", "DIRECT", "LINK_REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp", "PROXY", "FPT"),
        ("AI·소프트웨어", "ELC.VN", "ELCOM Corp", "DIRECT", "ELCOM"),
        ("자동차·모빌리티", "HHS.VN", "Hoang Huy Inv", "DIRECT", "HHS"),
        ("2차전지·배터리", "PAC.VN", "Dry Cell & Storage", "DIRECT", "PAC"),
        ("조선·해양", "PVD.VN", "PV Drilling", "PROXY", "PVD"),
        ("방위산업", None, "상장 방산주 부재", "UNAVAILABLE", "VN_DEF_NONE"),
        ("전력기기·원전", "PC1.VN", "PC1 Group", "DIRECT", "PC1"),
        ("철강·비철금속", "HPG.VN", "Hoa Phat Group", "DIRECT", "HPG"),
        ("화학·정유", "GAS.VN", "PetroVietnam Gas", "DIRECT", "PVGAS"),
        ("바이오·헬스케어", "DHG.VN", "DHG Pharmaceutical", "DIRECT", "DHG"),
        ("은행·금융지주", "VCB.VN", "Vietcombank", "DIRECT", "VCB"),
        ("증권·보험", "SSI.VN", "SSI Securities", "DIRECT", "SSI"),
        ("통신서비스", "CTR.VN", "Viettel Construction", "DIRECT", "CTR"),
        ("유틸리티·전력", "POW.VN", "PetroVietnam Power", "DIRECT", "POW"),
        ("음식료·필수소비", "VNM.VN", "Vinamilk", "DIRECT", "VNM"),
        ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry", "PROXY", "PNJ"),
        ("엔터·미디어", "YEG.VN", "Yeah1 Group", "DIRECT", "YEG"),
        ("해운·물류", "GMD.VN", "Gemadept Corp", "DIRECT", "GMD"),
        ("건설·인프라", "VCG.VN", "Vinaconex", "DIRECT", "VCG"),
        ("기계·로봇", "REE.VN", "REE Corp", "DIRECT", "REE"),
        ("지주회사", "VIC.VN", "Vingroup", "DIRECT", "VIC"),
        ("소매·유통", "MWG.VN", "Mobile World Inv", "DIRECT", "MWG"),
        ("제약·CDMO", "IMP.VN", "Imexpharm", "DIRECT", "IMP"),
        ("IT하드웨어·전자", "DGW.VN", "Digiworld Corp", "DIRECT", "DGW"),
        ("게임", "CMG.VN", "CMC Corp", "PROXY", "CMG"),
        ("항공·여행", "HVN.VN", "Vietnam Airlines", "DIRECT", "HVN"),
        ("섬유·의류", "TCM.VN", "Thanh Cong Textile", "DIRECT", "TCM"),
        ("제지·포장", "DHC.VN", "Dong Hai Ben Tre", "DIRECT", "DHC"),
        ("가전·디스플레이", "RAL.VN", "Rang Dong Light", "DIRECT", "RAL"),
        ("인프라·리츠", "VHM.VN", "Vinhomes", "DIRECT", "VHM"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi", "PROXY", "TATAELXSI"),
        ("AI·소프트웨어", "TCS.NS", "Tata Consultancy", "DIRECT", "TCS"),
        ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra", "DIRECT", "MM"),
        ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries", "DIRECT", "EXIDE"),
        ("조선·해양", "COCHINSHIP.NS", "Cochin Shipyard", "DIRECT", "COCHINSHIP"),
        ("방위산업", "HAL.NS", "Hindustan Aeronautics", "DIRECT", "HAL"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India", "DIRECT", "SIEMENS_IN"),
        ("철강·비철금속", "TATASTEEL.NS", "Tata Steel", "DIRECT", "TATASTEEL"),
        ("화학·정유", "RELIANCE.NS", "Reliance Industries", "DIRECT", "RELIANCE"),
        ("바이오·헬스케어", "DIVISLAB.NS", "Divi's Laboratories", "DIRECT", "DIVISLAB"),
        ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank", "DIRECT", "HDFCBANK"),
        ("증권·보험", "SBILIFE.NS", "SBI Life Insurance", "DIRECT", "SBILIFE"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel", "DIRECT", "AIRTEL"),
        ("유틸리티·전력", "NTPC.NS", "NTPC Ltd", "DIRECT", "NTPC"),
        ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever", "DIRECT", "HUL"),
        ("화장품·뷰티", "DABUR.NS", "Dabur India", "DIRECT", "DABUR"),
        ("엔터·미디어", "ZEEL.NS", "Zee Entertainment", "DIRECT", "ZEEL"),
        ("해운·물류", "ADANIPORTS.NS", "Adani Ports", "DIRECT", "ADANIPORTS"),
        ("건설·인프라", "LT.NS", "Larsen & Toubro", "DIRECT", "LT"),
        ("기계·로봇", "ABB.NS", "ABB India", "DIRECT", "ABB_IN"),
        ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv", "DIRECT", "BAJAJFINSV"),
        ("소매·유통", "DMART.NS", "Avenue Supermarts", "DIRECT", "DMART"),
        ("제약·CDMO", "SUNPHARMA.NS", "Sun Pharma", "DIRECT", "SUNPHARMA"),
        ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies", "DIRECT", "DIXON"),
        ("게임", "NAZARA.NS", "Nazara Technologies", "DIRECT", "NAZARA"),
        ("항공·여행", "INDIGO.NS", "InterGlobe Aviation", "DIRECT", "INDIGO"),
        ("섬유·의류", "PAGEIND.NS", "Page Industries", "DIRECT", "PAGEIND"),
        ("제지·포장", "JKPAPER.NS", "JK Paper", "DIRECT", "JKPAPER"),
        ("가전·디스플레이", "HAVELLS.NS", "Havells India", "DIRECT", "HAVELLS"),
        ("인프라·리츠", "DLF.NS", "DLF Ltd", "DIRECT", "DLF"),
    ],
}

FALLBACK_DIVIDEND_UNIVERSE = [
    {"ticker": "054800", "yf_ticker": "054800.KQ", "name": "아이디스홀딩스", "market": "KR", "exchange": "KOSDAQ", "sector": "영상보안·지주", "is_preferred": False, "parent_ticker": "054800", "parent_name": "아이디스홀딩스", "is_held": False, "track": "COMMON_CORE", "eval_profile": "HOLDCO_ASSET"},
    {"ticker": "418470", "yf_ticker": "418470.KQ", "name": "KT밀리의서재", "market": "KR", "exchange": "KOSDAQ", "sector": "독서플랫폼", "is_preferred": False, "parent_ticker": "418470", "parent_name": "KT밀리의서재", "is_held": False, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "072870", "yf_ticker": "072870.KQ", "name": "메가스터디", "market": "KR", "exchange": "KOSDAQ", "sector": "교육", "is_preferred": False, "parent_ticker": "072870", "parent_name": "메가스터디", "is_held": False, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "014440", "yf_ticker": "014440.KS", "name": "영보화학", "market": "KR", "exchange": "KOSPI", "sector": "석유화학", "is_preferred": False, "parent_ticker": "014440", "parent_name": "영보화학", "is_held": False, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "049520", "yf_ticker": "049520.KQ", "name": "유아이엘", "market": "KR", "exchange": "KOSDAQ", "sector": "전자부품", "is_preferred": False, "parent_ticker": "049520", "parent_name": "유아이엘", "is_held": True, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "011780", "yf_ticker": "011780.KS", "name": "금호석유", "market": "KR", "exchange": "KOSPI", "sector": "석유화학", "is_preferred": False, "parent_ticker": "011780", "parent_name": "금호석유", "is_held": False, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "011785", "yf_ticker": "011785.KS", "name": "금호석유우", "market": "KR", "exchange": "KOSPI", "sector": "석유화학", "is_preferred": True, "parent_ticker": "011780", "parent_name": "금호석유", "is_held": False, "track": "PREF_SPREAD", "eval_profile": "PREF_SPREAD"},
    {"ticker": "005380", "yf_ticker": "005380.KS", "name": "현대차", "market": "KR", "exchange": "KOSPI", "sector": "자동차", "is_preferred": False, "parent_ticker": "005380", "parent_name": "현대차", "is_held": False, "track": "COMMON_CORE", "eval_profile": "KR_OPERATING"},
    {"ticker": "005385", "yf_ticker": "005385.KS", "name": "현대차우", "market": "KR", "exchange": "KOSPI", "sector": "자동차", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차", "is_held": False, "track": "PREF_SPREAD", "eval_profile": "PREF_SPREAD"},
    {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "exchange": "HKEX", "sector": "해운물류", "is_preferred": False, "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_held": False, "track": "COMMON_CORE", "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "exchange": "HKEX", "sector": "석유·가스", "is_preferred": False, "parent_ticker": "0857.HK", "parent_name": "PetroChina", "is_held": False, "track": "COMMON_CORE", "eval_profile": "HK_HIGH_YIELD"},
    {"ticker": "3988.HK", "yf_ticker": "3988.HK", "name": "Bank of China", "market": "CN", "exchange": "HKEX", "sector": "은행", "is_preferred": False, "parent_ticker": "3988.HK", "parent_name": "Bank of China", "is_held": False, "track": "COMMON_CORE", "eval_profile": "FINANCIAL"},
    {"ticker": "PRU", "yf_ticker": "PRU", "name": "Prudential Financial", "market": "US", "exchange": "NYSE", "sector": "보험·자산운용", "is_preferred": False, "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_held": False, "track": "COMMON_CORE", "eval_profile": "FINANCIAL"},
    {"ticker": "VZ", "yf_ticker": "VZ", "name": "Verizon", "market": "US", "exchange": "NYSE", "sector": "통신", "is_preferred": False, "parent_ticker": "VZ", "parent_name": "Verizon", "is_held": False, "track": "COMMON_CORE", "eval_profile": "US_DIV_GROWTH"},
]

RED_FLAG_WORDS = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "회생", "파산", "불성실공시")

def safe_float(val):
    if val is None:
        return None
    if isinstance(val, (int, float)):
        return None if (math.isnan(val) or math.isinf(val)) else float(val)
    s = re.sub(r"[^0-9.\-]", "", str(val).replace(",", ""))
    if not s or s in ("-", "."):
        return None
    try:
        v = float(s)
        return None if (math.isnan(v) or math.isinf(v)) else v
    except Exception:
        return None

def fmt_num(val, suffix="", dec=2, signed=False):
    if val is None:
        return "N/A"
    fmt = f"{{:{'+' if signed else ''}.{dec}f}}"
    return f"{fmt.format(val)}{suffix}"

# ==============================================================================
# 3. 공시 의미 분류기 & 프로필별 28.0점 채점기
# ==============================================================================
def classify_dart_event(title):
    t = title.strip()
    is_amendment = "[기재정정]" in t or "[첨부정정]" in t
    is_subsidiary = "자회사의 주요경영사항" in t
    if any(w in t for w in RED_FLAG_WORDS):
        return {"event_type": "RED_FLAG", "base_weight": 0.0, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "공개매수" in t:
        return {"event_type": "TENDER_OFFER", "base_weight": 4.0, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "소각" in t:
        return {"event_type": "SHARE_CANCELLATION", "base_weight": 4.0, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "기업가치제고" in t or "밸류업" in t:
        return {"event_type": "VALUE_UP_PLAN", "base_weight": 3.5, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "자기주식취득" in t and "해지" not in t:
        return {"event_type": "BUYBACK_TRUST_OR_DIRECT", "base_weight": 3.2, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "자기주식" in t and "해지" in t:
        return {"event_type": "BUYBACK_TRUST_TERMINATION", "base_weight": 1.5, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "대량보유" in t:
        return {"event_type": "MAJOR_STAKE_5PCT", "base_weight": 2.4, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "배당" in t:
        return {"event_type": "DIVIDEND_RECORD_OR_DECISION", "base_weight": 2.2, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "단일판매" in t or "공급계약" in t:
        return {"event_type": "MAJOR_CONTRACT", "base_weight": 2.0, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    if "합병" in t or "분할" in t:
        return {"event_type": "MERGER_SPLIT", "base_weight": 2.2, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}
    return {"event_type": "ROUTINE_FILING", "base_weight": 0.0, "is_amendment": is_amendment, "is_subsidiary": is_subsidiary}

def score_fundamental_and_catalyst(per=None, pbr=None, roe=None, div_y=None, ret_1m=None, ret_6m=None,
                                   catalyst_pts=0.0, has_red_flag=False, eval_profile="KR_OPERATING"):
    if has_red_flag:
        return 0.0, {"reason": "RED_FLAG_DISQUALIFIED"}, "Red Flag 공시 감점(0.0점)"

    reasons = []
    missing = []

    if eval_profile == "HOLDCO_ASSET":
        pbr_cap, per_cap, div_cap, roe_cap, mom_cap = 7.5, 3.0, 6.5, 4.0, 3.0
    elif eval_profile == "FINANCIAL":
        pbr_cap, per_cap, div_cap, roe_cap, mom_cap = 7.0, 3.5, 7.0, 3.5, 3.0
    else:
        pbr_cap, per_cap, div_cap, roe_cap, mom_cap = 6.0, 4.0, 7.0, 4.0, 3.0

    pbr_pts = 0.0
    if pbr is not None and pbr > 0:
        ratio = 1.0 if pbr <= 0.35 else (0.8 if pbr <= 0.60 else (0.55 if pbr <= 1.00 else (0.25 if pbr <= 1.80 else 0.0)))
        pbr_pts = round(pbr_cap * ratio, 1)
        reasons.append(f"PBR {pbr:.2f}x({pbr_pts:.1f})")
    else:
        missing.append("PBR")

    per_pts = 0.0
    if per is not None and per > 0:
        ratio = 1.0 if per <= 7.0 else (0.75 if per <= 11.0 else (0.45 if per <= 16.0 else (0.20 if per <= 25.0 else 0.0)))
        per_pts = round(per_cap * ratio, 1)
        reasons.append(f"PER {per:.1f}x({per_pts:.1f})")
    else:
        missing.append("PER")

    div_pts = 0.0
    if div_y is not None and div_y > 0:
        div_pts = round(min(div_cap, div_y * (div_cap / 6.1)), 1)
        reasons.append(f"배당 {div_y:.2f}%({div_pts:.1f})")
    else:
        missing.append("배당")

    roe_pts = 0.0
    if roe is not None and roe > 0:
        roe_pts = round(min(roe_cap, roe * (roe_cap / 16.0)), 1)
        reasons.append(f"ROE {roe:.1f}%({roe_pts:.1f})")
    else:
        missing.append("ROE")

    mom_pts = 0.0
    if ret_1m is not None and ret_6m is not None:
        if ret_1m > 0 and ret_6m > 0:
            mom_pts = mom_cap
        elif ret_1m > 0 or ret_6m > 5.0:
            mom_pts = round(mom_cap * 0.73, 1)
        elif ret_1m < -10.0 and ret_6m < -15.0:
            mom_pts = round(mom_cap * 0.10, 1)
        else:
            mom_pts = round(mom_cap * 0.40, 1)
        reasons.append(f"추세 1M {ret_1m:+.1f}%/6M {ret_6m:+.1f}%({mom_pts:.1f})")
    else:
        missing.append("추세")

    cat_pts = round(min(4.0, max(0.0, catalyst_pts)), 1)
    if cat_pts > 0:
        reasons.append(f"검증촉매 +{cat_pts:.1f}")

    total = round(min(28.0, pbr_pts + per_pts + div_pts + roe_pts + mom_pts + cat_pts), 1)
    breakdown = {
        "eval_profile": eval_profile,
        "pbr_pts": pbr_pts, "per_pts": per_pts, "div_pts": div_pts,
        "roe_pts": roe_pts, "mom_pts": mom_pts, "cat_pts": cat_pts,
        "max_possible": 28.0, "missing_fields": missing,
    }
    proof_str = f"[{eval_profile}] " + (" · ".join(reasons) if reasons else "데이터 부족")
    if missing:
        proof_str += f" [결측:{','.join(missing)}]"
    return total, breakdown, proof_str

# ==============================================================================
# 4. [1/5] 7대 거시지표 수집 (가상 시계열·고정값 폐지 / OBSERVED·STALE·UNAVAILABLE 분리)
# ==============================================================================
def fetch_treasury_csv_series(curve_type="daily_treasury_yield_curve"):
    rows = []
    cur_yr = NOW_DT.year
    for yr in (cur_yr - 1, cur_yr):
        url = f"{TREASURY_CSV_BASE}/{yr}/all?type={curve_type}&field_tdr_date_value={yr}&page&_format=csv"
        try:
            r = session.get(url, timeout=12)
            if r.status_code == 200 and "Date" in r.text[:250]:
                rows.append(pd.read_csv(io.StringIO(r.text)))
        except Exception:
            pass
    if not rows:
        return pd.DataFrame()
    full = pd.concat(rows, ignore_index=True)
    full["Date_dt"] = pd.to_datetime(full["Date"], errors="coerce")
    return full.dropna(subset=["Date_dt"]).sort_values("Date_dt").drop_duplicates("Date_dt").reset_index(drop=True)

def fetch_fred_csv(series_id):
    url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    try:
        r = session.get(url, timeout=12)
        if r.status_code != 200:
            return pd.DataFrame(), f"HTTP_{r.status_code}"
        df = pd.read_csv(io.StringIO(r.text))
        if len(df.columns) < 2:
            return pd.DataFrame(), "INVALID_CSV_COLS"
        df = df.iloc[:, :2].copy()
        df.columns = ["DATE", "VAL"]
        df["Date_dt"] = pd.to_datetime(df["DATE"], errors="coerce")
        df["VAL"] = pd.to_numeric(df["VAL"], errors="coerce")
        df = df.dropna(subset=["Date_dt", "VAL"]).sort_values("Date_dt").drop_duplicates("Date_dt").reset_index(drop=True)
        if df.empty:
            return pd.DataFrame(), "EMPTY_VALID_ROWS"
        return df, "OK"
    except Exception as e:
        return pd.DataFrame(), f"ERR:{type(e).__name__}"

def _calc_deltas_by_date(df_series, max_stale_days=10):
    if df_series is None or df_series.empty:
        return {"status": "UNAVAILABLE", "date": "N/A", "latest": None, "d1": None, "w1": None, "m1": None, "m6": None}

    latest_row = df_series.iloc[-1]
    latest_dt = latest_row["Date_dt"]
    cur_val = float(latest_row["VAL"])
    age_days = (NOW_DT.replace(tzinfo=None) - latest_dt.to_pydatetime()).days
    status = "OBSERVED" if age_days <= max_stale_days else "STALE"

    def _lookup_lag(target_days, tolerance_days):
        target_dt = latest_dt - timedelta(days=target_days)
        cand = df_series[df_series["Date_dt"] <= target_dt]
        if cand.empty:
            return None
        ref_row = cand.iloc[-1]
        if (target_dt - ref_row["Date_dt"]).days > tolerance_days:
            return None
        return round(cur_val - float(ref_row["VAL"]), 2)

    return {
        "status": status,
        "date": latest_dt.strftime("%Y-%m-%d"),
        "latest": round(cur_val, 2),
        "d1": _lookup_lag(1, 5),
        "w1": _lookup_lag(7, 7),
        "m1": _lookup_lag(30, 10),
        "m6": _lookup_lag(182, 15),
    }

def collect_fred_macro():
    ust_nom = fetch_treasury_csv_series("daily_treasury_yield_curve")
    ust_real = fetch_treasury_csv_series("daily_treasury_real_yield_curve")
    try:
        vix_hist = yf.Ticker("^VIX").history(period="9mo")
    except Exception:
        vix_hist = pd.DataFrame()

    macro_items = []

    def _build_fred_only(label, sid, unit, max_stale=10):
        df, err = fetch_fred_csv(sid)
        stats = _calc_deltas_by_date(df, max_stale_days=max_stale)
        src_note = f"FRED · {stats['status']}" if stats["status"] != "UNAVAILABLE" else f"UNAVAILABLE({err})"
        return {
            "name": label, "series_id": sid, "source_status": src_note,
            "date": stats["date"], "unit": unit,
            "latest": stats["latest"], "d1": stats["d1"], "w1": stats["w1"], "m1": stats["m1"], "m6": stats["m6"],
        }

    macro_items.append(_build_fred_only("하이일드 스프레드", "BAMLH0A0HYM2", "%p", max_stale=7))
    macro_items.append(_build_fred_only("하이일드 실효수익률", "BAMLH0A0HYM2EY", "%", max_stale=7))

    df_vix, err_vix = fetch_fred_csv("VIXCLS")
    if not df_vix.empty:
        st_vix = _calc_deltas_by_date(df_vix, max_stale_days=7)
        vix_src = f"FRED · {st_vix['status']}"
    elif not vix_hist.empty:
        s = vix_hist["Close"].dropna()
        df_yv = pd.DataFrame({"Date_dt": pd.to_datetime(s.index).tz_localize(None), "VAL": s.values})
        st_vix = _calc_deltas_by_date(df_yv, max_stale_days=7)
        vix_src = f"YF(^VIX) · {st_vix['status']}"
    else:
        st_vix = {"status": "UNAVAILABLE", "date": "N/A", "latest": None, "d1": None, "w1": None, "m1": None, "m6": None}
        vix_src = f"UNAVAILABLE({err_vix})"
    macro_items.append({
        "name": "VIX 변동성 지수", "series_id": "VIXCLS", "source_status": vix_src,
        "date": st_vix["date"], "unit": "pt",
        "latest": st_vix["latest"], "d1": st_vix["d1"], "w1": st_vix["w1"], "m1": st_vix["m1"], "m6": st_vix["m6"],
    })

    df_sp, err_sp = fetch_fred_csv("T10Y2Y")
    if not df_sp.empty:
        st_sp = _calc_deltas_by_date(df_sp, max_stale_days=7)
        sp_src = f"FRED · {st_sp['status']}"
    elif not ust_nom.empty and "10 Yr" in ust_nom.columns and "2 Yr" in ust_nom.columns:
        df_usp = pd.DataFrame({
            "Date_dt": ust_nom["Date_dt"],
            "VAL": pd.to_numeric(ust_nom["10 Yr"], errors="coerce") - pd.to_numeric(ust_nom["2 Yr"], errors="coerce"),
        }).dropna()
        st_sp = _calc_deltas_by_date(df_usp, max_stale_days=7)
        sp_src = f"미 재무부 · {st_sp['status']}"
    else:
        st_sp = {"status": "UNAVAILABLE", "date": "N/A", "latest": None, "d1": None, "w1": None, "m1": None, "m6": None}
        sp_src = f"UNAVAILABLE({err_sp})"
    macro_items.append({
        "name": "장단기 금리차 10Y-2Y", "series_id": "T10Y2Y", "source_status": sp_src,
        "date": st_sp["date"], "unit": "%p",
        "latest": st_sp["latest"], "d1": st_sp["d1"], "w1": st_sp["w1"], "m1": st_sp["m1"], "m6": st_sp["m6"],
    })

    df_dgs10, err_10 = fetch_fred_csv("DGS10")
    if not df_dgs10.empty:
        st_10 = _calc_deltas_by_date(df_dgs10, max_stale_days=7)
        y10_src = f"FRED · {st_10['status']}"
    elif not ust_nom.empty and "10 Yr" in ust_nom.columns:
        df_u10 = pd.DataFrame({"Date_dt": ust_nom["Date_dt"], "VAL": pd.to_numeric(ust_nom["10 Yr"], errors="coerce")}).dropna()
        st_10 = _calc_deltas_by_date(df_u10, max_stale_days=7)
        y10_src = f"미 재무부 · {st_10['status']}"
    else:
        st_10 = {"status": "UNAVAILABLE", "date": "N/A", "latest": None, "d1": None, "w1": None, "m1": None, "m6": None}
        y10_src = f"UNAVAILABLE({err_10})"
    macro_items.append({
        "name": "미국채 10년물 명목금리", "series_id": "DGS10", "source_status": y10_src,
        "date": st_10["date"], "unit": "%",
        "latest": st_10["latest"], "d1": st_10["d1"], "w1": st_10["w1"], "m1": st_10["m1"], "m6": st_10["m6"],
    })

    df_tips, err_tips = fetch_fred_csv("DFII10")
    if not df_tips.empty:
        st_tips = _calc_deltas_by_date(df_tips, max_stale_days=7)
        tips_src = f"FRED · {st_tips['status']}"
    elif not ust_real.empty and "10 Yr" in ust_real.columns:
        df_ur10 = pd.DataFrame({"Date_dt": ust_real["Date_dt"], "VAL": pd.to_numeric(ust_real["10 Yr"], errors="coerce")}).dropna()
        st_tips = _calc_deltas_by_date(df_ur10, max_stale_days=7)
        tips_src = f"미 재무부(TIPS) · {st_tips['status']}"
    else:
        st_tips = {"status": "UNAVAILABLE", "date": "N/A", "latest": None, "d1": None, "w1": None, "m1": None, "m6": None}
        tips_src = f"UNAVAILABLE({err_tips})"
    macro_items.append({
        "name": "미국채 10년물 실질금리 TIPS", "series_id": "DFII10", "source_status": tips_src,
        "date": st_tips["date"], "unit": "%",
        "latest": st_tips["latest"], "d1": st_tips["d1"], "w1": st_tips["w1"], "m1": st_tips["m1"], "m6": st_tips["m6"],
    })

    macro_items.append(_build_fred_only("시카고연준 금융상황지수", "NFCI", "idx", max_stale=14))

    for it in macro_items:
        val = it["latest"]
        sid = it["series_id"]
        if val is None:
            it["regime"] = "[RED:데이터미수신(N/A)]"
        elif sid == "BAMLH0A0HYM2":
            it["regime"] = "[GREEN:신용안정]" if val < 3.8 else ("[PURPLE:신용경계]" if val < 5.0 else "[RED:신용경색경보]")
        elif sid == "BAMLH0A0HYM2EY":
            it["regime"] = "[BLUE:적정수익률밴드]" if val < 8.0 else "[RED:조달금리부담]"
        elif sid == "VIXCLS":
            it["regime"] = "[GREEN:저변동성안정]" if val < 18.0 else ("[PURPLE:변동성확대]" if val < 25.0 else "[RED:공포국면]")
        elif sid == "T10Y2Y":
            it["regime"] = "[GREEN:정상우상향]" if val > 0.15 else ("[PURPLE:플래트닝변곡]" if val >= -0.1 else "[RED:장단기역전]")
        elif sid == "DGS10":
            it["regime"] = "[BLUE:중립금리밴드]" if val < 4.5 else "[RED:고금리압박]"
        elif sid == "DFII10":
            it["regime"] = "[BLUE:실질금리안정]" if val < 2.2 else "[PURPLE:실질금리긴축]"
        elif sid == "NFCI":
            it["regime"] = "[GREEN:금융여건완화]" if val < 0 else "[RED:금융여건긴축]"

    return macro_items

# ==============================================================================
# 5. OpenDART · SEC CIK 매핑 · 실시간 시세 수집기
# ==============================================================================
def load_dart_corp_codes():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_file = os.path.join(CACHE_DIR, f"dart_corps_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    if not DART_API_KEY:
        return {}
    try:
        r = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        zf = zipfile.ZipFile(io.BytesIO(r.content))
        xml_data = zf.read(zf.namelist()[0])
        root = ET.fromstring(xml_data)
        mapping = {}
        for item in root.findall("list"):
            sc = (item.findtext("stock_code") or "").strip()
            cc = (item.findtext("corp_code") or "").strip()
            if len(sc) == 6 and cc:
                mapping[sc] = cc
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(mapping, f)
        return mapping
    except Exception:
        return {}

def load_sec_ticker_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_file = os.path.join(CACHE_DIR, f"sec_tickers_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    try:
        r = session.get(SEC_TICKERS_URL, headers=SEC_HEADERS, timeout=15).json()
        tkr_map = {}
        for _, v in r.items():
            t = str(v.get("ticker", "")).upper().strip()
            cik = str(v.get("cik_str", "")).zfill(10)
            if t:
                tkr_map[t] = {"cik": cik, "title": v.get("title", t)}
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump(tkr_map, f)
        return tkr_map
    except Exception:
        return {}

def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20):
    if not DART_API_KEY or not corp_code:
        return []
    try:
        res = session.get(
            f"{DART_API_BASE}/list.json",
            params={"crtfc_key": DART_API_KEY, "corp_code": corp_code, "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count},
            timeout=10,
        ).json()
        if res.get("status") != "000":
            return []
        out = []
        for d in (res.get("list") or []):
            rnm = (d.get("report_nm") or "").strip()
            rdt = (d.get("rcept_dt") or "").strip()
            rno = (d.get("rcept_no") or "").strip()
            cls = classify_dart_event(rnm)
            out.append({
                "date": rdt,
                "title": rnm,
                "doc_id": rno,
                "url": f"{DART_VIEW_BASE}{rno}" if rno else "",
                "event_type": cls["event_type"],
                "base_weight": cls["base_weight"],
                "is_amendment": cls["is_amendment"],
                "is_subsidiary": cls["is_subsidiary"],
                "is_red_flag": cls["event_type"] == "RED_FLAG",
                "is_scored_catalyst": cls["base_weight"] > 0.0,
            })
        return out
    except Exception:
        return []

def fetch_kr_realtime(stock_code):
    res = {"price": None, "chg_1d_pct": None, "per": None, "pbr": None, "div_yield_pct": None, "market_status": "UNAVAILABLE"}
    try:
        b = session.get(f"{NAVER_M_BASE}/{stock_code}/basic", timeout=6).json()
        res["price"] = safe_float(b.get("closePrice"))
        res["chg_1d_pct"] = safe_float(b.get("fluctuationsRatio"))
        res["market_status"] = b.get("marketStatus") or "KRX"
    except Exception:
        pass
    try:
        integ = session.get(f"{NAVER_M_BASE}/{stock_code}/integration", timeout=6).json()
        for item in (integ.get("totalInfos") or []):
            code = item.get("code")
            val = safe_float(item.get("value"))
            if code == "per" and val is not None:
                res["per"] = val
            elif code == "pbr" and val is not None:
                res["pbr"] = val
            elif code == "dividendYieldRatio" and val is not None:
                res["div_yield_pct"] = val
    except Exception:
        pass
    return res

def fetch_yf_single(yf_ticker):
    out = {
        "price": None, "asof_date": "N/A", "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None, "dd_52w_pct": None,
        "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None, "avg_vol_20d": None
    }
    if not yf_ticker:
        return out
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="1y", auto_adjust=True)
        if not hist.empty and len(hist) >= 2:
            closes = hist["Close"].dropna()
            vols = hist["Volume"].dropna() if "Volume" in hist else pd.Series(dtype=float)
            idx_dt = pd.to_datetime(closes.index).tz_localize(None)
            c_now = float(closes.iloc[-1])
            dt_now = idx_dt[-1]
            out["price"] = round(c_now, 2)
            out["asof_date"] = dt_now.strftime("%Y-%m-%d")
            out["chg_1d_pct"] = round((c_now / float(closes.iloc[-2]) - 1) * 100, 2)
            if not vols.empty:
                out["avg_vol_20d"] = int(vols.tail(20).mean())

            def _ret_days(days):
                t_dt = dt_now - timedelta(days=days)
                sub = closes[idx_dt <= t_dt]
                if sub.empty:
                    return None
                return round((c_now / float(sub.iloc[-1]) - 1) * 100, 2)

            out["ret_1w_pct"] = _ret_days(7)
            out["ret_1m_pct"] = _ret_days(30)
            out["ret_6m_pct"] = _ret_days(182)
            hi_52w = float(closes.max())
            if hi_52w > 0:
                out["dd_52w_pct"] = round((c_now / hi_52w - 1) * 100, 2)

        info = tk.info or {}
        out["per"] = safe_float(info.get("trailingPE") or info.get("forwardPE"))
        out["pbr"] = safe_float(info.get("priceToBook"))
        roe = safe_float(info.get("returnOnEquity"))
        if roe is not None:
            out["roe_pct"] = round(roe * 100 if abs(roe) < 3 else roe, 2)
        dy = safe_float(info.get("dividendYield"))
        if dy is not None:
            out["div_yield_pct"] = round(dy * 100 if dy < 0.35 else dy, 2)
    except Exception:
        pass
    return out

# ==============================================================================
# 6. [2/5] 글로벌 10개 권역 ETF & 8개국 30업종 추세·상대강도 매트릭스
# ==============================================================================
def collect_region_etfs():
    def _one(etf):
        m = fetch_yf_single(etf["ticker"])
        if m["price"] is None:
            trend = "[RED:데이터부족]"
        elif (m["ret_1m_pct"] or -1) > 0 and (m["ret_6m_pct"] or -1) > 0:
            trend = "[GREEN:강세정배열]"
        elif (m["ret_1m_pct"] or -1) > 0 or (m["ret_6m_pct"] or -1) > 0:
            trend = "[PURPLE:단기반등/혼조]"
        else:
            trend = "[RED:하락추세]"
        return {
            "region": etf["region"], "ticker": etf["ticker"], "name": etf["name"],
            "asof_date": m["asof_date"], "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"], "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": m["ret_1m_pct"], "ret_6m_pct": m["ret_6m_pct"], "trend": trend,
        }
    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_one, REGION_ETFS))

def collect_country_sector_leaders():
    all_tickers = list(COUNTRY_BENCHMARKS.values())
    for c_rows in COUNTRY_SECTOR_LEADERS.values():
        for _, tkr, _, _, _ in c_rows:
            if tkr:
                all_tickers.append(tkr)

    batch_df = yf.download(list(set(all_tickers)), period="1y", group_by="ticker", progress=False, threads=True, auto_adjust=True)

    def _extract_series(tkr):
        if not tkr:
            return pd.Series(dtype=float)
        try:
            s = batch_df[tkr]["Close"].dropna() if isinstance(batch_df.columns, pd.MultiIndex) else batch_df["Close"].dropna()
            if not s.empty:
                return s
        except Exception:
            pass
        try:
            h = yf.Ticker(tkr).history(period="1y", auto_adjust=True)
            return h["Close"].dropna() if not h.empty else pd.Series(dtype=float)
        except Exception:
            return pd.Series(dtype=float)

    def _calc_series_metrics(s):
        if s.empty or len(s) < 5:
            return None
        idx_dt = pd.to_datetime(s.index).tz_localize(None)
        c_now = float(s.iloc[-1])
        dt_now = idx_dt[-1]

        def _lag_ret(days):
            sub = s[idx_dt <= (dt_now - timedelta(days=days))]
            return round((c_now / float(sub.iloc[-1]) - 1) * 100, 2) if not sub.empty else None

        r1d = round((c_now / float(s.iloc[-2]) - 1) * 100, 2) if len(s) >= 2 else None
        r1w = _lag_ret(7)
        r1m = _lag_ret(30)
        r6m = _lag_ret(182)
        ma20 = float(s.tail(20).mean())
        ma60 = float(s.tail(60).mean()) if len(s) >= 60 else ma20
        hi52 = float(s.max())
        dd52 = round((c_now / hi52 - 1) * 100, 2) if hi52 > 0 else 0.0
        return {
            "asof": dt_now.strftime("%Y-%m-%d"), "price": round(c_now, 2),
            "r1d": r1d, "r1w": r1w, "r1m": r1m, "r6m": r6m,
            "ma20_gap": (c_now / ma20 - 1) * 100,
            "ma60_gap": (c_now / ma60 - 1) * 100,
            "dd52": dd52,
        }

    bench_metrics = {c: _calc_series_metrics(_extract_series(bt)) for c, bt in COUNTRY_BENCHMARKS.items()}

    country_summaries = []
    sector_matrix = {sec: {"sector": sec} for sec, _, _, _, _ in COUNTRY_SECTOR_LEADERS["KR"]}
    sector_agg = {sec: {"rel_1m": [], "rel_6m": [], "pos_cnt": 0, "valid_cnt": 0} for sec in sector_matrix}
    country_top_picks = {}

    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        b_m = bench_metrics.get(country) or {}
        b_1m = b_m.get("r1m") or 0.0
        b_6m = b_m.get("r6m") or 0.0

        c_scores, c_1m, c_6m = [], [], []
        strong_cnt, hold_cnt, trim_cnt, weak_cnt, unavail_cnt = 0, 0, 0, 0, 0
        c_candidates = []

        for sector, tkr, name, map_type, issuer_grp in rows:
            if map_type == "UNAVAILABLE" or not tkr:
                sector_matrix[sector][country] = f"{name} ([PURPLE:슬롯미배정])"
                unavail_cnt += 1
                continue

            m = _calc_series_metrics(_extract_series(tkr))
            if m is None:
                sector_matrix[sector][country] = f"{name} ([PURPLE:N/A · 시세부족])"
                unavail_cnt += 1
                continue

            r1m = m["r1m"] if m["r1m"] is not None else 0.0
            r6m = m["r6m"] if m["r6m"] is not None else 0.0
            rel_1m = round(r1m - b_1m, 2)
            rel_6m = round(r6m - b_6m, 2)

            pts = 10.0
            pts += min(7.0, max(-5.0, r6m * 0.20))
            pts += min(5.0, max(-4.0, r1m * 0.30))
            pts += min(3.0, max(-2.0, rel_1m * 0.25))
            pts += 3.0 if (m["ma20_gap"] > 0 and m["ma60_gap"] > 0) else (1.2 if m["ma60_gap"] > 0 else -1.8)
            pts += 2.0 if m["dd52"] > -8.0 else (0.5 if m["dd52"] > -18.0 else -1.5)
            trend_sc = round(min(30.0, max(0.0, pts)), 1)

            c_scores.append(trend_sc)
            c_1m.append(r1m)
            c_6m.append(r6m)

            sector_agg[sector]["rel_1m"].append(rel_1m)
            sector_agg[sector]["rel_6m"].append(rel_6m)
            sector_agg[sector]["valid_cnt"] += 1
            if r1m > 0:
                sector_agg[sector]["pos_cnt"] += 1

            px_badge = " [프록시]" if map_type == "PROXY" else ""
            if trend_sc >= 22.0:
                tag = f"[GREEN:추세 {trend_sc:.1f}/30 · 강세]"
                strong_cnt += 1
            elif trend_sc >= 15.0:
                tag = f"[BLUE:추세 {trend_sc:.1f}/30 · 양호]"
                hold_cnt += 1
            elif trend_sc >= 9.0:
                tag = f"[PURPLE:추세 {trend_sc:.1f}/30 · 중립]"
                trim_cnt += 1
            else:
                tag = f"[RED:추세 {trend_sc:.1f}/30 · 약세]"
                weak_cnt += 1

            sector_matrix[sector][country] = f"{name}{px_badge} ({tag})"
            c_candidates.append({
                "country": country, "sector": sector, "ticker": tkr, "name": name,
                "map_type": map_type, "issuer_group": issuer_grp, "asof": m["asof"],
                "r1w": m["r1w"], "r1m": r1m, "r6m": r6m, "rel_1m": rel_1m, "trend_score": trend_sc,
            })

        c_candidates.sort(key=lambda x: x["trend_score"], reverse=True)
        country_top_picks[country] = c_candidates[:3]

        country_summaries.append({
            "country": country,
            "benchmark": COUNTRY_BENCHMARKS[country],
            "bench_1m_pct": b_m.get("r1m"),
            "valid_count": len(c_scores),
            "unavailable_count": unavail_cnt,
            "avg_trend_score": round(sum(c_scores) / len(c_scores), 1) if c_scores else None,
            "avg_1m_pct": round(sum(c_1m) / len(c_1m), 2) if c_1m else None,
            "avg_6m_pct": round(sum(c_6m) / len(c_6m), 2) if c_6m else None,
            "strong_cnt": strong_cnt, "good_cnt": hold_cnt, "neutral_cnt": trim_cnt, "weak_cnt": weak_cnt,
        })

    sector_rankings = []
    for sec, agg in sector_agg.items():
        vc = agg["valid_cnt"]
        if vc == 0:
            continue
        avg_rel_1m = round(sum(agg["rel_1m"]) / vc, 2)
        avg_rel_6m = round(sum(agg["rel_6m"]) / vc, 2)
        breadth_pct = round(agg["pos_cnt"] / vc * 100, 1)
        sector_rankings.append({
            "sector": sec, "valid_markets": vc,
            "avg_excess_1m_pct": avg_rel_1m, "avg_excess_6m_pct": avg_rel_6m,
            "positive_breadth_pct": breadth_pct,
        })
    sector_rankings.sort(key=lambda x: x["avg_excess_1m_pct"], reverse=True)
    sector_top10 = sector_rankings[:10]
    sector_bottom10 = list(reversed(sector_rankings[-10:]))

    return country_summaries, list(sector_matrix.values()), sector_top10, sector_bottom10, country_top_picks

# ==============================================================================
# 7. [3/5] 코어·관찰 8종목 & 배당성장 워치리스트 로더 + 보통주/우선주 분리 엔진
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _one(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_single(meta["yf_ticker"])
        if yf_m["price"] is None:
            alt = f"{sc}.KQ" if meta["yf_ticker"].endswith(".KS") else f"{sc}.KS"
            yf_m = fetch_yf_single(alt)

        price = rt["price"] or yf_m["price"]
        per = rt["per"] or yf_m["per"]
        pbr = rt["pbr"] or yf_m["pbr"]
        div_y = rt["div_yield_pct"] if rt["div_yield_pct"] is not None else yf_m["div_yield_pct"]
        roe = yf_m["roe_pct"]

        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        scored_events = [d for d in disc if d["is_scored_catalyst"] and d["date"] >= D30_STR]

        cat_pts = scored_events[0]["base_weight"] if scored_events else 0.0

        sc28, breakdown, proof = score_fundamental_and_catalyst(
            per=per, pbr=pbr, roe=roe, div_y=div_y,
            ret_1m=yf_m["ret_1m_pct"], ret_6m=yf_m["ret_6m_pct"],
            catalyst_pts=cat_pts, has_red_flag=len(red_flags) > 0,
            eval_profile="KR_OPERATING"
        )

        latest_f = disc[0] if disc else None
        scored_f = scored_events[0] if scored_events else None
        return {
            "ticker": sc, "name": meta["name"], "role": meta["role"], "is_held": meta["is_held"],
            "weight_band": meta["weight_band"], "track": meta["track"],
            "price": price, "chg_1d_pct": rt["chg_1d_pct"] or yf_m["chg_1d_pct"],
            "per": per, "pbr": pbr, "roe_pct": roe, "div_yield_pct": div_y,
            "score_28": sc28, "score_breakdown": breakdown, "score_proof": proof,
            "has_red_flag": len(red_flags) > 0,
            "latest_filing": f"{latest_f['date']} · {latest_f['title']} (doc_id:{latest_f['doc_id']})" if latest_f else "최근 90일 공시 없음",
            "scored_event": f"{scored_f['date']} · {scored_f['title']} (doc_id:{scored_f['doc_id']}, +{cat_pts:.1f}점)" if scored_f else "검증된 30일 촉매 없음 (0.0점)",
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_one, CORE_WATCH_UNIVERSE.items()))

def load_watchlist_with_audit():
    loaded_file = "BUILTIN_FALLBACK"
    raw_bytes = b""
    cfg = {}
    raw_stocks = []

    for fname in WATCHLIST_CANDIDATES:
        if os.path.exists(fname):
            with open(fname, "rb") as f:
                raw_bytes = f.read()
            cfg = json.loads(raw_bytes.decode("utf-8"))
            raw_stocks = cfg.get("stocks") or cfg.get("dividend_growth_universe") or []
            loaded_file = fname
            break

    if not raw_stocks:
        raw_stocks = list(FALLBACK_DIVIDEND_UNIVERSE)
        raw_bytes = json.dumps(raw_stocks, ensure_ascii=False).encode("utf-8")

    sha256_short = hashlib.sha256(raw_bytes).hexdigest()[:16]
    market_counts = {}
    exchange_counts = {}
    pref_cnt = 0
    held_cnt = 0
    parent_set = set()

    for s in raw_stocks:
        mkt = s.get("market", "UNKNOWN")
        exch = s.get("exchange", "UNKNOWN")
        market_counts[mkt] = market_counts.get(mkt, 0) + 1
        exchange_counts[exch] = exchange_counts.get(exch, 0) + 1
        if s.get("is_preferred") or s.get("track") == "PREF_SPREAD":
            pref_cnt += 1
        if s.get("is_held"):
            held_cnt += 1
        parent_set.add(s.get("parent_ticker") or s.get("ticker"))

    declared_total = cfg.get("total_tickers")
    declared_parents = cfg.get("unique_parent_groups")
    header_mismatch_notes = []
    if declared_total is not None and declared_total != len(raw_stocks):
        header_mismatch_notes.append(f"total_tickers(선언:{declared_total} vs 실제:{len(raw_stocks)})")
    if declared_parents is not None and declared_parents != len(parent_set):
        header_mismatch_notes.append(f"unique_parent_groups(선언:{declared_parents} vs 실제:{len(parent_set)})")

    audit_meta = {
        "source_file": loaded_file,
        "schema_version": cfg.get("schema_version", "N/A"),
        "input_sha256": sha256_short,
        "input_count": len(raw_stocks),
        "common_input_count": len(raw_stocks) - pref_cnt,
        "preferred_input_count": pref_cnt,
        "held_overlap_count": held_cnt,
        "unique_parent_groups_actual": len(parent_set),
        "market_breakdown": market_counts,
        "exchange_breakdown": exchange_counts,
        "header_audit_note": ", ".join(header_mismatch_notes) if header_mismatch_notes else "헤더·배열 일치",
    }
    return raw_stocks, audit_meta

def build_dividend_separated(code_to_corp):
    raw_stocks, audit_meta = load_watchlist_with_audit()

    existing_tickers = {s["ticker"] for s in raw_stocks}
    extra_parents = []
    for s in raw_stocks:
        if s.get("is_preferred") or s.get("track") == "PREF_SPREAD":
            p_tkr = s.get("parent_ticker")
            if p_tkr and p_tkr not in existing_tickers:
                existing_tickers.add(p_tkr)
                extra_parents.append({
                    "ticker": p_tkr,
                    "yf_ticker": f"{p_tkr}.KS" if len(p_tkr) == 6 else p_tkr,
                    "name": s.get("parent_name") or f"{p_tkr}(보통주)",
                    "market": s.get("market", "KR"),
                    "sector": s.get("sector", ""),
                    "is_preferred": False,
                    "parent_ticker": p_tkr,
                    "eval_profile": "KR_OPERATING",
                    "_parent_lookup_only": True,
                })

    eval_pool = raw_stocks + extra_parents

    def _eval_one(s):
        tkr = s["ticker"]
        mkt = s.get("market", "KR")
        yf_t = s.get("yf_ticker") or (f"{tkr}.KS" if mkt == "KR" and len(tkr) == 6 else tkr)
        if mkt == "KR" and len(tkr) == 6:
            rt = fetch_kr_realtime(tkr)
            ym = fetch_yf_single(yf_t)
            if ym["price"] is None:
                ym = fetch_yf_single(f"{tkr}.KQ")
            price = rt["price"] or ym["price"]
            per = rt["per"] or ym["per"]
            pbr = rt["pbr"] or ym["pbr"]
            div_y = rt["div_yield_pct"] if rt["div_yield_pct"] is not None else ym["div_yield_pct"]
            roe = ym["roe_pct"]
            disc = fetch_dart_disclosures(code_to_corp.get(tkr, ""), bgn_de=D30_STR, page_count=10)
            has_rf = any(d["is_red_flag"] for d in disc)
            cat_ev = next((d for d in disc if d["is_scored_catalyst"]), None)
        else:
            ym = fetch_yf_single(yf_t)
            price, per, pbr, div_y, roe = ym["price"], ym["per"], ym["pbr"], ym["div_yield_pct"], ym["roe_pct"]
            has_rf, cat_ev = False, None

        return {
            **s,
            "price": price, "per": per, "pbr": pbr, "roe_pct": roe, "div_yield_pct": div_y,
            "ret_1w_pct": ym["ret_1w_pct"], "ret_1m_pct": ym["ret_1m_pct"], "ret_6m_pct": ym["ret_6m_pct"],
            "avg_vol_20d": ym["avg_vol_20d"], "has_red_flag": has_rf, "cat_event": cat_ev,
        }

    with ThreadPoolExecutor(max_workers=10) as ex:
        evaluated = list(ex.map(_eval_one, eval_pool))

    by_ticker = {r["ticker"]: r for r in evaluated}
    common_ranked = []
    pref_spread_table = []
    missing_rows = []

    for r in evaluated:
        if r.get("_parent_lookup_only"):
            continue
        if r["price"] is None:
            missing_rows.append({"ticker": r["ticker"], "name": r["name"], "reason": "시세미수신"})
            continue
        if r["has_red_flag"]:
            missing_rows.append({"ticker": r["ticker"], "name": r["name"], "reason": "RED_FLAG_제외"})
            continue

        is_pref = bool(r.get("is_preferred") or r.get("track") == "PREF_SPREAD")
        if is_pref:
            p_tkr = r.get("parent_ticker")
            parent = by_ticker.get(p_tkr)
            if not parent or parent["price"] is None:
                pref_spread_table.append({
                    "ticker": r["ticker"], "name": r["name"], "parent_ticker": p_tkr or "N/A",
                    "pref_price": r["price"], "common_price": None, "discount_pct": None,
                    "pref_div_pct": r["div_yield_pct"], "common_div_pct": None, "div_spread_pp": None,
                    "status": "[PURPLE:검증대기(보통주기준데이터부족)]",
                })
                continue
            disc_pct = round((1.0 - r["price"] / parent["price"]) * 100, 2) if parent["price"] > 0 else None
            p_div = r["div_yield_pct"]
            c_div = parent["div_yield_pct"]
            sp_pp = round(p_div - c_div, 2) if (p_div is not None and c_div is not None) else None
            status = "[GREEN:할인+배당우위확인]" if (disc_pct or 0) > 15 and (sp_pp or 0) > 0.5 else (
                "[BLUE:정상스프레드]" if sp_pp is not None else "[PURPLE:배당률결측 · 검증대기]"
            )
            pref_spread_table.append({
                "ticker": r["ticker"], "name": r["name"],
                "parent_name": f"{parent['name']}({parent['ticker']})",
                "pref_price": r["price"], "common_price": parent["price"], "discount_pct": disc_pct,
                "pref_div_pct": p_div, "common_div_pct": c_div, "div_spread_pp": sp_pp,
                "status": status,
            })
        else:
            cat_pts = r["cat_event"]["base_weight"] if r["cat_event"] else 0.0
            sc28, breakdown, proof = score_fundamental_and_catalyst(
                per=r["per"], pbr=r["pbr"], roe=r["roe_pct"], div_y=r["div_yield_pct"],
                ret_1m=r["ret_1m_pct"], ret_6m=r["ret_6m_pct"], catalyst_pts=cat_pts,
                has_red_flag=False, eval_profile=r.get("eval_profile", "KR_OPERATING")
            )
            div_status = "확인됨" if (r["div_yield_pct"] is not None and r["div_yield_pct"] > 0) else "무배당/미확인(체력점검필요)"
            common_ranked.append({
                "ticker": r["ticker"], "name": r["name"], "market": r.get("market", "KR"),
                "sector": r.get("sector", ""), "profile": r.get("eval_profile", "COMMON_CORE"),
                "is_held": bool(r.get("is_held", False)),
                "price": r["price"], "per": r["per"], "pbr": r["pbr"], "roe_pct": r["roe_pct"],
                "div_yield_pct": r["div_yield_pct"], "div_check": div_status,
                "ret_1w_pct": r["ret_1w_pct"], "ret_1m_pct": r["ret_1m_pct"], "ret_6m_pct": r["ret_6m_pct"],
                "score_28": sc28, "score_breakdown": breakdown, "selection_proof": proof,
            })

    common_ranked.sort(key=lambda x: x["score_28"], reverse=True)
    for idx, it in enumerate(common_ranked, 1):
        it["rank"] = idx

    weekly_div_candidates = [
        x for x in common_ranked
        if (x["div_yield_pct"] or 0) > 0 and x["score_28"] >= 14.0 and x["ret_1w_pct"] is not None
    ]
    weekly_div_candidates.sort(key=lambda x: (x["ret_1w_pct"], x["score_28"]), reverse=True)

    pref_spread_table.sort(key=lambda x: (x["div_spread_pp"] if x["div_spread_pp"] is not None else -999), reverse=True)

    audit_meta["evaluated_count"] = len(raw_stocks)
    audit_meta["rankable_common_count"] = len(common_ranked)
    audit_meta["preferred_evaluated_count"] = len(pref_spread_table)
    audit_meta["excluded_or_missing_count"] = len(missing_rows)

    return audit_meta, common_ranked[:30], weekly_div_candidates[:5], pref_spread_table

# ==============================================================================
# 8. [4/5] 한·미 공시·촉매 레이더 (기간별 독립 집계 · 가짜 공시 0% · 보유/관찰/신규 태그)
# ==============================================================================
def scan_kr_new_radar(held_codes, watch_codes):
    if not DART_API_KEY:
        return {"coverage_complete": False, "pages_fetched": 0, "total_pages": 0, "daily_top5": [], "weekly_top5": [], "monthly_top5": []}

    raw_events = []
    total_pages = 1
    pages_fetched = 0
    max_pages_cap = 15

    for page in range(1, max_pages_cap + 1):
        try:
            res = session.get(
                f"{DART_API_BASE}/list.json",
                params={"crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR, "page_no": page, "page_count": 100},
                timeout=12,
            ).json()
            if res.get("status") != "000":
                break
            pages_fetched = page
            total_pages = int(res.get("total_page") or page)
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or "스팩" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                cls = classify_dart_event(rnm)
                if cls["base_weight"] <= 0:
                    continue
                eff_w = cls["base_weight"] * (0.5 if cls["is_amendment"] else 1.0) * (0.7 if cls["is_subsidiary"] else 1.0)
                raw_events.append({
                    "ticker": sc, "name": cname, "date": rdt, "title": rnm,
                    "doc_id": rno, "url": f"{DART_VIEW_BASE}{rno}",
                    "event_type": cls["event_type"], "weight": round(eff_w, 2),
                    "is_amendment": cls["is_amendment"],
                })
            if page >= total_pages:
                break
        except Exception:
            break

    coverage_complete = (pages_fetched >= total_pages) and (pages_fetched > 0)
    rt_cache = {}

    def _build_window_top5(min_date_str):
        win_evs = [e for e in raw_events if e["date"] >= min_date_str]
        grouped = {}
        for ev in win_evs:
            sc = ev["ticker"]
            g = grouped.setdefault(sc, {"ticker": sc, "name": ev["name"], "events": [], "max_w": 0.0, "ev_cnt": 0})
            g["events"].append(ev)
            g["ev_cnt"] += 1
            if ev["weight"] > g["max_w"]:
                g["max_w"] = ev["weight"]

        pre_sorted = sorted(grouped.values(), key=lambda x: (x["max_w"], x["ev_cnt"]), reverse=True)[:12]
        final_rows = []
        for g in pre_sorted:
            sc = g["ticker"]
            if sc not in rt_cache:
                rt = fetch_kr_realtime(sc)
                ym = fetch_yf_single(f"{sc}.KS")
                if ym["price"] is None:
                    ym = fetch_yf_single(f"{sc}.KQ")
                rt_cache[sc] = (rt, ym)
            rt, ym = rt_cache[sc]
            cat_pts = min(4.0, g["max_w"])
            sc28, _, proof = score_fundamental_and_catalyst(
                per=rt["per"] or ym["per"], pbr=rt["pbr"] or ym["pbr"], roe=ym["roe_pct"],
                div_y=rt["div_yield_pct"] if rt["div_yield_pct"] is not None else ym["div_yield_pct"],
                ret_1m=ym["ret_1m_pct"], ret_6m=ym["ret_6m_pct"], catalyst_pts=cat_pts,
                eval_profile="KR_OPERATING"
            )
            best_ev = sorted(g["events"], key=lambda x: (x["weight"], x["date"]), reverse=True)[0]
            rel_tag = "[보유]" if sc in held_codes else ("[관찰]" if sc in watch_codes else "[신규]")
            final_rows.append({
                "ticker": sc, "name": g["name"], "relation_tag": rel_tag,
                "price": rt["price"] or ym["price"],
                "per": rt["per"] or ym["per"], "pbr": rt["pbr"] or ym["pbr"],
                "div_yield_pct": rt["div_yield_pct"] if rt["div_yield_pct"] is not None else ym["div_yield_pct"],
                "catalyst_pts": round(cat_pts, 1),
                "score_28": sc28,
                "score_proof": proof,
                "event_type": best_ev["event_type"],
                "top_event": f"{best_ev['date']} · {best_ev['title']}",
                "doc_id": best_ev["doc_id"],
                "url": best_ev["url"],
            })
        final_rows.sort(key=lambda x: (x["score_28"], x["catalyst_pts"]), reverse=True)
        return final_rows[:5]

    return {
        "coverage_complete": coverage_complete,
        "pages_fetched": pages_fetched,
        "total_pages": total_pages,
        "daily_top5": _build_window_top5(TODAY_STR),
        "weekly_top5": _build_window_top5(D7_STR),
        "monthly_top5": _build_window_top5(D30_STR),
    }

def scan_us_new_radar(sec_ticker_map):
    verified_hits = {}
    api_ok = False
    cik_to_tkr = {v["cik"]: k for k, v in sec_ticker_map.items()}

    queries = [
        ('"tender offer" OR "issuer tender offer"', "SC TO-T,SC TO-I"),
        ('"share repurchase" OR "stock repurchase"', "8-K"),
        ('"beneficial ownership"', "SC 13D,SC 13D/A"),
    ]
    for q_str, forms in queries:
        try:
            resp = session.get(
                SEC_SEARCH_URL,
                params={"q": q_str, "forms": forms, "dateRange": "custom", "startdt": US_D30_DASH, "enddt": TODAY_DASH},
                headers=SEC_HEADERS, timeout=14
            )
            if resp.status_code != 200:
                continue
            api_ok = True
            hits = (resp.json().get("hits") or {}).get("hits") or []
            for h in hits[:30]:
                src = h.get("_source") or {}
                adsh = (src.get("adsh") or "").strip()
                ciks = src.get("ciks") or []
                tkrs = src.get("tickers") or []
                form = (src.get("form") or "").strip()
                fdate = (src.get("file_date") or "").strip()
                if not adsh or not fdate:
                    continue

                resolved_tkr = ""
                resolved_cik = ""
                for c in ciks:
                    c10 = str(c).zfill(10)
                    if c10 in cik_to_tkr:
                        resolved_tkr = cik_to_tkr[c10]
                        resolved_cik = c10
                        break
                if not resolved_tkr:
                    for t in tkrs:
                        tu = str(t).upper().strip()
                        if tu in sec_ticker_map:
                            resolved_tkr = tu
                            resolved_cik = sec_ticker_map[tu]["cik"]
                            break
                if not resolved_tkr:
                    continue

                adsh_nodash = adsh.replace("-", "")
                cik_int = str(int(resolved_cik))
                sec_url = f"https://www.sec.gov/Archives/edgar/data/{cik_int}/{adsh_nodash}/{adsh}-index.htm"

                cat_w = 3.8 if "TO" in form else (3.2 if "13D" in form else 2.2)
                if resolved_tkr not in verified_hits or cat_w > verified_hits[resolved_tkr]["cat_w"]:
                    verified_hits[resolved_tkr] = {
                        "ticker": resolved_tkr,
                        "name": sec_ticker_map[resolved_tkr]["title"],
                        "cik": resolved_cik,
                        "form": form,
                        "doc_id": adsh,
                        "url": sec_url,
                        "filed_at": fdate,
                        "cat_w": cat_w,
                    }
        except Exception:
            pass

    if not verified_hits:
        return {
            "status": "VERIFIED_ZERO" if api_ok else "API_UNAVAILABLE",
            "daily_top5": [], "weekly_top5": [], "monthly_top5": [],
        }

    ym_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        fut_map = {ex.submit(fetch_yf_single, tkr): tkr for tkr in list(verified_hits.keys())[:20]}
        for fut in as_completed(fut_map):
            tkr = fut_map[fut]
            ym_cache[tkr] = fut.result()

    def _build_us_window(min_dash):
        rows = []
        for tkr, info in verified_hits.items():
            if info["filed_at"] < min_dash:
                continue
            ym = ym_cache.get(tkr)
            if not ym or ym["price"] is None:
                continue
            sc28, _, proof = score_fundamental_and_catalyst(
                per=ym["per"], pbr=ym["pbr"], roe=ym["roe_pct"], div_y=ym["div_yield_pct"],
                ret_1m=ym["ret_1m_pct"], ret_6m=ym["ret_6m_pct"], catalyst_pts=info["cat_w"],
                eval_profile="US_DIV_GROWTH"
            )
            rows.append({
                "ticker": tkr, "name": info["name"], "form": info["form"],
                "filed_at": info["filed_at"], "doc_id": info["doc_id"], "url": info["url"],
                "price": ym["price"], "per": ym["per"], "pbr": ym["pbr"], "div_yield_pct": ym["div_yield_pct"],
                "catalyst_pts": round(info["cat_w"], 1), "score_28": sc28, "score_proof": proof,
            })
        rows.sort(key=lambda x: (x["score_28"], x["catalyst_pts"]), reverse=True)
        return rows[:5]

    return {
        "status": "VERIFIED_OK",
        "daily_top5": _build_us_window(TODAY_DASH),
        "weekly_top5": _build_us_window((NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")),
        "monthly_top5": _build_us_window(US_D30_DASH),
    }

# ==============================================================================
# 9. [5/5] Python 결정론적 전체 표 렌더링 + AI 해설 전용 호출
# ==============================================================================
def build_deterministic_tables_md(payload):
    meta = payload["meta"]
    w_audit = payload["watchlist_audit"]
    lines = []

    lines.append(f"# AI 버크셔 투자감사위원회 종합 감사 리포트 ({meta['version']})")
    lines.append(f"- **실행 메타데이터:** `run_id={meta['run_id']}` | `commit={meta['commit_sha']}` | `trigger={meta['event_name']}` | **수집 기준 시각:** {meta['generated_at_kst']}")
    lines.append(
        f"- **워치리스트 검증:** 파일 `{w_audit['source_file']}` (schema `{w_audit['schema_version']}`, `sha256:{w_audit['input_sha256']}`) | "
        f"입력 {w_audit['input_count']}종 (보통주 {w_audit['common_input_count']} · 우선주 {w_audit['preferred_input_count']} · 보유표시 {w_audit['held_overlap_count']}) | "
        f"고유모회사그룹 {w_audit['unique_parent_groups_actual']}개 ({w_audit['header_audit_note']}) | 순위산출 {w_audit['rankable_common_count']}종"
    )
    lines.append("- **채점 체계 안내:** 기업 펀더멘털·촉매 점수는 **28.0점 만점**(검증 촉매 없으면 0.0점)이며, 글로벌 업종 매트릭스는 **가격·상대강도 추세 점수(30.0점 만점)**로 별도 산출됩니다.\n")

    lines.append("# 0. [FRED · 미 재무부 글로벌 거시환경 & 신용·변동성 레이더 (캘린더 기준 1D · 1W · 1M · 6M)]")
    lines.append("| 지표명 (시리즈ID) | 데이터 출처·상태 | 관측 기준일 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 | 국면 판정 |")
    lines.append("|---|---|---|---|---|---|---|---|---|")
    for m in payload["fred_macro"]:
        u = m["unit"]
        lines.append(
            f"| {m['name']} (`{m['series_id']}`) | {m['source_status']} | {m['date']} | "
            f"{fmt_num(m['latest'], u)} | {fmt_num(m['d1'], '', 2, True)} | {fmt_num(m['w1'], '', 2, True)} | "
            f"{fmt_num(m['m1'], '', 2, True)} | {fmt_num(m['m6'], '', 2, True)} | {m['regime']} |"
        )
    lines.append("\n{{AI_COMMENTARY_SEC0}}\n")

    lines.append("# 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표 (28점 만점)]")
    lines.append("| 종목명 (티커) | 역할 / 보유여부 | 기준 밴드 | 현재가 | PER / PBR / ROE | 배당률 | 28점 점수 | 산출근거 (검증촉매 분리) | 단순 최신 공시 (`latest_filing`) | 점수 반영 이벤트 (`scored_event`) |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    for c in sorted(payload["core_and_watch_8"], key=lambda x: x["score_28"], reverse=True):
        held_str = "보유중" if c["is_held"] else "미보유(관찰)"
        lines.append(
            f"| **{c['name']}** (`{c['ticker']}`) | {c['role']} ({held_str}) | {c['weight_band']} | "
            f"{fmt_num(c['price'], '원', 0)} | {fmt_num(c['per'], 'x')} / {fmt_num(c['pbr'], 'x')} / {fmt_num(c['roe_pct'], '%')} | "
            f"{fmt_num(c['div_yield_pct'], '%')} | **`{c['score_28']:.1f}/28점`** | {c['score_proof']} | {c['latest_filing']} | {c['scored_event']} |"
        )
    lines.append("\n{{AI_COMMENTARY_SEC1}}\n")

    lines.append("# 2. [배당성장 워치리스트 분석 — 보통주 랭킹 · 주간 후보 · 우선주 스프레드 분리]")
    lines.append("## (2-1) 보통주(`COMMON_CORE`) 펀더멘털·밸류 종합 Top 30 (28점 만점)")
    lines.append("| 순위 | 종목명 (티커) | 시장/업종 | 주가 | PER / PBR / ROE | 표시 배당률 (체력상태) | 1W / 1M / 6M | 28점 점수 | 선정 증명 근거 |")
    lines.append("|---|---|---|---|---|---|---|---|---|")
    for d in payload["dividend_common_top30"]:
        px_u = "원" if d["market"] == "KR" else (" HKD" if str(d["ticker"]).endswith(".HK") else " USD")
        dec = 0 if d["market"] == "KR" else 2
        lines.append(
            f"| {d['rank']} | **{d['name']}** (`{d['ticker']}`) | {d['market']}/{d['sector']} | "
            f"{fmt_num(d['price'], px_u, dec)} | {fmt_num(d['per'], 'x')} / {fmt_num(d['pbr'], 'x')} / {fmt_num(d['roe_pct'], '%')} | "
            f"{fmt_num(d['div_yield_pct'], '%')} ({d['div_check']}) | "
            f"{fmt_num(d['ret_1w_pct'], '%', 1, True)} / {fmt_num(d['ret_1m_pct'], '%', 1, True)} / {fmt_num(d['ret_6m_pct'], '%', 1, True)} | "
            f"**`{d['score_28']:.1f}/28점`** | {d['selection_proof']} |"
        )

    lines.append("\n## (2-2) 주간 배당 후보 Top 5 (배당 확인 종목 중 5거래일 상대강도 상위)")
    lines.append("| 순위 | 종목명 (티커) | 시장/업종 | 주가 | 1W 수익률 | 표시 배당률 | 28점 점수 | 산출근거 |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for idx, w in enumerate(payload["dividend_weekly_top5"], 1):
        px_u = "원" if w["market"] == "KR" else " USD"
        dec = 0 if w["market"] == "KR" else 2
        lines.append(
            f"| {idx} | **{w['name']}** (`{w['ticker']}`) | {w['market']}/{w['sector']} | {fmt_num(w['price'], px_u, dec)} | "
            f"{fmt_num(w['ret_1w_pct'], '%', 1, True)} | {fmt_num(w['div_yield_pct'], '%')} | **`{w['score_28']:.1f}/28점`** | {w['selection_proof']} |"
        )

    lines.append("\n## (2-3) 우선주(`PREF_SPREAD`) 괴리율·배당 스프레드 별도 감사표")
    if not payload["dividend_pref_spread"]:
        lines.append("- 워치리스트 내 우선주 항목 없음.")
    else:
        lines.append("| 우선주 (티커) | 기준 보통주 (티커) | 우선주가 | 보통주가 | 가격 할인율 | 우선주 배당률 | 보통주 배당률 | 배당 스프레드 | 검증 상태 |")
        lines.append("|---|---|---|---|---|---|---|---|---|")
        for p in payload["dividend_pref_spread"]:
            lines.append(
                f"| **{p['name']}** (`{p['ticker']}`) | {p.get('parent_name', p.get('parent_ticker'))} | "
                f"{fmt_num(p['pref_price'], '원', 0)} | {fmt_num(p['common_price'], '원', 0)} | "
                f"{fmt_num(p['discount_pct'], '%')} | {fmt_num(p['pref_div_pct'], '%')} | {fmt_num(p['common_div_pct'], '%')} | "
                f"{fmt_num(p['div_spread_pp'], '%p', 2, True)} | {p['status']} |"
            )
    lines.append("\n{{AI_COMMENTARY_SEC2}}\n")

    kr_r = payload["new_radar"]["kr"]
    us_r = payload["new_radar"]["us"]
    cov_str = f"완전수집 ({kr_r['pages_fetched']}/{kr_r['total_pages']}p)" if kr_r["coverage_complete"] else f"일부수집 ({kr_r['pages_fetched']}/{kr_r['total_pages']}p · 수집분 기준 Top 5)"
    lines.append("# 3. [한·미 공시·특수상황 레이더 — 기간별 독립 집계 (28점 만점)]")
    lines.append(f"## (3-1) 대한민국 DART 레이더 ({cov_str} | 종합점수 → 촉매강도 순 정렬)")

    for win_title, win_key in [("#### 당일(일간) Top 5", "daily_top5"), ("#### 최근 7일(주간) Top 5", "weekly_top5"), ("#### 최근 30일(월간) Top 5", "monthly_top5")]:
        lines.append(win_title)
        rows = kr_r[win_key]
        if not rows:
            lines.append("- 해당 기간 검증된 특이공시 없음 (0건).")
            continue
        lines.append("| 순위 | 구분 | 종목명 (티커) | 현재가 | PER/PBR/배당 | 촉매유형 | 28점 점수 | 공시명 & 원문 링크 (`doc_id`) |")
        lines.append("|---|---|---|---|---|---|---|---|")
        for idx, r in enumerate(rows, 1):
            lines.append(
                f"| {idx} | {r['relation_tag']} | **{r['name']}** (`{r['ticker']}`) | {fmt_num(r['price'], '원', 0)} | "
                f"{fmt_num(r['per'], 'x')}/{fmt_num(r['pbr'], 'x')}/{fmt_num(r['div_yield_pct'], '%')} | "
                f"{r['event_type']} (+{r['catalyst_pts']:.1f}) | **`{r['score_28']:.1f}/28점`** | "
                f"[{r['top_event']}]({r['url']}) (`{r['doc_id']}`) |"
            )

    lines.append(f"\n## (3-2) 미국 SEC EDGAR 검증 공시 레이더 (상태: `{us_r['status']}`)")
    for win_title, win_key in [("#### 미국 당일(일간) 검증 공시", "daily_top5"), ("#### 미국 최근 7일(주간) 검증 공시", "weekly_top5"), ("#### 미국 최근 30일(월간) 검증 공시", "monthly_top5")]:
        lines.append(win_title)
        u_rows = us_r[win_key]
        if not u_rows:
            lines.append("- 해당 기간 CIK·Accession 검증 완료된 SEC 특이공시 없음 (0건 · 가짜 대체후보 제외).")
            continue
        lines.append("| 순위 | 종목명 (티커) | 서식 / 제출일 | 현재가 | PER/PBR/배당 | 28점 점수 | SEC 원문 링크 (`accession`) |")
        lines.append("|---|---|---|---|---|---|---|")
        for idx, u in enumerate(u_rows, 1):
            lines.append(
                f"| {idx} | **{u['name']}** (`{u['ticker']}`) | {u['form']} / {u['filed_at']} | {fmt_num(u['price'], ' USD')} | "
                f"{fmt_num(u['per'], 'x')}/{fmt_num(u['pbr'], 'x')}/{fmt_num(u['div_yield_pct'], '%')} | "
                f"**`{u['score_28']:.1f}/28점`** | [SEC 공시원문]({u['url']}) (`{u['doc_id']}`) |"
            )
    lines.append("\n{{AI_COMMENTARY_SEC3}}\n")

    lines.append("# 4. [글로벌 10개 권역 ETF & 업종 상대강도 TOP 10 & 8개국 30업종 추세 매트릭스]")
    lines.append("## (4-1) 글로벌 10개 권역 대표 ETF 추세 비교표")
    lines.append("| 권역 | 티커 | ETF 명칭 | 기준일 | 현재가 | 1D | 1W | 1M | 6M | 추세 판정 |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    for e in payload["region_etfs_10"]:
        lines.append(
            f"| {e['region']} | `{e['ticker']}` | {e['name']} | {e['asof_date']} | {fmt_num(e['price'], ' USD')} | "
            f"{fmt_num(e['chg_1d_pct'], '%', 2, True)} | {fmt_num(e['ret_1w_pct'], '%', 2, True)} | "
            f"{fmt_num(e['ret_1m_pct'], '%', 2, True)} | {fmt_num(e['ret_6m_pct'], '%', 2, True)} | {e['trend']} |"
        )

    lines.append("\n## (4-2) 글로벌 업종 상대강도 강세 TOP 10 & 약세 BOTTOM 10 (각국 벤치마크 대비 1M 초과수익률)")
    lines.append("| 구분 | 업종 | 유효시장 수 | 벤치마크 대비 1M 초과수익률 | 벤치마크 대비 6M 초과수익률 | 1M 상승 시장 비율 |")
    lines.append("|---|---|---|---|---|---|")
    for idx, s in enumerate(payload["sector_top10"], 1):
        lines.append(
            f"| [GREEN:강세 {idx}위] | **{s['sector']}** | {s['valid_markets']}개국 | "
            f"{fmt_num(s['avg_excess_1m_pct'], '%p', 2, True)} | {fmt_num(s['avg_excess_6m_pct'], '%p', 2, True)} | {s['positive_breadth_pct']:.1f}% |"
        )
    for idx, s in enumerate(payload["sector_bottom10"], 1):
        lines.append(
            f"| [RED:약세 {idx}위] | **{s['sector']}** | {s['valid_markets']}개국 | "
            f"{fmt_num(s['avg_excess_1m_pct'], '%p', 2, True)} | {fmt_num(s['avg_excess_6m_pct'], '%p', 2, True)} | {s['positive_breadth_pct']:.1f}% |"
        )

    lines.append("\n## (4-3) 8개국 시장별 추세 요약표 (유효 종목 / 데이터 부족 분리 집계)")
    lines.append("| 국가 | 벤치마크 (1M) | 유효 / 부족 | 평균 추세점수(30점) | 1M 평균 | 6M 평균 | 강세(22+) | 양호(15+) | 중립(9+) | 약세(<9) |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|")
    for cs in sorted(payload["country_summaries"], key=lambda x: (x["avg_trend_score"] or -1), reverse=True):
        lines.append(
            f"| **{cs['country']}** | `{cs['benchmark']}` ({fmt_num(cs['bench_1m_pct'], '%', 1, True)}) | "
            f"{cs['valid_count']}개 / {cs['unavailable_count']}개 | **{fmt_num(cs['avg_trend_score'], '점', 1)}** | "
            f"{fmt_num(cs['avg_1m_pct'], '%', 2, True)} | {fmt_num(cs['avg_6m_pct'], '%', 2, True)} | "
            f"{cs['strong_cnt']}개 | {cs['good_cnt']}개 | {cs['neutral_cnt']}개 | {cs['weak_cnt']}개 |"
        )

    lines.append("\n## (4-4) 30개 업종 × 8개국 가격·상대강도 추세 매트릭스 (※ 펀더멘털이 아닌 기술적 추세 점수)")
    lines.append("| 업종 | KR | US | CN | JP | TW | HK | VN | IN |")
    lines.append("|---|---|---|---|---|---|---|---|---|")
    for row in payload["sector_matrix_30"]:
        lines.append(
            f"| **{row['sector']}** | {row['KR']} | {row['US']} | {row['CN']} | {row['JP']} | "
            f"{row['TW']} | {row['HK']} | {row['VN']} | {row['IN']} |"
        )
    lines.append("\n{{AI_COMMENTARY_SEC4}}\n")

    lines.append("# 5. [AI 버크셔 4인 투자 원칙 기반 모델 점검 및 검증 우선순위]")
    lines.append("{{AI_COMMENTARY_SEC5}}\n")

    return "\n".join(lines)

def generate_ai_commentary_sections(payload):
    fallback_sections = {
        "SEC0": "> [거시환경 점검] 자동 AI 해설 생성이 생략되어 원장 관측치 표만 발행되었습니다. `UNAVAILABLE` 표시 지표는 추가 확인이 필요합니다.",
        "SEC1": "> [코어·관찰 점검] 각 종목의 `scored_event`와 결측 필드를 확인 후 재검토하십시오.",
        "SEC2": "> [배당 워치리스트 점검] 보통주와 우선주 스프레드 표가 분리 산출되었습니다. 고배당률 종목은 보통배당/특별배당 구분 확인이 필요합니다.",
        "SEC3": "> [한·미 공시 점검] DART 및 SEC 원문 링크(`doc_id`/`accession`)를 직접 열어 실질 주주환원 규모를 확인하십시오.",
        "SEC4": "> [글로벌 추세 점검] 매트릭스 점수는 가격·상대강도 추세 결과이므로 펀더멘털 점수와 분리 해석하십시오.",
        "SEC5": "> [투자 원칙 모델 점검] AI 해설 모듈 미응답으로 정량 원장 표만 제공됩니다.",
    }
    if not GEMINI_API_KEY:
        return fallback_sections

    client = genai.Client(api_key=GEMINI_API_KEY)
    compact_ctx = {
        "fred_macro": payload["fred_macro"],
        "core_and_watch_8": payload["core_and_watch_8"],
        "dividend_top10": payload["dividend_common_top30"][:10],
        "dividend_pref_spread": payload["dividend_pref_spread"],
        "kr_daily_top5": payload["new_radar"]["kr"]["daily_top5"],
        "us_radar_status": payload["new_radar"]["us"]["status"],
        "us_monthly_top5": payload["new_radar"]["us"]["monthly_top5"],
        "region_etfs_10": payload["region_etfs_10"],
        "sector_top10": payload["sector_top10"][:5],
        "sector_bottom10": payload["sector_bottom10"][:5],
        "country_summaries": payload["country_summaries"],
    }

    prompt = f"""
너는 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 검증된 JSON 원장만을 근거로 각 섹션의 짧은 분석 해설을 작성하여 반드시 순수 JSON 객체(`SEC0`~`SEC5` 6개 키)로만 출력하라.

[엄격 금지 규칙]:
1. JSON 원장에 없는 숫자, 공시번호, 배당 이력, 경쟁우위(Moat)를 절대 지어내지 마라.
2. `UNAVAILABLE` 또는 `0건`인 항목을 실제 관측된 사실처럼 해석하지 마라.
3. 글로벌 매트릭스의 낮은 추세 점수를 '고평가'나 '적자 기업'으로 단정하지 말고 '단기·중기 가격 추세 약세'로만 서술하라.
4. `SEC5`에서는 워렌 버핏(안전마진·밸류), 찰리 멍거(ROE·자본효율), 단융핑(주주환원·촉매), 리루(권역 상대강도) 4인의 '투자 원칙을 참고한 모델 평가' 형식으로 각 원칙별 [통과 / 미충족 / 근거 부족]과 확인된 원장 지표만 정리하라. 직접 인용부호(`"..."`) 발언 연출은 금지한다.
5. 매수·매도 확정 지시 대신 '검증 우선순위(주목 / 재검토 / 검증 대기)'로 제시하라.
6. 강조 태그(`[BLUE:...]`, `[GREEN:...]`, `[RED:...]`, `[PURPLE:...]`)만 사용하라.

[검증 원장 JSON]:
{json.dumps(compact_ctx, ensure_ascii=False)}
"""
    candidate_models = ["gemini-3.8-flash", "gemini-3.5-flash", "gemini-3.5-flash-lite", "gemini-3-flash-preview"]
    for m_name in candidate_models:
        try:
            cfg = types.GenerateContentConfig(temperature=0.1, max_output_tokens=8192, response_mime_type="application/json")
            resp = client.models.generate_content(model=m_name, contents=prompt, config=cfg)
            txt = (getattr(resp, "text", "") or "").strip()
            if txt.startswith("```"):
                txt = re.sub(r"^```(?:json)?|```$", "", txt, flags=re.MULTILINE).strip()
            parsed = json.loads(txt)
            if all(k in parsed for k in ("SEC0", "SEC1", "SEC2", "SEC3", "SEC4", "SEC5")):
                print(f"✅ AI 검증 해설 생성 완료 (모델: {m_name})")
                return parsed
        except Exception as e:
            print(f"⚠️ AI 해설 모델 {m_name} 건너뜀: {e}")

    print("⚠️ AI 해설 폴백 적용: 결정론적 원장 표만으로 리포트를 정상 발행합니다.")
    return fallback_sections

def assemble_and_verify_report(payload):
    base_md = build_deterministic_tables_md(payload)
    sections = generate_ai_commentary_sections(payload)
    final_md = base_md
    for k, val in sections.items():
        final_md = final_md.replace(f"{{{{AI_COMMENTARY_{k}}}}}", str(val).strip())

    required_headers = ["# 0.", "# 1.", "# 2.", "# 3.", "# 4.", "# 5."]
    missing_h = [h for h in required_headers if h not in final_md]
    if missing_h or "{{AI_COMMENTARY_" in final_md:
        raise RuntimeError(f"리포트 무결성 검증 실패: 누락 섹션={missing_h}")
    return final_md

# ==============================================================================
# 10. 로컬 아티팩트 저장 (MD · HTML · JSON · 랭킹 상태) · 메일 · Docs 동기화
# ==============================================================================
def apply_semantic_colors(text):
    color_map = {
        "BLUE": ("#1d4ed8", "#eff6ff"),
        "GREEN": ("#15803d", "#f0fdf4"),
        "RED": ("#b91c1c", "#fef2f2"),
        "PURPLE": ("#6d28d9", "#f5f3ff"),
    }
    def _repl(m):
        tag, body = m.group(1), m.group(2)
        fg, bg = color_map.get(tag, ("#111827", "#f3f4f6"))
        return f'<span style="color:{fg};background:{bg};padding:1px 5px;border-radius:4px;font-weight:600;">{body}</span>'
    return re.sub(r"\[(BLUE|GREEN|RED|PURPLE):([^\]]+)\]", _repl, text)

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family:-apple-system,BlinkMacSystemFont,\'Malgun Gothic\',sans-serif;color:#1f2937;line-height:1.55;max-width:1180px;margin:0 auto;padding:16px;">'
    ]
    in_table = False
    table_rows = []

    def _fmt_inline(s):
        s = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r'<a href="\2" style="color:#1d4ed8;text-decoration:underline;">\1</a>', s)
        s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
        s = re.sub(r"`([^`]+)`", r'<code style="background:#f1f5f9;padding:1px 4px;border-radius:3px;font-size:11.5px;">\1</code>', s)
        return apply_semantic_colors(s)

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            return
        html_parts.append('<div style="overflow-x:auto;"><table style="width:100%;border-collapse:collapse;margin:10px 0;font-size:12px;">')
        for r_idx, r in enumerate(table_rows):
            cells = [c.strip() for c in r.strip("|").split("|")]
            if r_idx == 1 and all(set(c) <= set("-: ") for c in cells):
                continue
            tag = "th" if r_idx == 0 else "td"
            bg = "#f1f5f9" if r_idx == 0 else ("#ffffff" if r_idx % 2 == 1 else "#f8fafc")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                html_parts.append(f'<{tag} style="border:1px solid #cbd5e1;padding:5px 7px;text-align:left;">{_fmt_inline(c)}</{tag}>')
            html_parts.append("</tr>")
        html_parts.append("</table></div>")
        table_rows = []
        in_table = False

    for line in lines:
        s = line.strip()
        if s.startswith("|") and s.endswith("|"):
            in_table = True
            table_rows.append(s)
            continue
        if in_table:
            _flush_table()
        if not s:
            continue
        fmt_line = _fmt_inline(s)
        if s.startswith("# "):
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #1e3a8a;padding-bottom:6px;margin-top:26px;">{fmt_line[2:]}</h2>')
        elif s.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;">{fmt_line[3:]}</h3>')
        elif s.startswith("### ") or s.startswith("#### "):
            txt = fmt_line.lstrip("#").strip()
            html_parts.append(f'<h4 style="color:#334155;margin:14px 0 6px;">{txt}</h4>')
        elif s.startswith("> "):
            html_parts.append(f'<blockquote style="border-left:3px solid #2563eb;background:#f8fafc;padding:8px 12px;margin:8px 0;">{fmt_line[2:]}</blockquote>')
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin:3px 0 3px 12px;">• {fmt_line[2:]}</div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;">{fmt_line}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

def save_local_artifacts(report_md, html_str, payload):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.html")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    rank_state_path = os.path.join(REPORT_DIR, "prev_dividend_rank.json")

    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_str)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    with open(rank_state_path, "w", encoding="utf-8") as f:
        json.dump({
            "updated_at_kst": NOW_KST,
            "run_id": RUN_ID,
            "common_top30": [{"rank": x["rank"], "ticker": x["ticker"], "name": x["name"], "score_28": x["score_28"]} for x in payload["dividend_common_top30"]],
        }, f, ensure_ascii=False, indent=2)
    print(f"✅ [아티팩트 저장 완료] {md_path}, {html_path}, {json_path}, {rank_state_path}")

def send_naver_email(subject, md_text, html_text):
    if not NAVER_APP_PASS:
        print("⚠️ NAVER_APP_PASS 미설정으로 이메일 발송 건너뜀")
        return False
    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = NAVER_EMAIL
        msg["To"] = RECEIVER_EMAIL
        msg.attach(MIMEText(md_text, "plain", "utf-8"))
        msg.attach(MIMEText(html_text, "html", "utf-8"))

        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as smtp:
            smtp.login(NAVER_EMAIL, NAVER_APP_PASS)
            smtp.sendmail(NAVER_EMAIL, RECEIVER_EMAIL, msg.as_string())
        print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")
        return True
    except Exception as e:
        print(f"⚠️ 네이버 메일 발송 실패: {e}")
        return False

def append_to_google_doc(md_text):
    if not GCP_SA_JSON or not GOOGLE_DOC_ID:
        return False
    try:
        from google.oauth2 import service_account
        creds_dict = json.loads(GCP_SA_JSON)
        creds = service_account.Credentials.from_service_account_info(
            creds_dict, scopes=["[https://www.googleapis.com/auth/documents](https://www.googleapis.com/auth/documents)"]
        )
        docs_svc = build("docs", "v1", credentials=creds)
        clean_plain = re.sub(r"\[(BLUE|GREEN|RED|PURPLE):([^\]]+)\]", r"\2", md_text)
        banner = f"\n\n{'='*72}\n[AI 버크셔 감사 리포트 v7.0 | {NOW_KST} | run_id={RUN_ID}]\n{'='*72}\n"
        full_body = banner + clean_plain
        chunk_size = 40000
        chunks = [full_body[i:i + chunk_size] for i in range(0, len(full_body), chunk_size)]
        reqs = []
        cursor = 1
        for ch in chunks:
            reqs.append({"insertText": {"location": {"index": cursor}, "text": ch}})
            cursor += len(ch)
        docs_svc.documents().batchUpdate(documentId=GOOGLE_DOC_ID, body={"requests": reqs}).execute()
        print(f"✅ [Google Docs 전체 누적 기록 완료] ({len(full_body)}자)")
        return True
    except Exception as e:
        print(f"⚠️ Google Docs 기록 생략: {e}")
        return False

# ==============================================================================
# 11. 메인 파이프라인 오케스트레이터
# ==============================================================================
def main():
    t0 = time.time()
    print(f"⏳ [1/5] 7대 거시지표(FRED·미재무부 공식) & DART·SEC 기업코드 병렬 수집 중 ({NOW_KST})...")
    with ThreadPoolExecutor(max_workers=3) as ex:
        f_macro = ex.submit(collect_fred_macro)
        f_dart = ex.submit(load_dart_corp_codes)
        f_sec = ex.submit(load_sec_ticker_map)
        fred_macro = f_macro.result()
        code_to_corp = f_dart.result()
        sec_ticker_map = f_sec.result()

    print("⏳ [2/5] 글로벌 10개 권역 ETF 및 8개국 30업종 추세·상대강도 매트릭스 분석 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_etf = ex.submit(collect_region_etfs)
        f_sec_m = ex.submit(collect_country_sector_leaders)
        region_etfs = f_etf.result()
        country_summaries, sector_matrix_30, sector_top10, sector_bottom10, country_top_picks = f_sec_m.result()

    print("⏳ [3/5] 코어·관찰 8종목 및 배당 워치리스트(보통주/우선주 분리) 정량 채점 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_cw = ex.submit(collect_core_and_watch, code_to_corp)
        f_div = ex.submit(build_dividend_separated, code_to_corp)
        core_watch = f_cw.result()
        watchlist_audit, div_common_top30, div_weekly_top5, div_pref_spread = f_div.result()

    print("⏳ [4/5] 한·미 공시·촉매 레이더 (기간별 독립 집계 · 검증 공시 전용) 실행 중...")
    held_codes = {k for k, v in CORE_WATCH_UNIVERSE.items() if v["is_held"]}
    watch_codes = {k for k, v in CORE_WATCH_UNIVERSE.items() if not v["is_held"]}
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_kr_r = ex.submit(scan_kr_new_radar, held_codes, watch_codes)
        f_us_r = ex.submit(scan_us_new_radar, sec_ticker_map)
        kr_radar = f_kr_r.result()
        us_radar = f_us_r.result()

    payload = {
        "meta": {
            "version": "v7.0 (증거기반 감사 무결성 반영판)",
            "run_id": RUN_ID,
            "commit_sha": COMMIT_SHA,
            "event_name": EVENT_NAME,
            "generated_at_kst": NOW_KST,
            "base_date": TODAY_STR,
            "fundamental_scale": "28.0점 만점 (미검증 촉매 0점)",
            "trend_scale": "30.0점 만점 (가격·상대강도 추세 전용)",
        },
        "watchlist_audit": watchlist_audit,
        "fred_macro": fred_macro,
        "core_and_watch_8": core_watch,
        "dividend_common_top30": div_common_top30,
        "dividend_weekly_top5": div_weekly_top5,
        "dividend_pref_spread": div_pref_spread,
        "new_radar": {"kr": kr_radar, "us": us_radar},
        "region_etfs_10": region_etfs,
        "sector_top10": sector_top10,
        "sector_bottom10": sector_bottom10,
        "country_summaries": country_summaries,
        "country_top_picks": country_top_picks,
        "sector_matrix_30": sector_matrix_30,
    }

    print("🧠 [5/5] 결정론적 표 조립 · AI 검증 해설 생성 · 무결성 검증 및 배포 중...")
    report_md = assemble_and_verify_report(payload)
    report_html = markdown_to_email_html(report_md)
    save_local_artifacts(report_md, report_html, payload)

    email_ok = send_naver_email(f"[AI 버크셔 감사 리포트 v7.0] {NOW_KST} 종합 투자 브리핑", report_md, report_html)
    docs_ok = append_to_google_doc(report_md)

    elapsed = round(time.time() - t0, 1)
    print(f"\n### ✅ 전체 파이프라인 완료! (총 {elapsed}초 | 메일발송={email_ok} | Docs기록={docs_ok})")
    print(report_md)

if __name__ == "__main__":
    main()
