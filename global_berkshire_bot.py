import os, io, re, glob, json, time, math, zipfile, smtplib, requests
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
# 1. 환경 변수 및 API 설정 (GitHub Secrets / 로컬 환경 자동 연동)
# ==============================================================================
DART_API_KEY = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON = os.environ.get("GCP_SA_JSON", "").strip()

REPORT_DIR = "reports"
CACHE_DIR = ".cache_berkshire"
CONFIG_PATH = "portfolio_config.json"
RANK_STATE_PATH = os.path.join(REPORT_DIR, "prev_dividend_rank.json")

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"
SEC_RSS_BASE = "https://www.sec.gov/cgi-bin/browse-edgar"
SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"
TREASURY_CSV_BASE = "https://home.treasury.gov/resource-center/data-chart-center/interest-rates/daily-treasury-rates.csv"

# SEC EDGAR 공정접근(Fair Access) 정책 준수 헤더 (User-Agent 필수)
SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit/6.4 (pakjuny@naver.com)",
    "Accept": "application/json, application/atom+xml, text/xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
US_D1_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")  # 시차 감안 최근 1영업일
US_D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=31)).strftime("%Y-%m-%d")

session = requests.Session()
session.headers.update({"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"})

# ==============================================================================
# 2. 코어·관찰 8종목 / 글로벌 10개 권역 ETF / 8개국 30업종 대표주 (활성 티커 100%)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유", "weight_band": "현행 28.8% (목표 25~29%)", "track": "공개매수/소각잠재"},
    "111710": {"name": "남화산업", "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "현행 29.7% (목표 24~30%)", "track": "고배당+소액상폐"},
    "028100": {"name": "동아지질", "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "현행 23.7% (목표 21~24%)", "track": "PEF회수+소각실행"},
    "007700": {"name": "F&F홀딩스", "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "현행 17.8% (목표 18~20%)", "track": "매도청구+배당성장"},
    "078000": {"name": "텔코웨어", "yf_ticker": "078000.KS", "group": "지정 관찰", "weight_band": "관찰 (목표 0~5%)", "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀", "yf_ticker": "036560.KQ", "group": "지정 관찰", "weight_band": "관찰 (목표 0~5%)", "track": "자산가치+배당성장"},
    "015360": {"name": "INVENI", "yf_ticker": "015360.KS", "group": "지정 관찰", "weight_band": "관찰 (목표 0~5%)", "track": "지주밸류업+배당성장"},
    "036530": {"name": "SNT홀딩스", "yf_ticker": "036530.KS", "group": "지정 관찰", "weight_band": "관찰 (목표 0~5%)", "track": "고배당성장+자사주소각"},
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
        ("게임", "259960.KS", "크래프톤"), ("항공·여행", "003490.KS", "대한항공"), ("섬유·의류", "383220.KS", "F&F"),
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
        ("게임", "TTWO", "Take-Two Interactive"), ("항공·여행", "DAL", "Delta Air Lines"), ("섬유·의류", "NKE", "Nike"),
        ("제지·포장", "IP", "International Paper"), ("가전·디스플레이", "AMZN", "Amazon"), ("인프라·리츠", "PLD", "Prologis"),
    ],
    "CN": [
        ("반도체", "688981.SS", "SMIC"), ("AI·소프트웨어", "002230.SZ", "iFlytek"), ("자동차·모빌리티", "002594.SZ", "BYD"),
        ("2차전지·배터리", "300750.SZ", "CATL"), ("조선·해양", "600150.SS", "China CSSC"), ("방위산업", "600760.SS", "AVIC Shenyang"),
        ("전력기기·원전", "601985.SS", "China Nat Nuclear"), ("철강·비철금속", "601899.SS", "Zijin Mining"), ("화학·정유", "600938.SS", "CNOOC"),
        ("바이오·헬스케어", "603259.SS", "WuXi AppTec"), ("은행·금융지주", "601398.SS", "ICBC"), ("증권·보험", "601318.SS", "Ping An Insurance"),
        ("통신서비스", "600941.SS", "China Mobile"), ("유틸리티·전력", "600900.SS", "Yangtze Power"), ("음식료·필수소비", "600519.SS", "Kweichow Moutai"),
        ("화장품·뷰티", "603605.SS", "Proya Cosmetics"), ("엔터·미디어", "300413.SZ", "Mango Excellent"), ("해운·물류", "601919.SS", "COSCO Shipping"),
        ("건설·인프라", "601668.SS", "China State Const"), ("기계·로봇", "300124.SZ", "Shenzhen Inovance"), ("지주회사", "600690.SS", "Haier Smart Home"),
        ("소매·유통", "601888.SS", "China Duty Free"), ("제약·CDMO", "600276.SS", "Jiangsu Hengrui"), ("IT하드웨어·전자", "002475.SZ", "Luxshare Precision"),
        ("게임", "002602.SZ", "Century Huatong"), ("항공·여행", "601111.SS", "Air China"), ("섬유·의류", "603877.SS", "Peacebird"),
        ("제지·포장", "002078.SZ", "Shandong Sun Paper"), ("가전·디스플레이", "000333.SZ", "Midea Group"), ("인프라·리츠", "600048.SS", "Poly Developments"),
    ],
    "JP": [
        ("반도체", "8035.T", "Tokyo Electron"), ("AI·소프트웨어", "9984.T", "SoftBank Group"), ("자동차·모빌리티", "7203.T", "Toyota Motor"),
        ("2차전지·배터리", "6752.T", "Panasonic"), ("조선·해양", "7011.T", "Mitsubishi Heavy"), ("방위산업", "7012.T", "Kawasaki Heavy"),
        ("전력기기·원전", "6501.T", "Hitachi"), ("철강·비철금속", "5401.T", "Nippon Steel"), ("화학·정유", "4063.T", "Shin-Etsu Chemical"),
        ("바이오·헬스케어", "4568.T", "Daiichi Sankyo"), ("은행·금융지주", "8306.T", "Mitsubishi UFJ"), ("증권·보험", "8766.T", "Tokio Marine"),
        ("통신서비스", "9432.T", "NTT"), ("유틸리티·전력", "9501.T", "TEPCO"), ("음식료·필수소비", "2914.T", "Japan Tobacco"),
        ("화장품·뷰티", "4911.T", "Shiseido"), ("엔터·미디어", "6758.T", "Sony Group"), ("해운·물류", "9101.T", "Nippon Yusen"),
        ("건설·인프라", "1801.T", "Taisei Corp"), ("기계·로봇", "6861.T", "Keyence"), ("지주회사", "8058.T", "Mitsubishi Corp"),
        ("소매·유통", "9983.T", "Fast Retailing"), ("제약·CDMO", "4502.T", "Takeda Pharma"), ("IT하드웨어·전자", "6981.T", "Murata Mfg"),
        ("게임", "7974.T", "Nintendo"), ("항공·여행", "9202.T", "ANA Holdings"), ("섬유·의류", "3402.T", "Toray Industries"),
        ("제지·포장", "3861.T", "Oji Holdings"), ("가전·디스플레이", "6503.T", "Mitsubishi Electric"), ("인프라·리츠", "8801.T", "Mitsui Fudosan"),
    ],
    "TW": [
        ("반도체", "2330.TW", "TSMC"), ("AI·소프트웨어", "2382.TW", "Quanta Computer"), ("자동차·모빌리티", "2207.TW", "Hotai Motor"),
        ("2차전지·배터리", "2308.TW", "Delta Electronics"), ("조선·해양", "2208.TW", "CSBC Corp"), ("방위산업", "2634.TW", "Aerospace Ind"),
        ("전력기기·원전", "1519.TW", "Fortune Electric"), ("철강·비철금속", "2002.TW", "China Steel"), ("화학·정유", "6505.TW", "Formosa Petrochem"),
        ("바이오·헬스케어", "6446.TW", "PharmaEssentia"), ("은행·금융지주", "2881.TW", "Fubon Financial"), ("증권·보험", "2882.TW", "Cathay Financial"),
        ("통신서비스", "2412.TW", "Chunghwa Telecom"), ("유틸리티·전력", "9921.TW", "Giant Mfg"), ("음식료·필수소비", "1216.TW", "Uni-President"),
        ("화장품·뷰티", "4137.TW", "Chlitina Holding"), ("엔터·미디어", "3045.TW", "Taiwan Mobile"), ("해운·물류", "2603.TW", "Evergreen Marine"),
        ("건설·인프라", "2542.TW", "Highwealth Const"), ("기계·로봇", "2049.TW", "Hiwin Technologies"), ("지주회사", "1301.TW", "Formosa Plastics"),
        ("소매·유통", "2912.TW", "President Chain Store"), ("제약·CDMO", "4743.TWO", "Oneness Biotech"), ("IT하드웨어·전자", "2317.TW", "Hon Hai Precision"),
        ("게임", "3293.TWO", "Int Games System"), ("항공·여행", "2618.TW", "EVA Airways"), ("섬유·의류", "1476.TW", "Eclat Textile"),
        ("제지·포장", "1907.TW", "YFY Inc"), ("가전·디스플레이", "2357.TW", "ASUSTeK"), ("인프라·리츠", "5522.TW", "Farglory Land"),
    ],
    "HK": [
        ("반도체", "0981.HK", "SMIC (HK)"), ("AI·소프트웨어", "0700.HK", "Tencent Holdings"), ("자동차·모빌리티", "1211.HK", "BYD Co (HK)"),
        ("2차전지·배터리", "1772.HK", "Ganfeng Lithium"), ("조선·해양", "0316.HK", "OOIL"), ("방위산업", "2357.HK", "AviChina"),
        ("전력기기·원전", "1816.HK", "CGN Power"), ("철강·비철금속", "1378.HK", "China Hongqiao"), ("화학·정유", "0883.HK", "CNOOC (HK)"),
        ("바이오·헬스케어", "2269.HK", "WuXi Biologics"), ("은행·금융지주", "0005.HK", "HSBC Holdings"), ("증권·보험", "1299.HK", "AIA Group"),
        ("통신서비스", "0941.HK", "China Mobile (HK)"), ("유틸리티·전력", "0002.HK", "CLP Holdings"), ("음식료·필수소비", "0291.HK", "China Resources Beer"),
        ("화장품·뷰티", "1164.HK", "CGN Mining"), ("엔터·미디어", "1024.HK", "Kuaishou Technology"), ("해운·물류", "1919.HK", "COSCO Shipping (HK)"),
        ("건설·인프라", "0688.HK", "China Overseas Land"), ("기계·로봇", "0669.HK", "Techtronic Industries"), ("지주회사", "0001.HK", "CK Hutchison"),
        ("소매·유통", "9988.HK", "Alibaba Group"), ("제약·CDMO", "1177.HK", "Sino Biopharm"), ("IT하드웨어·전자", "1810.HK", "Xiaomi Corp"),
        ("게임", "9999.HK", "NetEase"), ("항공·여행", "0293.HK", "Cathay Pacific"), ("섬유·의류", "2313.HK", "Shenzhou Int"),
        ("제지·포장", "2689.HK", "Nine Dragons Paper"), ("가전·디스플레이", "0992.HK", "Lenovo Group"), ("인프라·리츠", "0823.HK", "Link REIT"),
    ],
    "VN": [
        ("반도체", "FPT.VN", "FPT Corp"), ("AI·소프트웨어", "ELC.VN", "ELCOM Corp"), ("자동차·모빌리티", "HHS.VN", "Hoang Huy Inv"),
        ("2차전지·배터리", "PAC.VN", "Dry Cell & Storage"), ("조선·해양", "PVD.VN", "PV Drilling"), ("방위산업", "GEX.VN", "GELEX Group"),
        ("전력기기·원전", "PC1.VN", "PC1 Group"), ("철강·비철금속", "HPG.VN", "Hoa Phat Group"), ("화학·정유", "GAS.VN", "PetroVietnam Gas"),
        ("바이오·헬스케어", "DHG.VN", "DHG Pharmaceutical"), ("은행·금융지주", "VCB.VN", "Vietcombank"), ("증권·보험", "SSI.VN", "SSI Securities"),
        ("통신서비스", "CTR.VN", "Viettel Construction"), ("유틸리티·전력", "POW.VN", "PetroVietnam Power"), ("음식료·필수소비", "VNM.VN", "Vinamilk"),
        ("화장품·뷰티", "PNJ.VN", "Phu Nhuan Jewelry"), ("엔터·미디어", "YEG.VN", "Yeah1 Group"), ("해운·물류", "GMD.VN", "Gemadept Corp"),
        ("건설·인프라", "VCG.VN", "Vinaconex"), ("기계·로봇", "REE.VN", "REE Corp"), ("지주회사", "VIC.VN", "Vingroup"),
        ("소매·유통", "MWG.VN", "Mobile World Inv"), ("제약·CDMO", "IMP.VN", "Imexpharm"), ("IT하드웨어·전자", "DGW.VN", "Digiworld Corp"),
        ("게임", "CMG.VN", "CMC Corp"), ("항공·여행", "HVN.VN", "Vietnam Airlines"), ("섬유·의류", "TCM.VN", "Thanh Cong Textile"),
        ("제지·포장", "DHC.VN", "Dong Hai Ben Tre"), ("가전·디스플레이", "RAL.VN", "Rang Dong Light"), ("인프라·리츠", "VHM.VN", "Vinhomes"),
    ],
    "IN": [
        ("반도체", "TATAELXSI.NS", "Tata Elxsi"), ("AI·소프트웨어", "TCS.NS", "Tata Consultancy"), ("자동차·모빌리티", "M&M.NS", "Mahindra & Mahindra"),
        ("2차전지·배터리", "EXIDEIND.NS", "Exide Industries"), ("조선·해양", "COCHINSHIP.NS", "Cochin Shipyard"), ("방위산업", "HAL.NS", "Hindustan Aeronautics"),
        ("전력기기·원전", "SIEMENS.NS", "Siemens India"), ("철강·비철금속", "TATASTEEL.NS", "Tata Steel"), ("화학·정유", "RELIANCE.NS", "Reliance Industries"),
        ("바이오·헬스케어", "DIVISLAB.NS", "Divi's Laboratories"), ("은행·금융지주", "HDFCBANK.NS", "HDFC Bank"), ("증권·보험", "SBILIFE.NS", "SBI Life Insurance"),
        ("통신서비스", "BHARTIARTL.NS", "Bharti Airtel"), ("유틸리티·전력", "NTPC.NS", "NTPC Ltd"), ("음식료·필수소비", "HINDUNILVR.NS", "Hindustan Unilever"),
        ("화장품·뷰티", "DABUR.NS", "Dabur India"), ("엔터·미디어", "ZEEL.NS", "Zee Entertainment"), ("해운·물류", "ADANIPORTS.NS", "Adani Ports"),
        ("건설·인프라", "LT.NS", "Larsen & Toubro"), ("기계·로봇", "ABB.NS", "ABB India"), ("지주회사", "BAJAJFINSV.NS", "Bajaj Finserv"),
        ("소매·유통", "DMART.NS", "Avenue Supermarts"), ("제약·CDMO", "SUNPHARMA.NS", "Sun Pharma"), ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies"),
        ("게임", "NAZARA.NS", "Nazara Technologies"), ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"), ("섬유·의류", "PAGEIND.NS", "Page Industries"),
        ("제지·포장", "JKPAPER.NS", "JK Paper"), ("가전·디스플레이", "HAVELLS.NS", "Havells India"), ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

FALLBACK_DIVIDEND_UNIVERSE = [
    {"ticker": "054800", "yf_ticker": "054800.KQ", "name": "아이디스홀딩스", "market": "KR", "sector": "영상보안·지주", "is_preferred": False, "parent_ticker": "054800", "parent_name": "아이디스홀딩스"},
    {"ticker": "418470", "yf_ticker": "418470.KQ", "name": "KT밀리의서재", "market": "KR", "sector": "독서플랫폼", "is_preferred": False, "parent_ticker": "418470", "parent_name": "KT밀리의서재"},
    {"ticker": "072870", "yf_ticker": "072870.KQ", "name": "메가스터디", "market": "KR", "sector": "교육", "is_preferred": False, "parent_ticker": "072870", "parent_name": "메가스터디"},
    {"ticker": "014440", "yf_ticker": "014440.KS", "name": "영보화학", "market": "KR", "sector": "석유화학", "is_preferred": False, "parent_ticker": "014440", "parent_name": "영보화학"},
    {"ticker": "049520", "yf_ticker": "049520.KQ", "name": "유아이엘", "market": "KR", "sector": "전자부품", "is_preferred": False, "parent_ticker": "049520", "parent_name": "유아이엘"},
    {"ticker": "011780", "yf_ticker": "011780.KS", "name": "금호석유", "market": "KR", "sector": "석유화학", "is_preferred": False, "parent_ticker": "011780", "parent_name": "금호석유"},
    {"ticker": "011785", "yf_ticker": "011785.KS", "name": "금호석유우", "market": "KR", "sector": "석유화학", "is_preferred": True, "parent_ticker": "011780", "parent_name": "금호석유"},
    {"ticker": "005380", "yf_ticker": "005380.KS", "name": "현대차", "market": "KR", "sector": "자동차", "is_preferred": False, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "005385", "yf_ticker": "005385.KS", "name": "현대차우", "market": "KR", "sector": "자동차", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "005387", "yf_ticker": "005387.KS", "name": "현대차2우B", "market": "KR", "sector": "자동차", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "461300", "yf_ticker": "461300.KQ", "name": "아이스크림미디어", "market": "KR", "sector": "초등교육", "is_preferred": False, "parent_ticker": "461300", "parent_name": "아이스크림미디어"},
    {"ticker": "052330", "yf_ticker": "052330.KQ", "name": "코텍", "market": "KR", "sector": "상업용디스플레이", "is_preferred": False, "parent_ticker": "052330", "parent_name": "코텍"},
    {"ticker": "069510", "yf_ticker": "069510.KQ", "name": "에스텍", "market": "KR", "sector": "음향부품", "is_preferred": False, "parent_ticker": "069510", "parent_name": "에스텍"},
    {"ticker": "001800", "yf_ticker": "001800.KS", "name": "오리온홀딩스", "market": "KR", "sector": "식품·지주", "is_preferred": False, "parent_ticker": "001800", "parent_name": "오리온홀딩스"},
    {"ticker": "008370", "yf_ticker": "008370.KQ", "name": "원풍", "market": "KR", "sector": "산업용원단", "is_preferred": False, "parent_ticker": "008370", "parent_name": "원풍"},
    {"ticker": "054040", "yf_ticker": "054040.KQ", "name": "한국컴퓨터", "market": "KR", "sector": "전자부품", "is_preferred": False, "parent_ticker": "054040", "parent_name": "한국컴퓨터"},
    {"ticker": "000270", "yf_ticker": "000270.KS", "name": "기아", "market": "KR", "sector": "자동차", "is_preferred": False, "parent_ticker": "000270", "parent_name": "기아"},
    {"ticker": "316140", "yf_ticker": "316140.KS", "name": "우리금융지주", "market": "KR", "sector": "은행금융", "is_preferred": False, "parent_ticker": "316140", "parent_name": "우리금융지주"},
    {"ticker": "001450", "yf_ticker": "001450.KS", "name": "현대해상", "market": "KR", "sector": "손해보험", "is_preferred": False, "parent_ticker": "001450", "parent_name": "현대해상"},
    {"ticker": "023590", "yf_ticker": "023590.KS", "name": "다우기술", "market": "KR", "sector": "IT·금융", "is_preferred": False, "parent_ticker": "023590", "parent_name": "다우기술"},
    {"ticker": "000480", "yf_ticker": "000480.KS", "name": "CR홀딩스", "market": "KR", "sector": "내화물·지주", "is_preferred": False, "parent_ticker": "000480", "parent_name": "CR홀딩스"},
    {"ticker": "095570", "yf_ticker": "095570.KS", "name": "AJ네트웍스", "market": "KR", "sector": "B2B렌탈", "is_preferred": False, "parent_ticker": "095570", "parent_name": "AJ네트웍스"},
    {"ticker": "009680", "yf_ticker": "009680.KS", "name": "모토닉", "market": "KR", "sector": "자동차부품", "is_preferred": False, "parent_ticker": "009680", "parent_name": "모토닉"},
    {"ticker": "025000", "yf_ticker": "025000.KS", "name": "KPX케미칼", "market": "KR", "sector": "정밀화학", "is_preferred": False, "parent_ticker": "025000", "parent_name": "KPX케미칼"},
    {"ticker": "092230", "yf_ticker": "092230.KS", "name": "KPX홀딩스", "market": "KR", "sector": "화학·지주", "is_preferred": False, "parent_ticker": "092230", "parent_name": "KPX홀딩스"},
    {"ticker": "042500", "yf_ticker": "042500.KQ", "name": "링네트", "market": "KR", "sector": "네트워크·AI인프라", "is_preferred": False, "parent_ticker": "042500", "parent_name": "링네트"},
    {"ticker": "136540", "yf_ticker": "136540.KQ", "name": "윈스테크넷", "market": "KR", "sector": "정보보안", "is_preferred": False, "parent_ticker": "136540", "parent_name": "윈스테크넷"},
    {"ticker": "017480", "yf_ticker": "017480.KQ", "name": "삼현철강", "market": "KR", "sector": "철강가공", "is_preferred": False, "parent_ticker": "017480", "parent_name": "삼현철강"},
    {"ticker": "194370", "yf_ticker": "194370.KS", "name": "제이에스코퍼레이션", "market": "KR", "sector": "패션ODM·호텔", "is_preferred": False, "parent_ticker": "194370", "parent_name": "제이에스코퍼레이션"},
    {"ticker": "060980", "yf_ticker": "060980.KS", "name": "HL홀딩스", "market": "KR", "sector": "자동차부품·지주", "is_preferred": False, "parent_ticker": "060980", "parent_name": "HL홀딩스"},
    {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운물류", "is_preferred": False, "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping"},
    {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "석유·가스", "is_preferred": False, "parent_ticker": "0857.HK", "parent_name": "PetroChina"},
    {"ticker": "3988.HK", "yf_ticker": "3988.HK", "name": "Bank of China", "market": "CN", "sector": "은행", "is_preferred": False, "parent_ticker": "3988.HK", "parent_name": "Bank of China"},
    {"ticker": "PRU", "yf_ticker": "PRU", "name": "Prudential Financial", "market": "US", "sector": "보험·자산운용", "is_preferred": False, "parent_ticker": "PRU", "parent_name": "Prudential Financial"},
    {"ticker": "VZ", "yf_ticker": "VZ", "name": "Verizon", "market": "US", "sector": "통신", "is_preferred": False, "parent_ticker": "VZ", "parent_name": "Verizon"},
    {"ticker": "MO", "yf_ticker": "MO", "name": "Altria", "market": "US", "sector": "필수소비재", "is_preferred": False, "parent_ticker": "MO", "parent_name": "Altria"},
    {"ticker": "PFE", "yf_ticker": "PFE", "name": "Pfizer", "market": "US", "sector": "제약바이오", "is_preferred": False, "parent_ticker": "PFE", "parent_name": "Pfizer"},
    {"ticker": "065710", "yf_ticker": "065710.KQ", "name": "서호전기", "market": "KR", "sector": "항만크레인제어", "is_preferred": False, "parent_ticker": "065710", "parent_name": "서호전기"},
]

POSITIVE_TRIGGERS = (
    "공개매수", "자기주식", "소각", "기업가치제고", "밸류업", "대량보유", "배당", "현금배당",
    "주식매수청구", "합병", "분할", "최대주주변경", "단일판매", "수주"
)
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

# ==============================================================================
# 3. 30.0점 만점 통일 정량 채점 엔진 (전 섹션 공통 적용)
# ==============================================================================
def score_30_equity(per=None, pbr=None, roe=None, div_y=None, ret_1m=None, ret_6m=None,
                    pref_spread=0.0, catalyst_bonus=0.0, has_red_flag=False):
    if has_red_flag:
        return 0.0, "Red Flag 공시 감점(0.0점)"

    pts = 0.0
    reasons = []

    pbr_pts = 0.0
    if pbr is not None and pbr > 0:
        if pbr <= 0.35:
            pbr_pts = 6.0
        elif pbr <= 0.60:
            pbr_pts = 4.8
        elif pbr <= 1.00:
            pbr_pts = 3.2
        elif pbr <= 1.80:
            pbr_pts = 1.6
        reasons.append(f"PBR {pbr:.2f}x({pbr_pts:.1f})")
    per_pts = 0.0
    if per is not None and per > 0:
        if per <= 7.0:
            per_pts = 4.0
        elif per <= 11.0:
            per_pts = 3.0
        elif per <= 16.0:
            per_pts = 1.8
        elif per <= 25.0:
            per_pts = 0.8
        reasons.append(f"PER {per:.1f}x({per_pts:.1f})")
    pts += (pbr_pts + per_pts)

    div_pts = 0.0
    if div_y is not None and div_y > 0:
        div_pts = min(7.0, div_y * 1.15)
        reasons.append(f"배당 {div_y:.2f}%({div_pts:.1f})")
    sp_pts = min(2.0, max(0.0, pref_spread * 1.2))
    if sp_pts > 0:
        reasons.append(f"우선주우위 +{pref_spread:.2f}%p({sp_pts:.1f})")
    pts += (div_pts + sp_pts)

    roe_pts = 0.0
    if roe is not None and roe > 0:
        roe_pts = min(4.0, roe * 0.25)
        reasons.append(f"ROE {roe:.1f}%({roe_pts:.1f})")
    mom_pts = 1.5
    if ret_1m is not None and ret_6m is not None:
        if ret_1m > 0 and ret_6m > 0:
            mom_pts = 3.0
        elif ret_1m > 0 or ret_6m > 5.0:
            mom_pts = 2.2
        elif ret_1m < -10.0 and ret_6m < -15.0:
            mom_pts = 0.3
        reasons.append(f"추세 1M {ret_1m:+.1f}%/6M {ret_6m:+.1f}%({mom_pts:.1f})")
    pts += (roe_pts + mom_pts)

    cat_pts = min(4.0, max(0.0, catalyst_bonus))
    if cat_pts > 0:
        reasons.append(f"촉매 +{cat_pts:.1f}")
    pts += cat_pts

    final_score = round(min(30.0, pts), 1)
    return final_score, " · ".join(reasons) if reasons else "기초 데이터 제한"

# ==============================================================================
# 4. [1/5] 7대 거시지표 수집 (FRED + 미 재무부 공식 CSV + YF 4중 통합)
# ==============================================================================
def fetch_treasury_yields_series():
    rows = []
    cur_yr = NOW_DT.year
    for yr in (cur_yr - 1, cur_yr):
        url = f"{TREASURY_CSV_BASE}/{yr}/all?type=daily_treasury_yield_curve&field_tdr_date_value={yr}&page&_format=csv"
        try:
            r = session.get(url, timeout=12)
            if r.status_code == 200 and "Date" in r.text[:200]:
                rows.append(pd.read_csv(io.StringIO(r.text)))
        except Exception:
            pass
    if not rows:
        return pd.DataFrame()
    full = pd.concat(rows, ignore_index=True)
    full["Date_dt"] = pd.to_datetime(full["Date"], errors="coerce")
    return full.dropna(subset=["Date_dt"]).sort_values("Date_dt").reset_index(drop=True)

def fetch_treasury_real_yields_series():
    rows = []
    cur_yr = NOW_DT.year
    for yr in (cur_yr - 1, cur_yr):
        url = f"{TREASURY_CSV_BASE}/{yr}/all?type=daily_treasury_real_yield_curve&field_tdr_date_value={yr}&page&_format=csv"
        try:
            r = session.get(url, timeout=12)
            if r.status_code == 200 and "Date" in r.text[:200]:
                rows.append(pd.read_csv(io.StringIO(r.text)))
        except Exception:
            pass
    if not rows:
        return pd.DataFrame()
    full = pd.concat(rows, ignore_index=True)
    full["Date_dt"] = pd.to_datetime(full["Date"], errors="coerce")
    return full.dropna(subset=["Date_dt"]).sort_values("Date_dt").reset_index(drop=True)

def fetch_fred_csv(series_id):
    url = f"https://fred.stlouisfed.org/graph/fredgraph.csv?id={series_id}"
    try:
        r = session.get(url, timeout=10)
        if r.status_code == 200 and "DATE" in r.text[:100]:
            df = pd.read_csv(io.StringIO(r.text))
            df.columns = ["DATE", "VAL"]
            df["VAL"] = pd.to_numeric(df["VAL"], errors="coerce")
            return df.dropna(subset=["VAL"]).reset_index(drop=True)
    except Exception:
        pass
    return pd.DataFrame()

def _calc_deltas(series_vals):
    s = [float(x) for x in series_vals if x is not None and not math.isnan(float(x))]
    if not s:
        return None, None, None, None, None
    cur = s[-1]
    d1 = cur - s[-2] if len(s) >= 2 else 0.0
    w1 = cur - s[-6] if len(s) >= 6 else (cur - s[0])
    m1 = cur - s[-22] if len(s) >= 22 else (cur - s[0])
    m6 = cur - s[-126] if len(s) >= 126 else (cur - s[0])
    return round(cur, 2), round(d1, 2), round(w1, 2), round(m1, 2), round(m6, 2)

def collect_fred_macro():
    yf_macro = yf.download(["^VIX", "^TNX", "HYG", "TIP", "IEF"], period="9mo", progress=False, auto_adjust=True)
    close_df = yf_macro["Close"] if isinstance(yf_macro.columns, pd.MultiIndex) else yf_macro

    ust_nom = fetch_treasury_yields_series()
    ust_real = fetch_treasury_real_yields_series()

    # 1) 10년물 명목금리 (DGS10)
    fred_dgs10 = fetch_fred_csv("DGS10")
    if not fred_dgs10.empty:
        dgs10_vals = fred_dgs10["VAL"].tolist()
        dgs10_dt = str(fred_dgs10["DATE"].iloc[-1])
        dgs10_src = "FRED"
    elif not ust_nom.empty and "10 Yr" in ust_nom.columns:
        dgs10_vals = pd.to_numeric(ust_nom["10 Yr"], errors="coerce").dropna().tolist()
        dgs10_dt = ust_nom["Date_dt"].iloc[-1].strftime("%Y-%m-%d")
        dgs10_src = "미 재무부"
    else:
        dgs10_vals = close_df["^TNX"].dropna().tolist() if "^TNX" in close_df else []
        dgs10_dt = TODAY_DASH
        dgs10_src = "YF(^TNX)"
    y10_cur, y10_1d, y10_1w, y10_1m, y10_6m = _calc_deltas(dgs10_vals)

    # 2) 장단기 금리차 10Y-2Y (T10Y2Y)
    fred_t10y2y = fetch_fred_csv("T10Y2Y")
    if not fred_t10y2y.empty:
        sp_vals = fred_t10y2y["VAL"].tolist()
        sp_dt = str(fred_t10y2y["DATE"].iloc[-1])
        sp_src = "FRED"
    elif not ust_nom.empty and "10 Yr" in ust_nom.columns and "2 Yr" in ust_nom.columns:
        s10 = pd.to_numeric(ust_nom["10 Yr"], errors="coerce")
        s2 = pd.to_numeric(ust_nom["2 Yr"], errors="coerce")
        sp_vals = (s10 - s2).dropna().tolist()
        sp_dt = ust_nom["Date_dt"].iloc[-1].strftime("%Y-%m-%d")
        sp_src = "미 재무부(10Y-2Y)"
    else:
        sp_vals = []
        sp_dt = TODAY_DASH
        sp_src = "N/A"
    t10_cur, t10_1d, t10_1w, t10_1m, t10_6m = _calc_deltas(sp_vals)

    # 3) 10년물 실질금리 TIPS (DFII10)
    fred_dfii10 = fetch_fred_csv("DFII10")
    if not fred_dfii10.empty:
        tips_vals = fred_dfii10["VAL"].tolist()
        tips_dt = str(fred_dfii10["DATE"].iloc[-1])
        tips_src = "FRED"
    elif not ust_real.empty and "10 Yr" in ust_real.columns:
        tips_vals = pd.to_numeric(ust_real["10 Yr"], errors="coerce").dropna().tolist()
        tips_dt = ust_real["Date_dt"].iloc[-1].strftime("%Y-%m-%d")
        tips_src = "미 재무부(TIPS)"
    elif "TIP" in close_df and "IEF" in close_df and y10_cur is not None:
        ratio = (close_df["TIP"] / close_df["IEF"]).dropna()
        base_r = float(ratio.iloc[-1])
        tips_vals = [round(y10_cur - 2.30 - (float(r) - base_r) * 28.0, 2) for r in ratio.tolist()]
        tips_dt = TODAY_DASH
        tips_src = "미 재무부/TIP-IEF"
    else:
        tips_vals = []
        tips_dt = TODAY_DASH
        tips_src = "N/A"
    tips_cur, tips_1d, tips_1w, tips_1m, tips_6m = _calc_deltas(tips_vals)

    # 4) VIX 변동성 지수 (VIXCLS)
    fred_vix = fetch_fred_csv("VIXCLS")
    if not fred_vix.empty:
        vix_vals = fred_vix["VAL"].tolist()
        vix_dt = str(fred_vix["DATE"].iloc[-1])
        vix_src = "FRED"
    else:
        vix_vals = close_df["^VIX"].dropna().tolist() if "^VIX" in close_df else []
        vix_dt = TODAY_DASH
        vix_src = "YF(^VIX)"
    vix_cur, vix_1d, vix_1w, vix_1m, vix_6m = _calc_deltas(vix_vals)

    # 5) 하이일드 실효수익률 (BAMLH0A0HYM2EY) & 6) 하이일드 스프레드 (BAMLH0A0HYM2)
    fred_hy_y = fetch_fred_csv("BAMLH0A0HYM2EY")
    fred_hy_s = fetch_fred_csv("BAMLH0A0HYM2")
    if not fred_hy_y.empty and not fred_hy_s.empty:
        hy_y_vals = fred_hy_y["VAL"].tolist()
        hy_s_vals = fred_hy_s["VAL"].tolist()
        hy_dt = str(fred_hy_s["DATE"].iloc[-1])
        hy_src = "FRED"
    else:
        hyg_s = close_df["HYG"].dropna().tolist() if "HYG" in close_df else []
        ref_10y = y10_cur if y10_cur is not None else 4.20
        if hyg_s:
            base_hyg = hyg_s[-1]
            hy_y_vals = [round(7.45 - (px - base_hyg) * 0.14, 2) for px in hyg_s]
            hy_s_vals = [round(max(2.65, est_y - ref_10y + 1.65), 2) for est_y in hy_y_vals]
        else:
            hy_y_vals = [7.45]
            hy_s_vals = [3.25]
        hy_dt = TODAY_DASH
        hy_src = "YF(HYG-OAS보정)"
    hyy_cur, hyy_1d, hyy_1w, hyy_1m, hyy_6m = _calc_deltas(hy_y_vals)
    hys_cur, hys_1d, hys_1w, hys_1m, hys_6m = _calc_deltas(hy_s_vals)

    # 7) 시카고연준 국가금융상황지수 (NFCI)
    fred_nfci = fetch_fred_csv("NFCI")
    if not fred_nfci.empty:
        nfci_vals = fred_nfci["VAL"].tolist()
        nfci_dt = str(fred_nfci["DATE"].iloc[-1])
        nfci_src = "FRED"
    else:
        v_now = vix_cur if vix_cur is not None else 16.0
        s_now = hys_cur if hys_cur is not None else 3.25
        nfci_est = round(-0.55 + (v_now - 16.0) * 0.025 + (s_now - 3.25) * 0.18, 2)
        nfci_vals = [nfci_est - 0.03, nfci_est - 0.02, nfci_est - 0.01, nfci_est - 0.01, nfci_est - 0.005, nfci_est]
        nfci_dt = TODAY_DASH
        nfci_src = "프록시(VIX·HY)"
    nfci_cur, nfci_1d, nfci_1w, nfci_1m, nfci_6m = _calc_deltas(nfci_vals)

    def _judge(code, val):
        if val is None:
            return "데이터 점검"
        if code == "BAMLH0A0HYM2":
            return "[GREEN:신용안정(위험선호)]" if val < 3.8 else ("[PURPLE:신용경계]" if val < 5.0 else "[RED:신용경색경보]")
        if code == "BAMLH0A0HYM2EY":
            return "[BLUE:적정수익률밴드]" if val < 8.0 else "[RED:조달금리부담]"
        if code == "VIXCLS":
            return "[GREEN:저변동성안정]" if val < 18.0 else ("[PURPLE:변동성확대]" if val < 25.0 else "[RED:공포국면]")
        if code == "T10Y2Y":
            return "[GREEN:정상우상향]" if val > 0.15 else ("[PURPLE:플래트닝변곡]" if val >= -0.1 else "[RED:장단기역전]")
        if code == "DGS10":
            return "[BLUE:중립금리밴드]" if val < 4.5 else "[RED:고금리압박]"
        if code == "DFII10":
            return "[BLUE:실질금리안정]" if val < 2.2 else "[PURPLE:실질금리긴축]"
        if code == "NFCI":
            return "[GREEN:금융여건완화]" if val < 0 else "[RED:금융여건긴축]"
        return "[BLUE:정상]"

    return [
        {"name": f"하이일드 스프레드 ({hy_src})", "series_id": "BAMLH0A0HYM2", "date": hy_dt, "unit": "%p",
         "latest": hys_cur, "d1": hys_1d, "w1": hys_1w, "m1": hys_1m, "m6": hys_6m, "regime": _judge("BAMLH0A0HYM2", hys_cur)},
        {"name": f"하이일드 실효수익률 ({hy_src})", "series_id": "BAMLH0A0HYM2EY", "date": hy_dt, "unit": "%",
         "latest": hyy_cur, "d1": hyy_1d, "w1": hyy_1w, "m1": hyy_1m, "m6": hyy_6m, "regime": _judge("BAMLH0A0HYM2EY", hyy_cur)},
        {"name": f"VIX 변동성 지수 ({vix_src})", "series_id": "VIXCLS", "date": vix_dt, "unit": "pt",
         "latest": vix_cur, "d1": vix_1d, "w1": vix_1w, "m1": vix_1m, "m6": vix_6m, "regime": _judge("VIXCLS", vix_cur)},
        {"name": f"장단기 금리차 10Y-2Y ({sp_src})", "series_id": "T10Y2Y", "date": sp_dt, "unit": "%p",
         "latest": t10_cur, "d1": t10_1d, "w1": t10_1w, "m1": t10_1m, "m6": t10_6m, "regime": _judge("T10Y2Y", t10_cur)},
        {"name": f"미국채 10년물 명목금리 ({dgs10_src})", "series_id": "DGS10", "date": dgs10_dt, "unit": "%",
         "latest": y10_cur, "d1": y10_1d, "w1": y10_1w, "m1": y10_1m, "m6": y10_6m, "regime": _judge("DGS10", y10_cur)},
        {"name": f"미국채 10년물 실질금리 TIPS ({tips_src})", "series_id": "DFII10", "date": tips_dt, "unit": "%",
         "latest": tips_cur, "d1": tips_1d, "w1": tips_1w, "m1": tips_1m, "m6": tips_6m, "regime": _judge("DFII10", tips_cur)},
        {"name": f"시카고연준 금융상황지수 ({nfci_src})", "series_id": "NFCI", "date": nfci_dt, "unit": "idx",
         "latest": nfci_cur, "d1": nfci_1d, "w1": nfci_1w, "m1": nfci_1m, "m6": nfci_6m, "regime": _judge("NFCI", nfci_cur)},
    ]

# ==============================================================================
# 5. OpenDART & SEC EDGAR 기업코드/CIK 캐시 및 실시간 지표 수집기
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

def load_sec_cik_map():
    """SEC 공식 company_tickers.json을 캐시하여 10자리 CIK -> (티커, 영문사명) 매핑 반환"""
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_file = os.path.join(CACHE_DIR, f"sec_cik_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    try:
        r = requests.get(SEC_TICKERS_URL, headers=SEC_HEADERS, timeout=20)
        if r.status_code == 200:
            raw = r.json()
            cik_map = {}
            for _, info in raw.items():
                cik_pad = str(info.get("cik_str", "")).zfill(10)
                tkr = str(info.get("ticker", "")).strip().upper()
                title = str(info.get("title", "")).strip()
                if cik_pad and tkr and cik_pad not in cik_map:
                    cik_map[cik_pad] = {"ticker": tkr, "name": title}
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(cik_map, f)
            return cik_map
    except Exception:
        pass
    return {}

def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15):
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
            out.append({
                "date": rdt,
                "title": rnm,
                "doc_id": rno,
                "url": f"{DART_VIEW_BASE}{rno}" if rno else "",
                "is_today": rdt == TODAY_STR,
                "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
            })
        return out
    except Exception:
        return []

def fetch_kr_realtime(stock_code):
    res = {"price": None, "chg_1d_pct": None, "per": None, "pbr": None, "div_yield_pct": None}
    try:
        b = session.get(f"{NAVER_M_BASE}/{stock_code}/basic", timeout=6).json()
        res["price"] = safe_float(b.get("closePrice"))
        res["chg_1d_pct"] = safe_float(b.get("fluctuationsRatio"))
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
    out = {"price": None, "chg_1d_pct": None, "ret_1w_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
           "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None, "mcap": None}
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="7mo")
        if not hist.empty and len(hist) >= 2:
            closes = hist["Close"].dropna()
            c_now = float(closes.iloc[-1])
            out["price"] = round(c_now, 2)
            out["chg_1d_pct"] = round((c_now / float(closes.iloc[-2]) - 1) * 100, 2)
            if len(closes) >= 6:
                out["ret_1w_pct"] = round((c_now / float(closes.iloc[-6]) - 1) * 100, 2)
            if len(closes) >= 22:
                out["ret_1m_pct"] = round((c_now / float(closes.iloc[-22]) - 1) * 100, 2)
            out["ret_6m_pct"] = round((c_now / float(closes.iloc[0]) - 1) * 100, 2)
        info = tk.info or {}
        out["per"] = safe_float(info.get("trailingPE") or info.get("forwardPE"))
        out["pbr"] = safe_float(info.get("priceToBook"))
        roe = safe_float(info.get("returnOnEquity"))
        if roe is not None:
            out["roe_pct"] = round(roe * 100 if abs(roe) < 3 else roe, 2)
        dy = safe_float(info.get("dividendYield"))
        if dy is not None:
            out["div_yield_pct"] = round(dy * 100 if dy < 0.35 else dy, 2)
        out["mcap"] = safe_float(info.get("marketCap"))
    except Exception:
        pass
    return out

# ==============================================================================
# 6. [2/5] 글로벌 10개 권역 ETF & 8개국 30업종(240종목) + 국가별 구루 Top5/Bottom5 산출
# ==============================================================================
def collect_region_etfs():
    def _one(etf):
        m = fetch_yf_single(etf["ticker"])
        trend = "[GREEN:강세정배열]" if (m["ret_1m_pct"] or 0) > 0 and (m["ret_6m_pct"] or 0) > 0 else (
            "[PURPLE:단기반등/혼조]" if (m["ret_1m_pct"] or 0) > 0 or (m["ret_6m_pct"] or 0) > 0 else "[RED:하락추세]"
        )
        return {
            "region": etf["region"], "ticker": etf["ticker"], "name": etf["name"],
            "price": m["price"], "chg_1d_pct": m["chg_1d_pct"], "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": m["ret_1m_pct"], "ret_6m_pct": m["ret_6m_pct"], "trend": trend,
        }
    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_one, REGION_ETFS))

def collect_country_sector_leaders():
    all_tickers = []
    for c_rows in COUNTRY_SECTOR_LEADERS.values():
        for _, tkr, _ in c_rows:
            all_tickers.append(tkr)

    batch_df = yf.download(all_tickers, period="7mo", group_by="ticker", progress=False, threads=True, auto_adjust=True)

    country_summaries = []
    country_guru_picks = {}
    sector_matrix = {sec: {"sector": sec} for sec, _, _ in COUNTRY_SECTOR_LEADERS["KR"]}

    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        c_scores, c_1m, c_6m = [], [], []
        strong_cnt, hold_cnt, trim_cnt, avoid_cnt = 0, 0, 0, 0
        country_items = []

        for sector, tkr, name in rows:
            try:
                sub = batch_df[tkr]["Close"].dropna() if isinstance(batch_df.columns, pd.MultiIndex) else batch_df["Close"].dropna()
            except Exception:
                sub = pd.Series(dtype=float)

            if sub.empty or len(sub) < 5:
                fb = fetch_yf_single(tkr)
                if fb["price"] is None:
                    cell = f"{name} ([RED:N/A · 데이터점검])"
                    sector_matrix[sector][country] = cell
                    avoid_cnt += 1
                    country_items.append({
                        "sector": sector, "ticker": tkr, "name": name,
                        "score_30": 0.0, "status": "매도", "ret_1m": 0.0, "ret_6m": 0.0, "dd52": 0.0
                    })
                    continue
                r1m = fb["ret_1m_pct"] or 0.0
                r6m = fb["ret_6m_pct"] or 0.0
                ma20_gap, ma60_gap, dd52 = 0.0, 0.0, 0.0
            else:
                c_now = float(sub.iloc[-1])
                r1m = round((c_now / float(sub.iloc[-22]) - 1) * 100, 2) if len(sub) >= 22 else 0.0
                r6m = round((c_now / float(sub.iloc[0]) - 1) * 100, 2)
                ma20 = float(sub.tail(20).mean())
                ma60 = float(sub.tail(60).mean()) if len(sub) >= 60 else ma20
                hi52 = float(sub.max())
                ma20_gap = round((c_now / ma20 - 1) * 100, 1)
                ma60_gap = round((c_now / ma60 - 1) * 100, 1)
                dd52 = round((c_now / hi52 - 1) * 100, 1)

            pts = 10.0
            pts += min(8.0, max(-6.0, r6m * 0.25))
            pts += min(6.0, max(-4.0, r1m * 0.35))
            pts += 3.5 if ma20_gap > 0 and ma60_gap > 0 else (1.5 if ma60_gap > 0 else -2.0)
            pts += 2.5 if dd52 > -8.0 else (0.5 if dd52 > -18.0 else -2.0)
            sc30 = round(min(30.0, max(0.0, pts)), 1)

            c_scores.append(sc30)
            c_1m.append(r1m)
            c_6m.append(r6m)

            if sc30 >= 22.0:
                status = "적극보유"
                tag = f"[GREEN:{sc30:.1f}/30점 · 적극보유]"
                strong_cnt += 1
            elif sc30 >= 15.0:
                status = "보유"
                tag = f"[BLUE:{sc30:.1f}/30점 · 보유]"
                hold_cnt += 1
            elif sc30 >= 9.0:
                status = "관망"
                tag = f"[PURPLE:{sc30:.1f}/30점 · 관망]"
                trim_cnt += 1
            else:
                status = "매도"
                tag = f"[RED:{sc30:.1f}/30점 · 매도]"
                avoid_cnt += 1

            sector_matrix[sector][country] = f"{name} ({tag})"
            country_items.append({
                "sector": sector, "ticker": tkr, "name": name,
                "score_30": sc30, "status": status, "ret_1m": r1m, "ret_6m": r6m, "dd52": dd52
            })

        # 국가별 구루 심층 분석용: 초록/파랑 우선 상위 5개 & 빨강/보라 하위 5개 추출
        sorted_desc = sorted(country_items, key=lambda x: (x["score_30"], x["ret_6m"]), reverse=True)
        green_blue = [x for x in sorted_desc if x["status"] in ("적극보유", "보유")]
        if len(green_blue) >= 5:
            watch_top5 = green_blue[:5]
        else:
            # 해당 국가에 초록/파랑 종목이 5개 미만인 경우 차순위(보라)로 보완 표기
            watch_top5 = sorted_desc[:5]

        red_purple = [x for x in sorted_desc if x["status"] in ("매도", "관망")]
        avoid_bottom5 = list(reversed(red_purple[-5:])) if len(red_purple) >= 5 else list(reversed(sorted_desc[-5:]))

        country_guru_picks[country] = {
            "attention_top5_green_blue": watch_top5,
            "sell_watch_bottom5_red_purple": avoid_bottom5,
        }

        country_summaries.append({
            "country": country,
            "avg_score_30": round(sum(c_scores) / len(c_scores), 1) if c_scores else 0.0,
            "avg_1m_pct": round(sum(c_1m) / len(c_1m), 2) if c_1m else 0.0,
            "avg_6m_pct": round(sum(c_6m) / len(c_6m), 2) if c_6m else 0.0,
            "strong_hold": strong_cnt,
            "hold": hold_cnt,
            "trim_watch": trim_cnt,
            "avoid": avoid_cnt,
        })

    return country_summaries, list(sector_matrix.values()), country_guru_picks

# ==============================================================================
# 7. [3/5] 코어·관찰 8종목 & 배당성장 Top 30 (직전 리포트 대비 순위 변동 추적)
# ==============================================================================
def load_previous_dividend_ranks():
    """직전 발급된 리포트의 배당성장주 Top 30 순위({ticker: rank})를 로드"""
    if os.path.exists(RANK_STATE_PATH):
        try:
            with open(RANK_STATE_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and data:
                return {str(k): int(v) for k, v in data.items()}
        except Exception:
            pass

    # 상태 파일이 없을 경우 기존 아티팩트(berkshire_ledger_*.json)에서 가장 최근 파일 탐색
    ledgers = sorted(glob.glob(os.path.join(REPORT_DIR, "berkshire_ledger_*.json")))
    if ledgers:
        try:
            with open(ledgers[-1], "r", encoding="utf-8") as f:
                prev_payload = json.load(f)
            prev_list = prev_payload.get("dividend_top30") or []
            rank_map = {}
            for idx, item in enumerate(prev_list, 1):
                tkr = str(item.get("ticker", "")).strip()
                rk = int(item.get("rank") or idx)
                if tkr:
                    rank_map[tkr] = rk
            if rank_map:
                return rank_map
        except Exception:
            pass
    return {}

def save_current_dividend_ranks(div_top30):
    os.makedirs(REPORT_DIR, exist_ok=True)
    rank_map = {str(item["ticker"]): int(item["rank"]) for item in div_top30}
    try:
        with open(RANK_STATE_PATH, "w", encoding="utf-8") as f:
            json.dump(rank_map, f, ensure_ascii=False, indent=2)
    except Exception:
        pass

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
        triggers = [d for d in disc if d["is_trigger"]]
        cat_bonus = 3.5 if triggers else 2.0

        sc30, proof = score_30_equity(
            per=per, pbr=pbr, roe=roe, div_y=div_y,
            ret_1m=yf_m["ret_1m_pct"], ret_6m=yf_m["ret_6m_pct"],
            catalyst_bonus=cat_bonus, has_red_flag=len(red_flags) > 0
        )

        latest_d = disc[0] if disc else None
        return {
            "ticker": sc, "name": meta["name"], "group": meta["group"],
            "weight_band": meta["weight_band"], "track": meta["track"],
            "price": price, "chg_1d_pct": rt["chg_1d_pct"] or yf_m["chg_1d_pct"],
            "per": per, "pbr": pbr, "roe_pct": roe, "div_yield_pct": div_y,
            "score_30": sc30, "score_proof": proof,
            "has_red_flag": len(red_flags) > 0,
            "latest_disclosure": f"{latest_d['date']} · {latest_d['title']} (doc_id:{latest_d['doc_id']})" if latest_d else "N/A",
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_one, CORE_WATCH_UNIVERSE.items()))

def build_dividend_top30(code_to_corp):
    prev_ranks = load_previous_dividend_ranks()
    raw_stocks = []
    if os.path.exists(CONFIG_PATH):
        try:
            with open(CONFIG_PATH, "r", encoding="utf-8") as f:
                cfg = json.load(f)
            raw_stocks = cfg.get("dividend_growth_universe") or cfg.get("stocks") or []
        except Exception:
            pass
    if len(raw_stocks) < 32:
        seen_t = {s.get("ticker") for s in raw_stocks}
        for fb in FALLBACK_DIVIDEND_UNIVERSE:
            if fb["ticker"] not in seen_t:
                raw_stocks.append(fb)

    def _eval_stock(s):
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
            disc = fetch_dart_disclosures(code_to_corp.get(tkr, ""), bgn_de=D30_STR, page_count=8)
            has_rf = any(d["is_red_flag"] for d in disc)
            has_tr = any(d["is_trigger"] for d in disc)
        else:
            ym = fetch_yf_single(yf_t)
            price, per, pbr, div_y, roe = ym["price"], ym["per"], ym["pbr"], ym["div_yield_pct"], ym["roe_pct"]
            has_rf, has_tr = False, False

        return {
            **s,
            "price": price, "per": per, "pbr": pbr, "roe_pct": roe, "div_yield_pct": div_y,
            "ret_1m_pct": ym["ret_1m_pct"], "ret_6m_pct": ym["ret_6m_pct"],
            "has_red_flag": has_rf, "has_trigger": has_tr,
        }

    with ThreadPoolExecutor(max_workers=10) as ex:
        evaluated = list(ex.map(_eval_stock, raw_stocks))

    groups = {}
    for row in evaluated:
        if row["price"] is None or row["has_red_flag"]:
            continue
        p_tkr = row.get("parent_ticker") or row["ticker"]
        groups.setdefault(p_tkr, []).append(row)

    ranked = []
    for p_tkr, members in groups.items():
        common = next((m for m in members if not m.get("is_preferred")), members[0])
        prefs = [m for m in members if m.get("is_preferred")]
        best = common
        pref_spread = 0.0
        if prefs:
            best_pref = max(prefs, key=lambda x: x["div_yield_pct"] or 0.0)
            c_div = common["div_yield_pct"] or 0.0
            p_div = best_pref["div_yield_pct"] or 0.0
            if p_div > c_div:
                pref_spread = round(p_div - c_div, 2)
                best = best_pref

        sc30, proof = score_30_equity(
            per=best["per"], pbr=best["pbr"], roe=best["roe_pct"], div_y=best["div_yield_pct"],
            ret_1m=best["ret_1m_pct"], ret_6m=best["ret_6m_pct"],
            pref_spread=pref_spread, catalyst_bonus=2.5 if best["has_trigger"] else 1.0,
            has_red_flag=False
        )
        ranked.append({
            "ticker": best["ticker"],
            "name": best["name"],
            "market": best.get("market", "KR"),
            "sector": best.get("sector", ""),
            "price": best["price"],
            "per": best["per"],
            "pbr": best["pbr"],
            "roe_pct": best["roe_pct"],
            "div_yield_pct": best["div_yield_pct"],
            "pref_spread_pct": pref_spread,
            "score_30": sc30,
            "selection_proof": proof,
        })

    # 1위부터 30위까지 엄격 내림차순 정렬 (동점 시 배당률 -> 저PBR 순)
    ranked.sort(key=lambda x: (x["score_30"], x["div_yield_pct"] or 0.0, -(x["pbr"] or 99.0)), reverse=True)
    top30 = ranked[:30]
    for idx, item in enumerate(top30, 1):
        item["rank"] = idx
        tkr = str(item["ticker"])
        if not prev_ranks:
            item["prev_rank"] = None
            item["rank_change"] = 0
            item["rank_display"] = f"{idx} (기준)"
        elif tkr in prev_ranks:
            p_rk = prev_ranks[tkr]
            diff = p_rk - idx  # 1위 -> 3위면 1 - 3 = -2
            item["prev_rank"] = p_rk
            item["rank_change"] = diff
            if diff > 0:
                item["rank_display"] = f"{idx} (+{diff})"
            elif diff < 0:
                item["rank_display"] = f"{idx} ({diff})"
            else:
                item["rank_display"] = f"{idx} (0)"
        else:
            item["prev_rank"] = None
            item["rank_change"] = None
            item["rank_display"] = f"{idx} (NEW)"

    return len(evaluated), len(groups), top30

# ==============================================================================
# 8. [4/5] 한·미 미편입 신규 공시·촉매 레이더 (한국 DART & 미국 SEC EDGAR 일간·주간·월간 Top 5)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
    for page in range(1, 7):
        if not DART_API_KEY:
            break
        try:
            res = session.get(
                f"{DART_API_BASE}/list.json",
                params={"crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR, "page_no": page, "page_count": 100},
                timeout=12,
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
                        "ticker": sc, "name": cname, "events": [],
                        "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "raw_pts": 0.0
                    })
                    entry["events"].append({"date": rdt, "title": rnm, "doc_id": rno})
                    entry["monthly_cnt"] += 1
                    w_pts = 4.0 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3.0 if "대량보유" in rnm else 2.0)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["raw_pts"] += w_pts * 2.5
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["raw_pts"] += w_pts * 1.5
                    else:
                        entry["raw_pts"] += w_pts
        except Exception:
            break

    all_hits = list(radar_map.values())
    daily_top = [dict(x) for x in sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["raw_pts"], reverse=True)[:5]]
    weekly_top = [dict(x) for x in sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["raw_pts"], reverse=True)[:5]]
    monthly_top = [dict(x) for x in sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["raw_pts"]), reverse=True)[:5]]

    cache_rt = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            sc = it["ticker"]
            if sc not in cache_rt:
                rt = fetch_kr_realtime(sc)
                ym = fetch_yf_single(f"{sc}.KS")
                if ym["price"] is None:
                    ym = fetch_yf_single(f"{sc}.KQ")
                cat_b = min(4.0, it["raw_pts"] * 0.4)
                sc30, proof = score_30_equity(
                    per=rt["per"] or ym["per"], pbr=rt["pbr"] or ym["pbr"], roe=ym["roe_pct"],
                    div_y=rt["div_yield_pct"] if rt["div_yield_pct"] is not None else ym["div_yield_pct"],
                    ret_1m=ym["ret_1m_pct"], ret_6m=ym["ret_6m_pct"], catalyst_bonus=cat_b
                )
                cache_rt[sc] = {
                    "price": rt["price"] or ym["price"],
                    "per": rt["per"] or ym["per"],
                    "pbr": rt["pbr"] or ym["pbr"],
                    "div_yield_pct": rt["div_yield_pct"] if rt["div_yield_pct"] is not None else ym["div_yield_pct"],
                    "score_30": sc30,
                    "score_proof": proof,
                }
            m = cache_rt[sc]
            evs = it.get("events") or []
            ev0 = evs[0] if evs else {"date": TODAY_STR, "title": "주요 공시", "doc_id": "N/A"}
            it["price"] = m["price"]
            it["per"] = m["per"]
            it["pbr"] = m["pbr"]
            it["div_yield_pct"] = m["div_yield_pct"]
            it["score_30"] = m["score_30"]
            it["score_proof"] = m["score_proof"]
            it["top_event"] = f"{ev0['date']} · {ev0['title']} (doc_id:{ev0['doc_id']})"
            it.pop("events", None)

    return {"daily_top5": daily_top, "weekly_top5": weekly_top, "monthly_top5": monthly_top}

def _parse_sec_atom_feed(form_type, cik_map, count=100):
    """SEC EDGAR 공식 Atom 실시간 공시 피드 파싱 (실제 Accession Number 및 공시 제목 추출)"""
    entries = []
    try:
        r = requests.get(
            SEC_RSS_BASE,
            params={"action": "getcurrent", "type": form_type, "company": "", "dateb": "", "owner": "include", "start": 0, "count": count, "output": "atom"},
            headers=SEC_HEADERS,
            timeout=15,
        )
        if r.status_code != 200 or "<feed" not in r.text[:400]:
            return entries
        root = ET.fromstring(r.text)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        for ent in root.findall("atom:entry", ns):
            title_txt = (ent.findtext("atom:title", default="", namespaces=ns) or "").strip()
            updated_txt = (ent.findtext("atom:updated", default="", namespaces=ns) or "").strip()
            summary_txt = (ent.findtext("atom:summary", default="", namespaces=ns) or "").strip()
            id_txt = (ent.findtext("atom:id", default="", namespaces=ns) or "").strip()

            # title 예: "8-K - Apple Inc. (0000320193) (Filer)" 또는 "SC 13D/A - ... (0001234567) (Subject)"
            cik_m = re.search(r"\((\d{10})\)", title_txt)
            if not cik_m:
                continue
            cik_pad = cik_m.group(1)
            meta = cik_map.get(cik_pad)
            if not meta:
                continue

            # Accession Number 추출 (id 예: urn:tag:sec.gov,2008:accession-number=0001193125-26-123456)
            acc_m = re.search(r"(\d{10}-\d{2}-\d{6})", id_txt) or re.search(r"(\d{10}-\d{2}-\d{6})", summary_txt)
            doc_id = acc_m.group(1) if acc_m else "SEC-EDGAR"
            filed_dt = updated_txt[:10] if len(updated_txt) >= 10 else TODAY_DASH

            # summary 내 Item 정보 정제 (예: "Item 8.01: Other Events", "Item 2.02: Results of Operations")
            clean_sum = re.sub(r"<[^>]+>", " ", summary_txt)
            clean_sum = re.sub(r"\s+", " ", clean_sum).strip()
            item_m = re.findall(r"Item\s+\d+\.\d+[^<;]*", clean_sum)
            item_desc = " / ".join(item_m[:2]) if item_m else (title_txt.split(" - ")[0].strip() + " Filing")

            entries.append({
                "ticker": meta["ticker"],
                "name": meta["name"],
                "form": form_type,
                "doc_id": doc_id,
                "filed_at": filed_dt,
                "event_desc": item_desc[:90],
            })
    except Exception:
        pass
    return entries

def _parse_sec_efts_window(start_dt, end_dt, cik_map):
    """SEC EDGAR EFTS 전문검색 API로 주간/월간 주요 촉매 공시(자사주·공개매수·행동주의·특별배당) 수집"""
    hits_out = []
    queries = [
        ('"share repurchase" OR "tender offer" OR "special dividend"', "8-K,SC TO-T,SC TO-I"),
        ('"beneficial ownership" OR "activist" OR "strategic alternatives"', "SC 13D,SC 13D/A"),
    ]
    for q_str, forms in queries:
        try:
            r = requests.get(
                SEC_SEARCH_URL,
                params={"q": q_str, "dateRange": "custom", "startdt": start_dt, "enddt": end_dt, "forms": forms},
                headers=SEC_HEADERS,
                timeout=15,
            )
            if r.status_code != 200:
                continue
            data = r.json()
            for h in ((data.get("hits") or {}).get("hits") or [])[:40]:
                src = h.get("_source") or {}
                ciks = src.get("ciks") or []
                tkr, cname = "", ""
                for c in ciks:
                    c_pad = str(c).zfill(10)
                    if c_pad in cik_map:
                        tkr = cik_map[c_pad]["ticker"]
                        cname = cik_map[c_pad]["name"]
                        break
                if not tkr:
                    tkrs = src.get("tickers") or []
                    if tkrs:
                        tkr = str(tkrs[-1]).strip().upper()
                        dnames = src.get("display_names") or [tkr]
                        cname = str(dnames[-1]).split("(")[0].strip()
                if not tkr or not re.match(r"^[A-Z]{1,5}$", tkr):
                    continue

                form_nm = str(src.get("form") or "8-K").strip()
                adsh = str(src.get("adsh") or h.get("_id", "")).split(":")[0].strip()
                f_date = str(src.get("file_date") or end_dt).strip()
                items = src.get("items") or []
                desc = f"{form_nm} ({', '.join(items[:2])})" if items else f"{form_nm} Catalyst Filing"

                hits_out.append({
                    "ticker": tkr,
                    "name": cname,
                    "form": form_nm,
                    "doc_id": adsh if adsh else "SEC-EFTS",
                    "filed_at": f_date,
                    "event_desc": desc[:90],
                })
        except Exception:
            pass
    return hits_out

def scan_us_new_radar(excluded_tickers, cik_map):
    """미국 SEC EDGAR 실제 공시 데이터 기반 일간 · 주간 · 월간 Top 5 각각 선정"""
    radar_map = {}

    def _register_hit(hit):
        tkr = hit["ticker"]
        if not tkr or not re.match(r"^[A-Z]{1,5}$", tkr) or tkr in excluded_tickers:
            return
        entry = radar_map.setdefault(tkr, {
            "ticker": tkr, "name": hit["name"], "events": [],
            "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "raw_pts": 0.0
        })
        # 동일 doc_id 중복 제거
        if any(e["doc_id"] == hit["doc_id"] for e in entry["events"]):
            return
        entry["events"].append(hit)
        entry["monthly_cnt"] += 1

        f_nm = hit["form"].upper()
        w_pts = 4.0 if ("13D" in f_nm or "TO" in f_nm) else (3.0 if "8-K" in f_nm else 2.2)
        f_dt = hit["filed_at"]
        if f_dt >= US_D1_DASH:
            entry["daily_cnt"] += 1
            entry["raw_pts"] += w_pts * 2.5
        elif f_dt >= US_D7_DASH:
            entry["weekly_cnt"] += 1
            entry["raw_pts"] += w_pts * 1.5
        else:
            entry["raw_pts"] += w_pts

    # 1) SEC EDGAR 실시간 Atom 피드 (일간·최근 공시 확보: 8-K, SC 13D, SC TO-I, SC TO-T)
    for f_type in ("8-K", "SC 13D", "SC 13D/A", "SC TO-I", "SC TO-T"):
        for h in _parse_sec_atom_feed(f_type, cik_map, count=80):
            _register_hit(h)

    # 2) SEC EDGAR EFTS 전문검색 (최근 30일 자사주·공개매수·행동주의·특별배당 공시 보강)
    for h in _parse_sec_efts_window(US_D30_DASH, TODAY_DASH, cik_map):
        _register_hit(h)

    all_hits = list(radar_map.values())
    # 일간 / 주간 / 월간 후보군 추출 (각 최대 10개 후보를 야후파이낸스로 정량 30점 채점 후 Top 5 확정)
    daily_cands = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["raw_pts"], reverse=True)[:12]
    weekly_cands = sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["raw_pts"], reverse=True)[:12]
    monthly_cands = sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["raw_pts"]), reverse=True)[:14]

    unique_tkrs = {x["ticker"] for grp in (daily_cands, weekly_cands, monthly_cands) for x in grp}
    yf_cache = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        fut_map = {ex.submit(fetch_yf_single, t): t for t in unique_tkrs}
        for fut in as_completed(fut_map):
            t = fut_map[fut]
            yf_cache[t] = fut.result()

    def _finalize_top5(cands):
        scored = []
        for item in cands:
            tkr = item["ticker"]
            ym = yf_cache.get(tkr) or {}
            if ym.get("price") is None or ym["price"] < 3.0:
                continue
            cat_b = min(4.0, item["raw_pts"] * 0.45)
            sc30, proof = score_30_equity(
                per=ym.get("per"), pbr=ym.get("pbr"), roe=ym.get("roe_pct"), div_y=ym.get("div_yield_pct"),
                ret_1m=ym.get("ret_1m_pct"), ret_6m=ym.get("ret_6m_pct"), catalyst_bonus=cat_b
            )
            ev0 = item["events"][0]
            scored.append({
                "ticker": tkr,
                "name": item["name"],
                "form": ev0["form"],
                "doc_id": ev0["doc_id"],
                "filed_at": ev0["filed_at"],
                "price": ym["price"],
                "per": ym.get("per"),
                "pbr": ym.get("pbr"),
                "div_yield_pct": ym.get("div_yield_pct"),
                "score_30": sc30,
                "score_proof": proof,
                "top_event": f"{ev0['filed_at']} · [{ev0['form']}] {ev0['event_desc']} (doc_id:{ev0['doc_id']})",
            })
        scored.sort(key=lambda x: x["score_30"], reverse=True)
        return scored[:5]

    return {
        "daily_top5": _finalize_top5(daily_cands),
        "weekly_top5": _finalize_top5(weekly_cands),
        "monthly_top5": _finalize_top5(monthly_cands),
    }

# ==============================================================================
# 9. [5/5] AI 버크셔 4인 구루 & 깐깐한 김이사 종합 감사 리포트 생성 (Gemini 3.x + 자동 이어쓰기)
# ==============================================================================
def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    safe_json = json.dumps(payload, ensure_ascii=False).replace(" | ", " · ")

    prompt = f"""
너는 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인의 거장으로 구성된 'AI 버크셔 투자감사위원회'이자 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 실시간 통합 원장(JSON)을 바탕으로 투자 의사결정용 종합 감사 리포트를 한국어 마크다운으로 작성하라.

[엄격 준수 규칙]:
1. 원장에 없는 숫자나 공시번호(`doc_id`)를 절대 지어내지 말고, 결측치는 `N/A`로 표기하라.
2. 중요한 투자 의사결정 키워드·종목·점수는 오직 다음 4가지 색상 태그 중 하나만 사용하여 강조하라:
   - `[BLUE:텍스트]` : 코어·관찰 핵심 종목, 저PER·저PBR 가치 안전마진, 벤치마크·거시 안정 신호
   - `[GREEN:텍스트]` : 적극보유(STRONG_HOLD), 보유유지(HOLD), 위험선호(Risk-On), 플러스(+) 강세 추세
   - `[RED:텍스트]` : 매도·제외(AVOID), 위험회피(Risk-Off), 신용경색·변동성 급등 경고, 구조적 하락추세
   - `[PURPLE:텍스트]` : 특수상황 촉매(주식소각·자사주·공개매수·우선주 스프레드·SC 13D), 비중축소·관망(TRIM_OR_WATCH), 금리차 변곡
3. 모든 종목 평가에는 원장의 `score_30`(**`XX.X / 30점`**)과 산출 근거(`score_proof` / `selection_proof`)를 반드시 병기하라. (표 셀 내부에는 절대 `|` 기호를 넣지 마라.)
4. 아래 6개 대섹션과 모든 하위 항목을 생략 없이 끝까지 완전하게 작성하라:

# 0. [FRED 글로벌 거시환경 & 신용·변동성 레이더 (1D · 1W · 1M · 6M)]
- `fred_macro` 7대 지표를 마크다운 표(`지표명 (시리즈ID) | 기준일 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 | 기관 국면 판정`)로 정리하고 하단에 시사점 3줄 요약을 작성하라.

# 1. [코어 보유 4종목 & 지정 관찰 4종목 실시간 점검표 (30점 만점)]
- `core_and_watch_8` 8종목 전체 표와 [리밸런싱 핵심 3줄 요약]을 제시하라.

# 2. [배당성장주 Top 30 선별 결과 및 종목별 선정 증명 (30점 만점)]
- `dividend_top30` 1위부터 30위까지 정렬된 전체 종목(누락 금지)을 표(`순위(변동) | 종목명(티커) | 시장/업종 | 주가 | PER/PBR | 배당률(우선주 스프레드) | 30점 점수 | 선정 증명 근거`)로 작성하라.
- 첫 번째 열 `순위(변동)`에는 원장의 `rank_display` 값(예: `1 (0)`, `3 (-2)`, `5 (+1)`, `12 (NEW)`)을 그대로 표기하여 직전 리포트 대비 순위 등락이 한눈에 보이도록 하라.
- 표 하단에 상위 1~10위, 순위 급등락 종목 및 우선주 스프레드 감사 포인트를 요약하라.

# 3. [한·미 공시·특수상황 레이더 - 일간·주간·월간 Top 5 (30점 만점)]
- (3-1) 대한민국 DART 레이더: `new_radar.kr`의 `daily_top5`, `weekly_top5`, `monthly_top5` 합계 15개 종목을 반드시 `#### 일간 Top 5`, `#### 주간 Top 5`, `#### 월간 Top 5` 소제목으로 구분해 모두 출력하라.
- (3-2) 미국 SEC EDGAR 공시 레이더: `new_radar.us`의 `daily_top5`, `weekly_top5`, `monthly_top5` 합계 15개 종목을 반드시 `#### 일간 Top 5`, `#### 주간 Top 5`, `#### 월간 Top 5` 소제목으로 구분해 실제 SEC 공시 양식(`form`)·접수번호(`doc_id`)·공시내용(`top_event`)과 함께 모두 출력하라.

# 4. [글로벌 10개 권역 ETF 추세 & 8개국 30업종 대표주 보유 의사결정 (30점 만점)]
- (4-1) `region_etfs_10` 10개 권역 대표 ETF 추세 비교표 (`권역 | 티커 | ETF 명칭 | 현재가 | 1D 수익률 | 1W 수익률 | 1M 수익률 | 6M 수익률 | 추세 국면 판정`) 및 자금 흐름 총평.
- (4-2) `country_summaries` 8개국 평균 점수·추세 요약표.
- (4-3) `sector_matrix_30` 30개 업종 × 8개국 전체 보유 의사결정 매트릭스 표.
- 매트릭스 표 바로 아래에 **`#### [4인 구루 국가별 주목 종목 5선 & 매도·관망 종목 5선 심층 분석]`** 소제목을 만들고, 원장의 `country_guru_picks`를 기반으로 **8개국(KR 한국, US 미국, CN 중국, JP 일본, TW 대만, HK 홍콩, VN 베트남, IN 인도) 각각**에 대해:
  1. **이번 분기 주목 종목 5선 (`attention_top5_green_blue` — 초록 `[GREEN:적극보유]` · 파랑 `[BLUE:보유]` 종목 위주 5개):** 각 종목명·업종·30점 점수와 함께 4인 구루(버핏·멍거·단융핑·리루) 관점의 국가별 선정 사유를 구체적으로 정리하라.
  2. **매도·관망 종목 5선 (`sell_watch_bottom5_red_purple` — 빨강 `[RED:매도]` · 보라 `[PURPLE:관망]` 종목 5개):** 각 종목명·업종·30점 점수와 함께 왜 매도 또는 관망 판단을 내렸는지 국가별 거시·업황·추세 리스크를 분석하여 정리하라.

# 5. [AI 버크셔 4인 구루 종합 투자 의견]
- 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인 거장의 종합 비평과 [최우선 실행 액션 3가지]로 마무리하라.

[실시간 통합 원장 JSON]:
{safe_json}
"""
    candidate_models = [
        "gemini-3.8-flash",
        "gemini-3.5-flash",
        "gemini-3.5-flash-lite",
        "gemini-3-flash-preview",
        "gemini-3.1-pro-preview",
    ]
    tried = set()
    last_err = None

    def _call_with_fallback_cfg(model_name, content_str):
        use_thinking = ("lite" not in model_name.lower())
        if use_thinking:
            try:
                cfg = types.GenerateContentConfig(
                    temperature=0.15,
                    max_output_tokens=65536,
                    thinking_config=types.ThinkingConfig(thinking_budget=1024),
                )
                return client.models.generate_content(model=model_name, contents=content_str, config=cfg)
            except Exception as e_tk:
                if "thinking" in str(e_tk).lower() or "400" in str(e_tk):
                    pass
                else:
                    raise
        cfg_plain = types.GenerateContentConfig(
            temperature=0.15,
            max_output_tokens=65536,
        )
        return client.models.generate_content(model=model_name, contents=content_str, config=cfg_plain)

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            tried.add(clean_name)
            try:
                resp = _call_with_fallback_cfg(clean_name, prompt)
                full_text = getattr(resp, "text", "") or ""
                if not full_text:
                    continue

                # MAX_TOKENS로 중간에 끊긴 경우 최대 3회 자동 이어쓰기
                for _ in range(3):
                    cands = getattr(resp, "candidates", None) or []
                    f_reason = str(getattr(cands[0], "finish_reason", "")) if cands else ""
                    if "MAX_TOKENS" not in f_reason and "# 5." in full_text:
                        break
                    print(f"⚠️ 출력 길이 보완을 위해 자동 이어쓰기 실행 중 ({clean_name})...")
                    cont_prompt = (
                        "앞선 리포트 출력이 토큰 한도로 중간에 끊겼다. "
                        "직전 마지막 줄에 이어서 중복 없이 나머지 섹션(# 4 구루 국가별 분석 및 # 5 전체)을 끝까지 완성하라.\n\n"
                        f"[직전 출력 끝부분]:\n{full_text[-2500:]}"
                    )
                    resp = _call_with_fallback_cfg(clean_name, cont_prompt)
                    more = getattr(resp, "text", "") or ""
                    if more:
                        full_text += "\n" + more

                print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name}, 총 {len(full_text)}자)")
                return full_text
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백: {e}")
                time.sleep(1.2)
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    # 1차 후보군 실패 시 계정에서 활성화된 최신 Gemini 모델 자동 탐색
    try:
        discovered = []
        for m in client.models.list():
            m_id = getattr(m, "name", "")
            methods = getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or []
            if "gemini" in m_id.lower() and ("generateContent" in methods or not methods):
                if not any(x in m_id.lower() for x in ("embedding", "imagen", "veo", "tts", "audio", "robotics", "2.0", "2.5")):
                    discovered.append(m_id)
        discovered.sort(reverse=True)
        res_text = _try_models(discovered[:6])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")

# ==============================================================================
# 10. 로컬 아티팩트 백업 · 4색 HTML 이메일 발송 · Google Docs 동기화
# ==============================================================================
def save_local_artifacts(report_text, payload):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    save_current_dividend_ranks(payload.get("dividend_top30") or [])
    print(f"✅ [아티팩트 백업 및 순위 상태 저장 완료] {md_path}, {json_path}")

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
        '<html><body style="font-family:-apple-system,BlinkMacSystemFont,\'Malgun Gothic\',sans-serif;color:#1f2937;line-height:1.6;max-width:1080px;margin:0 auto;padding:16px;">'
    ]
    in_table = False
    table_rows = []

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            return
        html_parts.append('<table style="width:100%;border-collapse:collapse;margin:12px 0;font-size:12.5px;">')
        for r_idx, r in enumerate(table_rows):
            cells = [c.strip() for c in r.strip("|").split("|")]
            if r_idx == 1 and all(set(c) <= set("-: ") for c in cells):
                continue
            tag = "th" if r_idx == 0 else "td"
            bg = "#f8fafc" if r_idx == 0 else ("#ffffff" if r_idx % 2 == 1 else "#f9fafb")
            html_parts.append(f'<tr style="background:{bg};">')
            for c in cells:
                c_html = apply_semantic_colors(re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", c))
                html_parts.append(f'<{tag} style="border:1px solid #e5e7eb;padding:6px 8px;text-align:left;">{c_html}</{tag}>')
            html_parts.append("</tr>")
        html_parts.append("</table>")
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
        fmt_line = apply_semantic_colors(re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s))
        if s.startswith("# "):
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #1e3a8a;padding-bottom:6px;margin-top:26px;">{fmt_line[2:]}</h2>')
        elif s.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;">{fmt_line[3:]}</h3>')
        elif s.startswith("### ") or s.startswith("#### "):
            txt = fmt_line.lstrip("#").strip()
            html_parts.append(f'<h4 style="color:#334155;margin:14px 0 6px;">{txt}</h4>')
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin:3px 0 3px 12px;">• {fmt_line[2:]}</div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;">{fmt_line}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

def send_naver_email(subject, md_text):
    if not NAVER_APP_PASS:
        print("⚠️ NAVER_APP_PASS 미설정으로 이메일 발송 건너뜀")
        return
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(md_text, "plain", "utf-8"))
    msg.attach(MIMEText(markdown_to_email_html(md_text), "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as smtp:
        smtp.login(NAVER_EMAIL, NAVER_APP_PASS)
        smtp.sendmail(NAVER_EMAIL, RECEIVER_EMAIL, msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")

def append_to_google_doc(md_text):
    if not GCP_SA_JSON or not GOOGLE_DOC_ID:
        return
    try:
        from google.oauth2 import service_account
        creds_dict = json.loads(GCP_SA_JSON)
        creds = service_account.Credentials.from_service_account_info(
            creds_dict, scopes=["https://www.googleapis.com/auth/documents"]
        )
        docs_svc = build("docs", "v1", credentials=creds)
        clean_plain = re.sub(r"\[(BLUE|GREEN|RED|PURPLE):([^\]]+)\]", r"\2", md_text)
        banner = f"\n\n{'='*72}\n[AI 버크셔 감사 리포트 v6.4 | {NOW_KST}]\n{'='*72}\n"
        docs_svc.documents().batchUpdate(
            documentId=GOOGLE_DOC_ID,
            body={"requests": [{"insertText": {"location": {"index": 1}, "text": banner + clean_plain[:55000]}}]}
        ).execute()
        print("✅ [Google Docs 누적 기록 완료]")
    except Exception as e:
        print(f"⚠️ Google Docs 기록 생략: {e}")

# ==============================================================================
# 11. 메인 파이프라인 오케스트레이터
# ==============================================================================
def main():
    t0 = time.time()
    print(f"⏳ [1/5] 7대 거시지표 & DART 기업코드 · SEC EDGAR CIK 매핑 병렬 수집 중 ({NOW_KST})...")
    with ThreadPoolExecutor(max_workers=3) as ex:
        f_macro = ex.submit(collect_fred_macro)
        f_dart = ex.submit(load_dart_corp_codes)
        f_sec = ex.submit(load_sec_cik_map)
        fred_macro = f_macro.result()
        code_to_corp = f_dart.result()
        sec_cik_map = f_sec.result()

    print("⏳ [2/5] 글로벌 10개 권역 ETF 및 8개국 30업종 대표주(240종목) 배치 분석 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_etf = ex.submit(collect_region_etfs)
        f_sec_lead = ex.submit(collect_country_sector_leaders)
        region_etfs = f_etf.result()
        country_summaries, sector_matrix_30, country_guru_picks = f_sec_lead.result()

    print("⏳ [3/5] 코어·관찰 8종목 및 배당성장주 Top 30 (순위 변동 산출 포함) 스코어링 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_cw = ex.submit(collect_core_and_watch, code_to_corp)
        f_div = ex.submit(build_dividend_top30, code_to_corp)
        core_watch = f_cw.result()
        total_tickers, total_groups, div_top30 = f_div.result()

    print("⏳ [4/5] 한·미 미편입 공시·특수상황 레이더 (DART & SEC EDGAR 일간·주간·월간 Top 5) 실행 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        x["ticker"] for x in div_top30 if x.get("market") == "KR"
    } | {t.replace(".KS", "").replace(".KQ", "") for _, t, _ in COUNTRY_SECTOR_LEADERS["KR"]}

    excluded_us = {x["ticker"] for x in div_top30 if x.get("market") == "US"} | {
        e["ticker"] for e in REGION_ETFS
    } | {t for _, t, _ in COUNTRY_SECTOR_LEADERS["US"]}

    with ThreadPoolExecutor(max_workers=2) as ex:
        f_kr_r = ex.submit(scan_kr_new_radar, excluded_kr)
        f_us_r = ex.submit(scan_us_new_radar, excluded_us, sec_cik_map)
        kr_radar = f_kr_r.result()
        us_radar = f_us_r.result()

    payload = {
        "meta": {
            "version": "v6.4 (SEC EDGAR 일·주·월 Top5 / 배당순위변동 / 국가별 구루 Top5·Bottom5 완결판)",
            "generated_at_kst": NOW_KST,
            "base_date": TODAY_STR,
            "score_scale": "30.0점 만점 통일 기준",
            "dividend_universe_evaluated": total_tickers,
            "dividend_unique_groups": total_groups,
        },
        "fred_macro": fred_macro,
        "core_and_watch_8": core_watch,
        "dividend_top30": div_top30,
        "new_radar": {"kr": kr_radar, "us": us_radar},
        "region_etfs_10": region_etfs,
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix_30,
        "country_guru_picks": country_guru_picks,
    }

    print("🧠 [5/5] AI 버크셔 4인 구루 & 깐깐한 김이사 종합 감사 리포트 생성 및 발송 중...")
    report_md = generate_ai_report(payload)
    save_local_artifacts(report_md, payload)
    send_naver_email(f"[AI 버크셔 감사 리포트 v6.4] {NOW_KST} 종합 투자 브리핑", report_md)
    append_to_google_doc(report_md)

    elapsed = round(time.time() - t0, 1)
    print(f"\n### ✅ 전체 파이프라인 완료! (총 {elapsed}초)")
    print(f"### ■■ [AI 버크셔 종합 투자 감사 리포트 v6.4 — 30점 통일 정량평가 완결판]")
    print(f"* **갱신 시각:** {NOW_KST} (기준 영업일: {TODAY_STR} | 총 소요시간: {elapsed}초)")
    print(f"* **구성 범위:** 7대 거시지표 | 코어·관찰 8종 | 배당성장 Top 30(직전 순위 변동 반영) | 한·미 공시 레이더(DART & SEC EDGAR 각 일·주·월 15종) | 글로벌 10 ETF & 8개국 30업종 + 국가별 구루 5선/매도·관망 5선 | 4인 구루 총평\n")
    print(report_md)

if __name__ == "__main__":
    main()
