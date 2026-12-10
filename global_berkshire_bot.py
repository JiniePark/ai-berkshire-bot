import os, io, re, json, time, math, zipfile, smtplib, logging, argparse, requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from email.utils import parsedate_to_datetime
from concurrent.futures import ThreadPoolExecutor, as_completed
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# yfinance 불필요한 404 stderr 로그 억제
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

# ==============================================================================
# 1. 환경 변수 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

DART_API_BASE  = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"

# SEC Fair Access 규율 준수 순수 ASCII 헤더 (괄호·슬래시 배제)
SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit pakjuny@naver.com",
    "Accept-Encoding": "gzip, deflate",
}

WEB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (compatible; GlobalBerkshireBot/5.0)",
    "Accept": "application/xml, application/rss+xml, application/json, text/xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

# 미국 동부시간 시차 보정용 날짜 창
US_DAILY_START_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")
US_D7_DASH = (NOW_DT - timedelta(days=8)).strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=31)).strftime("%Y-%m-%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-2.5-flash",
    "gemini-3.5-flash-lite",
]

# ==============================================================================
# 2. 마스터 유니버스 정의
#    (1) 코어 보유 4종 & 지정 관찰 4종
#    (2) 10개 권역 대표 ETF
#    (3) 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) × 30개 업종 시총 대표주 (240종목)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유",  "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재",   "target_price": None},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금", "target_price": None},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각",  "target_price": None},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가",  "target_price": 17290},
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐", "target_price": None},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+배당성향40%", "target_price": None},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+지배구조개선", "target_price": None},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "지정 관찰",  "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주신탁", "target_price": None},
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

COUNTRY_LABELS = {
    "KR": "한국 (KR)",
    "US": "미국 (US)",
    "CN": "중국 (CN)",
    "JP": "일본 (JP)",
    "TW": "대만 (TW)",
    "HK": "홍콩 (HK)",
    "VN": "베트남 (VN)",
    "IN": "인도 (IN)",
}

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
        ("조선·해양", "600150.SS", "China CSSC"),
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

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분")

# 미국 공시/기업이벤트 보도자료 RSS (데이터센터 IP 무차단 공식 와이어)
US_CORPORATE_WIRE_FEEDS = [
    ("GlobeNewswire-Div/Split", "https://www.globenewswire.com/RssFeed/subjectcode/13-Dividends%20and%20Stock%20Splits/feedTitle/GlobeNewswire%20-%20Dividends%20and%20Stock%20Splits"),
    ("GlobeNewswire-MA", "https://www.globenewswire.com/RssFeed/subjectcode/27-Mergers%20and%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20and%20Acquisitions"),
    ("GlobeNewswire-Activism", "https://www.globenewswire.com/RssFeed/subjectcode/34-Shareholder%20Meetings%20and%20Activism/feedTitle/GlobeNewswire%20-%20Shareholder%20Activism"),
]

US_EVENT_KEYWORDS = (
    "share repurchase", "stock repurchase", "buyback", "tender offer",
    "special dividend", "dividend increase", "activist", "13d",
    "strategic alternatives", "spin-off", "spinoff", "going private"
)

session = requests.Session()


def get_session_label(dt):
    h = dt.hour
    if h < 11:
        return "1회차·07:30 미장마감/국장개장전"
    elif h < 16:
        return "2회차·13:30 아시아장중/DART중간점검"
    elif h < 22:
        return "3회차·19:30 국장마감/장후공시집중"
    return "4회차·01:30 미장장중/SEC실시간"


def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None


def _parse_num_str(s):
    if s is None:
        return None
    cleaned = re.sub(r"[^0-9.\-]", "", str(s))
    return safe_round(cleaned, 2) if cleaned not in ("", "-", ".") else None


def normalize_div_yield(price, div_rate, raw_dy):
    if price and div_rate:
        try:
            calc = (float(div_rate) / float(price)) * 100.0
            if 0 <= calc <= 25.0:
                return safe_round(calc, 2)
        except Exception:
            pass
    if raw_dy is not None:
        try:
            f_dy = float(raw_dy)
            if math.isnan(f_dy) or math.isinf(f_dy) or f_dy < 0:
                return None
            if f_dy < 0.05:
                f_dy = f_dy * 100.0
            if 0 <= f_dy <= 25.0:
                return safe_round(f_dy, 2)
        except Exception:
            pass
    return None


def load_dividend_watchlist():
    for path in ("dividend_growth_watchlist_v2.json", "dividend_growth_watchlist.json"):
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            return data.get("stocks", [])
    return []


# ==============================================================================
# 3. 기본 수집 엔진 (OpenDART 일일 캐시 + 네이버 금융 + yfinance 무소음 폴백)
# ==============================================================================
def get_corp_map():
    cache_file = f"cache/dart_corp_{TODAY_STR}.json"
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                cached = json.load(f)
            return cached["code_to_corp"], cached["corp_to_code"], cached["corp_to_name"]
        except Exception:
            pass

    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    code_to_corp, corp_to_code, corp_to_name = {}, {}, {}
    for x in root.findall("list"):
        sc = (x.findtext("stock_code") or "").strip()
        cc = (x.findtext("corp_code") or "").strip()
        nm = (x.findtext("corp_name") or "").strip()
        if len(sc) == 6 and cc:
            code_to_corp[sc] = cc
            corp_to_code[cc] = sc
            corp_to_name[sc] = nm
    try:
        with open(cache_file, "w", encoding="utf-8") as f:
            json.dump({"code_to_corp": code_to_corp, "corp_to_code": corp_to_code, "corp_to_name": corp_to_name}, f, ensure_ascii=False)
    except Exception:
        pass
    return code_to_corp, corp_to_code, corp_to_name


def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None,
        "div_yield_pct": None, "payout_pct": None, "market_cap": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="6mo", auto_adjust=True)
        if hist is not None and not hist.empty and len(hist) >= 2:
            c = hist["Close"].dropna()
            if len(c) >= 2:
                out["price"] = safe_round(c.iloc[-1], 2)
                out["chg_1d_pct"] = safe_round((c.iloc[-1] / c.iloc[-2] - 1) * 100, 2)
            if len(c) >= 21:
                out["ret_1m_pct"] = safe_round((c.iloc[-1] / c.iloc[-21] - 1) * 100, 2)
            if len(c) >= 2:
                out["ret_6m_pct"] = safe_round((c.iloc[-1] / c.iloc[0] - 1) * 100, 2)

        inf = {}
        try:
            inf = tk.info or {}
        except Exception:
            inf = {}

        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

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
                out["roe_pct"] = safe_round(float(inf["returnOnEquity"]) * 100, 1)
            if inf.get("payoutRatio") is not None:
                out["payout_pct"] = safe_round(float(inf["payoutRatio"]) * 100, 1)

        out["div_yield_pct"] = normalize_div_yield(
            out["price"], inf.get("dividendRate"), inf.get("dividendYield") or inf.get("yield")
        )
    except Exception:
        pass
    return out


def fetch_kr_realtime(code, known_yf_ticker=None):
    """네이버 금융 모바일 API 우선 + 거래소(KOSPI/KOSDAQ) 판별 후 단일 yfinance 폴백으로 404 노이즈 제거"""
    out = {
        "price": None, "chg_pct": None, "per": None, "pbr": None,
        "div_yield": None, "mcap_eok": None, "exchange": None,
    }
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "").strip()
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
        ex_info = r1.get("stockExchangeType") or {}
        ex_name = str(ex_info.get("name") or r1.get("stockExchangeName") or "").upper()
        if "KOSDAQ" in ex_name or "코스닥" in ex_name:
            out["exchange"] = "KOSDAQ"
        elif "KOSPI" in ex_name or "코스피" in ex_name:
            out["exchange"] = "KOSPI"
    except Exception:
        pass

    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value", "")).strip()
            if k == "per" and out["per"] is None:
                out["per"] = _parse_num_str(v)
            elif k == "pbr" and out["pbr"] is None:
                out["pbr"] = _parse_num_str(v)
            elif k in ("dividendYieldRatio", "dividendYield") and out["div_yield"] is None:
                dy_val = _parse_num_str(v)
                if dy_val is not None and 0 <= dy_val <= 25.0:
                    out["div_yield"] = dy_val
            elif k == "marketValue":
                out["mcap_eok"] = v.replace("억", "").replace(",", "").strip()
    except Exception:
        pass

    if out["price"] is None or out["pbr"] is None or out["per"] is None or out["div_yield"] is None:
        if known_yf_ticker:
            candidates = [known_yf_ticker]
        elif out["exchange"] == "KOSDAQ":
            candidates = [f"{code}.KQ"]
        elif out["exchange"] == "KOSPI":
            candidates = [f"{code}.KS"]
        else:
            candidates = [f"{code}.KS", f"{code}.KQ"]

        for yt in candidates:
            ym = fetch_yf_metrics(yt)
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


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20):
    items = []
    if not corp_code:
        return items
    try:
        dl = session.get(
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
# 4. [단계 1 & 2] 코어·관찰 8종목 + 10개 권역 ETF + 8개국 30업종(240종목) + 국가별 유망주
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _worker(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc, known_yf_ticker=meta.get("yf_ticker"))
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        tp = meta.get("target_price")
        upside = safe_round((tp / rt["price"] - 1) * 100, 1) if (tp and rt.get("price")) else None
        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": rt["price"],
            "chg_1d_pct": rt["chg_pct"],
            "per": rt["per"],
            "pbr": rt["pbr"],
            "div_yield_pct": rt["div_yield"],
            "target_price": tp,
            "upside_to_target_pct": upside,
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


def collect_country_sector_leaders_and_picks():
    """8개국 × 30업종(240종목) 수집 -> (3-2) 업종명+대표종목 매칭 요약표 + (3-3) 30업종 매트릭스 + (3-4) 국가별 유망주 16선"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _fetch_one(t):
        country, sector, yf_tkr, name = t
        m = fetch_yf_metrics(yf_tkr)
        r1m = m.get("ret_1m_pct")
        r6m = m.get("ret_6m_pct")
        if r1m is None:
            trend = "데이터미확인"
        elif r1m >= 5.0 and (r6m or 0) >= 0:
            trend = "강한상승추세"
        elif r1m > 0:
            trend = "단기반등/상승"
        elif (r6m or 0) > 0:
            trend = "단기조정국면"
        else:
            trend = "약세/하락추세"
        return {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m.get("price"),
            "chg_1d_pct": m.get("chg_1d_pct"),
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "per": m.get("per"),
            "pbr": m.get("pbr"),
            "roe_pct": m.get("roe_pct"),
            "div_yield_pct": m.get("div_yield_pct"),
            "trend": trend,
        }

    all_rows = []
    with ThreadPoolExecutor(max_workers=14) as ex:
        for row in ex.map(_fetch_one, tasks):
            all_rows.append(row)

    country_summary_table = []
    country_promising_picks = []

    for country in ("KR", "US", "CN", "JP", "TW", "HK", "VN", "IN"):
        c_rows = [r for r in all_rows if r["country"] == country]
        valid_1m = [r for r in c_rows if r["ret_1m_pct"] is not None]
        valid_6m = [r for r in c_rows if r["ret_6m_pct"] is not None]
        up_cnt = sum(1 for r in valid_1m if r["ret_1m_pct"] > 0)
        avg_1m = safe_round(sum(r["ret_1m_pct"] for r in valid_1m) / len(valid_1m), 2) if valid_1m else None
        avg_6m = safe_round(sum(r["ret_6m_pct"] for r in valid_6m) / len(valid_6m), 2) if valid_6m else None

        sorted_1m = sorted(valid_1m, key=lambda x: x["ret_1m_pct"], reverse=True)
        top3 = sorted_1m[:3]
        bot3 = list(reversed(sorted_1m[-3:])) if len(sorted_1m) >= 3 else []

        top3_matched = [f"{x['sector']}({x['name']} {x['ret_1m_pct']:+.1f}%)" for x in top3]
        bot3_matched = [f"{x['sector']}({x['name']} {x['ret_1m_pct']:+.1f}%)" for x in bot3]

        country_summary_table.append({
            "country": country,
            "country_label": COUNTRY_LABELS.get(country, country),
            "total_sectors": len(c_rows),
            "up_sectors": up_cnt,
            "avg_1m_pct": avg_1m,
            "avg_6m_pct": avg_6m,
            "top3_sector_stocks": top3_matched,
            "bottom3_sector_stocks": bot3_matched,
        })

        mom_candidates = sorted(
            valid_1m,
            key=lambda x: (
                (x["ret_1m_pct"] or 0) * 0.6
                + min(max(x["ret_6m_pct"] or 0, -20), 40) * 0.2
                + (5.0 if (x.get("roe_pct") or 0) >= 12.0 else 0.0)
            ),
            reverse=True,
        )
        mom_pick = mom_candidates[0] if mom_candidates else None

        val_scored = []
        for r in c_rows:
            if mom_pick and r["ticker"] == mom_pick["ticker"]:
                continue
            v_score = 0.0
            reasons = []
            if r.get("pbr") is not None and 0 < r["pbr"] <= 1.2:
                v_score += 30
                reasons.append(f"저PBR({r['pbr']}배)")
            if r.get("per") is not None and 0 < r["per"] <= 13.0:
                v_score += 25
                reasons.append(f"저PER({r['per']}배)")
            if r.get("div_yield_pct") is not None and r["div_yield_pct"] >= 3.0:
                v_score += 25
                reasons.append(f"고배당({r['div_yield_pct']}%)")
            if r.get("roe_pct") is not None and r["roe_pct"] >= 10.0:
                v_score += 20
                reasons.append(f"ROE({r['roe_pct']}%)")
            if (r.get("ret_6m_pct") or 0) <= -10.0 and (r.get("ret_1m_pct") or 0) > -3.0:
                v_score += 15
                reasons.append("6M낙폭후바닥다지기")
            val_scored.append((v_score, reasons, r))
        val_scored.sort(key=lambda x: (x[0], x[2].get("roe_pct") or 0), reverse=True)
        val_pick_tuple = val_scored[0] if val_scored else None

        if mom_pick:
            country_promising_picks.append({
                "country": country,
                "country_label": COUNTRY_LABELS.get(country, country),
                "pick_type": "업종 모멘텀 리더",
                "sector": mom_pick["sector"],
                "ticker": mom_pick["ticker"],
                "name": mom_pick["name"],
                "price": mom_pick["price"],
                "ret_1m_pct": mom_pick["ret_1m_pct"],
                "ret_6m_pct": mom_pick["ret_6m_pct"],
                "per": mom_pick["per"],
                "pbr": mom_pick["pbr"],
                "roe_pct": mom_pick["roe_pct"],
                "div_yield_pct": mom_pick["div_yield_pct"],
                "rationale": f"{mom_pick['sector']} 주도업종(1M {mom_pick['ret_1m_pct']:+.1f}%)",
            })
        if val_pick_tuple:
            _, vreasons, vp = val_pick_tuple
            country_promising_picks.append({
                "country": country,
                "country_label": COUNTRY_LABELS.get(country, country),
                "pick_type": "저평가·가치 반등주",
                "sector": vp["sector"],
                "ticker": vp["ticker"],
                "name": vp["name"],
                "price": vp["price"],
                "ret_1m_pct": vp["ret_1m_pct"],
                "ret_6m_pct": vp["ret_6m_pct"],
                "per": vp["per"],
                "pbr": vp["pbr"],
                "roe_pct": vp["roe_pct"],
                "div_yield_pct": vp["div_yield_pct"],
                "rationale": ", ".join(vreasons) if vreasons else f"{vp['sector']} 밸류에이션 우위",
            })

    sector_order = [x[0] for x in COUNTRY_SECTOR_LEADERS["KR"]]
    by_sector = {s: {} for s in sector_order}
    for r in all_rows:
        if r["sector"] in by_sector:
            r1m = r["ret_1m_pct"]
            tag = f"{r['name']}({r1m:+.1f}%)" if r1m is not None else f"{r['name']}(N/A)"
            by_sector[r["sector"]][r["country"]] = {
                "display": tag,
                "ret_1m_pct": r1m,
                "name": r["name"],
                "ticker": r["ticker"],
            }

    sector_matrix_30 = []
    for sec in sector_order:
        cmap = by_sector.get(sec, {})
        valid_c = [(c, d["ret_1m_pct"], d["name"]) for c, d in cmap.items() if d.get("ret_1m_pct") is not None]
        valid_c.sort(key=lambda x: x[1], reverse=True)
        leader_str = f"{valid_c[0][0]}:{valid_c[0][2]}({valid_c[0][1]:+.1f}%)" if valid_c else "N/A"
        sector_matrix_30.append({
            "sector": sec,
            "global_leader_1m": leader_str,
            "KR": cmap.get("KR", {}).get("display", "N/A"),
            "US": cmap.get("US", {}).get("display", "N/A"),
            "CN": cmap.get("CN", {}).get("display", "N/A"),
            "JP": cmap.get("JP", {}).get("display", "N/A"),
            "TW": cmap.get("TW", {}).get("display", "N/A"),
            "HK": cmap.get("HK", {}).get("display", "N/A"),
            "VN": cmap.get("VN", {}).get("display", "N/A"),
            "IN": cmap.get("IN", {}).get("display", "N/A"),
        })

    return {
        "country_summary_table": country_summary_table,
        "country_promising_picks_16": country_promising_picks,
        "sector_matrix_30": sector_matrix_30,
        "raw_240": all_rows,
    }


# ==============================================================================
# 5. [단계 3] 배당성장주 유니버스 v2.0 통합 Top 10 & 주간·월간 4대 구루 추천
# ==============================================================================
def build_grouped_dividend_universe(watchlist, code_to_corp):
    kr_items = [it for it in watchlist if it["market"] == "KR"]
    parent_kr_codes = {it.get("parent_ticker", it["ticker"]) for it in kr_items}
    all_kr_codes = {it["ticker"] for it in kr_items} | parent_kr_codes

    yf_hint_map = {}
    for it in kr_items:
        if it.get("yf_ticker"):
            yf_hint_map[it["ticker"]] = it["yf_ticker"]

    kr_metrics_cache = {}

    def _fetch_kr_bundle(sc):
        hint = yf_hint_map.get(sc)
        rt = fetch_kr_realtime(sc, known_yf_ticker=hint)
        yt = hint or (f"{sc}.KQ" if rt.get("exchange") == "KOSDAQ" else f"{sc}.KS")
        yf_m = fetch_yf_metrics(yt)
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=10) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_bundle, all_kr_codes):
            kr_metrics_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    non_kr_items = [it for it in watchlist if it["market"] != "KR"]
    global_metrics_cache = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker", it["ticker"])): it["ticker"] for it in non_kr_items}
        for fut in as_completed(futs):
            global_metrics_cache[futs[fut]] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item["market"]
        tkr = item["ticker"]
        p_tkr = item.get("parent_ticker", tkr)
        p_name = item.get("parent_name", item["name"])
        is_pref = bool(item.get("is_preferred", False))

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": item.get("sector", ""),
            "eval_profile": item.get("eval_profile", "KR_OPERATING"),
            "is_held": bool(item.get("is_held", False)),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "unusual_flags": [],
        })

        if mkt == "KR":
            bundle = kr_metrics_cache.get(tkr, {})
            rt, yf_m = bundle.get("rt", {}), bundle.get("yf", {})
            price = rt.get("price") or yf_m.get("price")
            dy = rt.get("div_yield") if rt.get("div_yield") is not None else yf_m.get("div_yield_pct")
            chg_1d = rt.get("chg_pct") if rt.get("chg_pct") is not None else yf_m.get("chg_1d_pct")

            if not grp["common_metrics"]:
                p_bundle = kr_metrics_cache.get(p_tkr, {})
                p_rt, p_yf = p_bundle.get("rt", {}), p_bundle.get("yf", {})
                grp["common_metrics"] = {
                    "price": p_rt.get("price") or p_yf.get("price"),
                    "chg_1d_pct": p_rt.get("chg_pct") if p_rt.get("chg_pct") is not None else p_yf.get("chg_1d_pct"),
                    "ret_1m_pct": p_yf.get("ret_1m_pct"),
                    "ret_6m_pct": p_yf.get("ret_6m_pct"),
                    "per": p_rt.get("per") or p_yf.get("per"),
                    "pbr": p_rt.get("pbr") or p_yf.get("pbr"),
                    "roe_pct": p_yf.get("roe_pct"),
                    "div_yield_pct": p_rt.get("div_yield") if p_rt.get("div_yield") is not None else p_yf.get("div_yield_pct"),
                }
                grp["disclosures_30d"] = p_bundle.get("disc", [])[:3]

            if is_pref:
                c_price = grp["common_metrics"].get("price")
                c_dy = grp["common_metrics"].get("div_yield_pct")
                discount_pct = safe_round((1 - price / c_price) * 100, 1) if (price and c_price) else None
                dy_spread = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None
                bonus_pts = 0.0
                if dy_spread and dy_spread > 0:
                    bonus_pts += dy_spread * 3.0
                if discount_pct and discount_pct > 0:
                    bonus_pts += discount_pct * 0.1
                bonus_pts = min(10.0, round(bonus_pts, 1))
                grp["preferred_variants"].append({
                    "ticker": tkr,
                    "name": item["name"],
                    "price": price,
                    "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy,
                    "common_discount_pct": discount_pct,
                    "div_yield_spread_pct": dy_spread,
                    "pref_bonus_score": bonus_pts,
                })
        else:
            grp["common_metrics"] = global_metrics_cache.get(tkr, {})

        cm = grp["common_metrics"]
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            grp["unusual_flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in grp["disclosures_30d"]:
            if d.get("is_today"):
                grp["unusual_flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                grp["unusual_flags"].append(f"RedFlag:{d['title']}")

    scored_groups = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr = cm.get("pbr")
        per = cm.get("per")
        dy = cm.get("div_yield_pct")
        roe = cm.get("roe_pct")
        prof = g["eval_profile"]

        if prof in ("FINANCIAL", "HOLDCO_ASSET"):
            s_val = 34 if (pbr and pbr <= 0.5) else (26 if (pbr and pbr <= 0.8) else (16 if (pbr and pbr <= 1.2) else 10))
        else:
            s_val = 30 if (pbr and pbr <= 0.8) else (22 if (pbr and pbr <= 1.3) else (16 if (per and per <= 12) else 10))

        if prof == "US_DIV_GROWTH":
            s_div = 35 if (dy and dy >= 4.0) else (28 if (dy and dy >= 2.8) else (20 if (dy and dy >= 1.8) else 10))
        else:
            s_div = 35 if (dy and dy >= 5.5) else (28 if (dy and dy >= 4.0) else (20 if (dy and dy >= 2.5) else 10))

        s_roe = 25 if (roe and roe >= 13.0) else (19 if (roe and roe >= 8.5) else 12)
        base_score = s_val + s_div + s_roe

        max_pref_bonus = max([pv["pref_bonus_score"] for pv in g["preferred_variants"]], default=0.0)
        if max_pref_bonus > 0:
            g["unusual_flags"].append(f"우선주배당우위(+{max_pref_bonus}점)")

        g["base_score"] = base_score
        g["pref_bonus"] = max_pref_bonus
        g["final_score"] = round(base_score + max_pref_bonus, 1)
        g["unusual_flags"] = list(dict.fromkeys(g["unusual_flags"]))
        scored_groups.append(g)

    scored_groups.sort(key=lambda x: x["final_score"], reverse=True)
    return scored_groups


def build_guru_weekly_monthly_picks(div_groups, core_records, sector_picks):
    """4대 투자 거장(워렌 버핏 · 찰리 멍거 · 단융핑 · 리루) 주간(Weekly) & 월간(Monthly) 정량 추천"""
    pool = []
    for g in div_groups:
        cm = g["common_metrics"]
        if cm.get("price") is None:
            continue
        pool.append({
            "ticker": g["parent_ticker"],
            "name": g["parent_name"],
            "market": g["market"],
            "sector": g["sector"],
            "price": cm.get("price"),
            "per": cm.get("per"),
            "pbr": cm.get("pbr"),
            "roe_pct": cm.get("roe_pct"),
            "div_yield_pct": cm.get("div_yield_pct"),
            "ret_1m_pct": cm.get("ret_1m_pct"),
            "ret_6m_pct": cm.get("ret_6m_pct"),
            "final_score": g["final_score"],
            "pref_bonus": g["pref_bonus"],
            "has_red_flag": any("RedFlag" in f for f in g["unusual_flags"]),
        })

    clean_pool = [p for p in pool if not p["has_red_flag"]]

    def _pick_best(candidates, key_fn, used_tickers):
        avail = [c for c in candidates if c["ticker"] not in used_tickers]
        if not avail:
            avail = candidates
        avail.sort(key=key_fn, reverse=True)
        chosen = avail[0] if avail else None
        if chosen:
            used_tickers.add(chosen["ticker"])
        return chosen

    used_w = set()
    w_buffett = _pick_best(
        clean_pool,
        lambda x: (x["roe_pct"] or 0) * 1.5 + (x["div_yield_pct"] or 0) * 2.0 + x["final_score"] * 0.3,
        used_w,
    )
    w_munger = _pick_best(
        clean_pool,
        lambda x: (30.0 / max(x["pbr"] or 2.0, 0.15)) + (40.0 / max(x["per"] or 20.0, 3.0)) + x["pref_bonus"] * 2.0,
        used_w,
    )
    w_duan = _pick_best(
        clean_pool,
        lambda x: (x["div_yield_pct"] or 0) * 3.0 + (x["roe_pct"] or 0) * 1.2 - max(x["ret_1m_pct"] or 0, 0) * 0.5,
        used_w,
    )
    w_lilu = _pick_best(
        [p for p in clean_pool if p["market"] in ("KR", "CN", "HK")] or clean_pool,
        lambda x: x["final_score"] + (20.0 / max(x["pbr"] or 1.5, 0.2)),
        used_w,
    )

    weekly_guru = [
        {"guru": "워렌 버핏 (경제적 해자·고ROE 복리)", "horizon": "주간(Weekly)", "pick": w_buffett, "thesis": "높은 자기자본이익률(ROE)과 검증된 배당 현금창출력 보유"},
        {"guru": "찰리 멍거 (역발상 안전마진·초저PBR)", "horizon": "주간(Weekly)", "pick": w_munger, "thesis": "청산가치 대비 극단적 할인(저PBR)과 우선주/배당 스프레드 안전마진 확보"},
        {"guru": "단융핑 (본분 경영·주주환원 진정성)", "horizon": "주간(Weekly)", "pick": w_duan, "thesis": "단기 과열 없이 본업 현금흐름을 고배당으로 주주에게 환원하는 정직한 기업"},
        {"guru": "리루 (지배구조 정렬·아시아 장기복리)", "horizon": "주간(Weekly)", "pick": w_lilu, "thesis": "아시아 시장 내 낮은 멀티플과 견고한 지배구조·자본배분 내구도 겸비"},
    ]

    used_m = set()
    m_buffett = _pick_best(
        [p for p in clean_pool if p["market"] == "US"] or clean_pool,
        lambda x: (x["roe_pct"] or 0) * 1.6 + (x["div_yield_pct"] or 0) * 2.5,
        used_m,
    )
    m_munger = _pick_best(
        clean_pool,
        lambda x: x["final_score"] + (25.0 / max(x["pbr"] or 1.5, 0.15)),
        used_m,
    )
    m_duan = _pick_best(
        clean_pool,
        lambda x: (x["roe_pct"] or 0) * 1.4 + (x["div_yield_pct"] or 0) * 2.2 + x["pref_bonus"] * 1.5,
        used_m,
    )
    asia_sector_cands = [
        {
            "ticker": s["ticker"],
            "name": s["name"],
            "market": s["country"],
            "sector": s["sector"],
            "price": s["price"],
            "per": s["per"],
            "pbr": s["pbr"],
            "roe_pct": s["roe_pct"],
            "div_yield_pct": s["div_yield_pct"],
            "final_score": 85.0,
        }
        for s in sector_picks
        if s["country"] in ("KR", "CN", "HK", "TW", "JP", "IN", "VN") and s.get("price") is not None
    ]
    m_lilu = _pick_best(
        asia_sector_cands or clean_pool,
        lambda x: (x["roe_pct"] or 0) * 1.5 + (25.0 / max(x["per"] or 18.0, 4.0)),
        used_m,
    )

    monthly_guru = [
        {"guru": "워렌 버핏 (미국/글로벌 프랜차이즈 배당성장)", "horizon": "월간(Monthly)", "pick": m_buffett, "thesis": "글로벌 시장 지배력과 장기 배당성장 트랙레코드를 갖춘 핵심 인컴 복리주"},
        {"guru": "찰리 멍거 (원더풀 비즈니스 합리적 가격)", "horizon": "월간(Monthly)", "pick": m_munger, "thesis": "저PBR·저PER 안전마진과 자본효율성을 동시에 충족하는 월간 최선호 가치주"},
        {"guru": "단융핑 (10년 보유 가능한 본업 집중 기업)", "horizon": "월간(Monthly)", "pick": m_duan, "thesis": "투기적 확장 대신 핵심 본업과 주주환원에 집중하는 장기 보유 적격 기업"},
        {"guru": "리루 (아시아 구조적 성장·업종 주도주)", "horizon": "월간(Monthly)", "pick": m_lilu, "thesis": "아시아 핵심 산업 내 구조적 해자와 합리적 밸류에이션을 갖춘 성장·가치 겸비주"},
    ]

    return {"weekly": weekly_guru, "monthly": monthly_guru}


# ==============================================================================
# 6. [단계 4] 미편입 한·미 신규 특이공시·기업이벤트 레이더 (DART + SEC/월가 3중 엔진)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    """OpenDART 최근 30일 전 상장사 공시 스캔 -> 순수 미편입 신규 발굴 (일간/주간/월간)"""
    radar_map = {}
    total_events = 0
    for page in range(1, 7):
        try:
            res = session.get(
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
                    total_events += 1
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
                    entry["events"].append({
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                    })
                    entry["monthly_cnt"] += 1
                    w_score = 3 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고", "대량보유")) else 1
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["score"] += w_score * 3
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["score"] += w_score * 2
                    else:
                        entry["score"] += w_score
        except Exception:
            break

    all_hits = list(radar_map.values())
    daily_top = sorted([x for x in all_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted([x for x in all_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_top = sorted(all_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    seen_enrich = {}
    for group in (daily_top, weekly_top, monthly_top):
        for item in group:
            sc = item["ticker"]
            if sc not in seen_enrich:
                seen_enrich[sc] = fetch_kr_realtime(sc)
            item["metrics"] = seen_enrich[sc]
            item["events"] = item["events"][:3]
    return {"total_events": total_events, "daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def _extract_tickers_from_text(text):
    """공시 display_names 및 보도자료 제목/본문에서 미국 상장 티커(NYSE/NASDAQ/괄호 표기) 추출"""
    found = []
    for m in re.findall(r"\((?:NYSE|NASDAQ|Nasdaq|NYSE American|AMEX)\s*:\s*([A-Z]{1,5})\)", text):
        found.append(m)
    for m in re.findall(r"\(([A-Z]{1,5})\)", text):
        if m not in ("CIK", "SEC", "USA", "USD", "CEO", "CFO", "ETF", "IPO", "OTC", "ADR"):
            found.append(m)
    return list(dict.fromkeys(found))


def scan_us_new_radar(excluded_tickers):
    """미국 공시·기업이벤트 3중 무차단 레이더:
       [트랙 1] SEC EDGAR EFTS 직접 티커 추출 (company_tickers.json 403 무관 작동)
       [트랙 2] GlobeNewswire 공식 기업공시 RSS (자사주 매입·특별배당·M&A/공개매수·행동주의)
       [트랙 3] yfinance 실시간 기업이벤트 검색(yf.Search) + 2차 재무·밸류에이션 검증
    """
    us_hits = {}
    src_counts = {"sec_efts": 0, "wire_rss": 0, "yf_news": 0}

    def _register_hit(tkr, name, date_str, title_str, doc_id, source_tag, base_pts):
        clean_tkr = str(tkr).upper().strip()
        if not clean_tkr or not clean_tkr.isalpha() or len(clean_tkr) > 5 or clean_tkr in excluded_tickers:
            return
        entry = us_hits.setdefault(clean_tkr, {
            "ticker": clean_tkr,
            "name": name or clean_tkr,
            "market": "US",
            "events": [],
            "daily_cnt": 0,
            "weekly_cnt": 0,
            "monthly_cnt": 0,
            "score": 0,
        })
        if len(name or "") > len(entry["name"]):
            entry["name"] = name
        if any(ev["title"] == title_str for ev in entry["events"]):
            return
        entry["events"].append({
            "date": date_str or TODAY_DASH,
            "title": title_str,
            "doc_id": doc_id,
            "source": source_tag,
        })
        entry["monthly_cnt"] += 1
        if date_str >= US_DAILY_START_DASH:
            entry["daily_cnt"] += 1
            entry["score"] += base_pts * 3
        elif date_str >= US_D7_DASH:
            entry["weekly_cnt"] += 1
            entry["score"] += base_pts * 2
        else:
            entry["score"] += base_pts

    # [트랙 1] SEC EDGAR EFTS (외부 CIK JSON 불필요 — display_names 내 티커 직접 파싱)
    sec_queries = [
        ('"share repurchase" OR "buyback" OR "tender offer"', "8-K,SC TO-T,SC TO-I", 4),
        ('"beneficial ownership" OR "activist"', "SC 13D,SC 13D/A", 4),
        ('"special dividend"', "8-K", 3),
    ]
    for q_str, forms, pts in sec_queries:
        try:
            time.sleep(0.2)
            resp = session.get(
                SEC_SEARCH_URL,
                params={
                    "q": q_str,
                    "forms": forms,
                    "dateRange": "custom",
                    "startdt": US_D30_DASH,
                    "enddt": TODAY_DASH,
                },
                headers=SEC_HEADERS,
                timeout=12,
            )
            if resp.status_code == 200:
                data = resp.json()
                for h in ((data.get("hits") or {}).get("hits") or [])[:40]:
                    src = h.get("_source") or {}
                    disp_list = src.get("display_names") or []
                    ordered_disps = list(reversed(disp_list))
                    extracted = []
                    for dn in ordered_disps:
                        extracted.extend(_extract_tickers_from_text(str(dn)))
                    if not extracted:
                        continue
                    tkr = extracted[0]
                    cname = str(ordered_disps[0]).split("(")[0].strip() or tkr
                    fdt = str(src.get("file_date") or TODAY_DASH)[:10]
                    fm = str(src.get("form") or "SEC").strip()
                    adsh = str(src.get("adsh") or h.get("_id") or "").split(":")[0].strip()
                    src_counts["sec_efts"] += 1
                    _register_hit(tkr, cname, fdt, f"SEC {fm} ({q_str[:24]})", adsh, "SEC_EDGAR", pts)
        except Exception:
            pass

    # [트랙 2] GlobeNewswire 공식 기업공시 RSS
    for feed_label, feed_url in US_CORPORATE_WIRE_FEEDS:
        try:
            r = session.get(feed_url, headers=WEB_HEADERS, timeout=12)
            if r.status_code == 200 and "<item>" in r.text:
                root = ET.fromstring(r.text)
                for item in root.findall(".//item")[:50]:
                    title = (item.findtext("title") or "").strip()
                    desc = (item.findtext("description") or "").strip()
                    pub = (item.findtext("pubDate") or "").strip()
                    link = (item.findtext("link") or "").strip()
                    combined_lower = f"{title} {desc}".lower()
                    if not any(kw in combined_lower for kw in US_EVENT_KEYWORDS):
                        continue
                    tkrs = _extract_tickers_from_text(f"{title} {desc}")
                    if not tkrs:
                        continue
                    date_dash = TODAY_DASH
                    try:
                        pdt = parsedate_to_datetime(pub)
                        date_dash = pdt.astimezone(KST).strftime("%Y-%m-%d")
                    except Exception:
                        pass
                    src_counts["wire_rss"] += 1
                    _register_hit(tkrs[0], tkrs[0], date_dash, title[:95], link.split("/")[-1][:32], feed_label, 3)
        except Exception:
            pass

    # [트랙 3] yfinance 실시간 기업공시·자사주·공개매수 검색(yf.Search)
    yf_queries = [
        ("share repurchase buyback", 3),
        ("tender offer acquisition", 3),
        ("special dividend increase", 2),
        ("activist investor 13D", 3),
    ]
    for yq, pts in yf_queries:
        try:
            srch = yf.Search(yq, max_results=10, news_count=12)
            for q_item in (getattr(srch, "quotes", None) or []):
                sym = str(q_item.get("symbol") or "").upper().strip()
                exch = str(q_item.get("exchange") or "").upper()
                qtype = str(q_item.get("quoteType") or "").upper()
                if qtype == "EQUITY" and sym.isalpha() and len(sym) <= 5 and any(x in exch for x in ("NYQ", "NMS", "NGM", "ASE", "PCX", "BTS")):
                    src_counts["yf_news"] += 1
                    _register_hit(
                        sym,
                        q_item.get("shortname") or q_item.get("longname") or sym,
                        TODAY_DASH,
                        f"WallSt Corporate Action ({yq})",
                        f"YF-{sym}-{TODAY_STR}",
                        "YF_SEARCH",
                        pts,
                    )
            for n_item in (getattr(srch, "news", None) or []):
                ntitle = str(n_item.get("title") or "").strip()
                rel_tickers = n_item.get("relatedTickers") or []
                pub_ts = n_item.get("providerPublishTime")
                ndate = datetime.fromtimestamp(pub_ts, tz=KST).strftime("%Y-%m-%d") if pub_ts else TODAY_DASH
                for rtkr in rel_tickers[:2]:
                    clean_rt = str(rtkr).upper().strip()
                    if clean_rt.isalpha() and len(clean_rt) <= 5:
                        src_counts["yf_news"] += 1
                        _register_hit(
                            clean_rt,
                            clean_rt,
                            ndate,
                            ntitle[:95] or f"Corporate Event ({yq})",
                            str(n_item.get("uuid") or f"NEWS-{clean_rt}")[:24],
                            "YF_NEWS",
                            pts,
                        )
        except Exception:
            pass

    all_candidates = sorted(us_hits.values(), key=lambda x: x["score"], reverse=True)[:25]
    verified_hits = []

    def _verify_us(item):
        m = fetch_yf_metrics(item["ticker"])
        price = m.get("price")
        mcap = m.get("market_cap")
        if price is None or price < 5.0:
            return None
        if mcap is not None and mcap < 300_000_000:
            return None
        bonus = 0
        if m.get("pbr") is not None and 0 < m["pbr"] <= 1.5:
            bonus += 4
        if m.get("per") is not None and 0 < m["per"] <= 15.0:
            bonus += 4
        if m.get("div_yield_pct") is not None and m["div_yield_pct"] >= 3.0:
            bonus += 3
        item["score"] += bonus
        item["metrics"] = m
        item["events"] = item["events"][:3]
        return item

    with ThreadPoolExecutor(max_workers=8) as ex:
        for res_item in ex.map(_verify_us, all_candidates):
            if res_item is not None:
                verified_hits.append(res_item)

    daily_us = sorted([x for x in verified_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_us = sorted([x for x in verified_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_us = sorted(verified_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    print(
        f"📡 미국 레이더 통합 수집 완료: SEC_EFTS={src_counts['sec_efts']}건, "
        f"WireRSS={src_counts['wire_rss']}건, YF_News={src_counts['yf_news']}건 | "
        f"검증상장사={len(verified_hits)}개 -> 일간={len(daily_us)}, 주간={len(weekly_us)}, 월간={len(monthly_us)}"
    )
    return {
        "source_counts": src_counts,
        "total_verified": len(verified_hits),
        "daily": daily_us,
        "weekly": weekly_us,
        "monthly": monthly_us,
    }


# ==============================================================================
# 7. 자동 감사 검증기 + Google Docs 동기화 + 네이버 메일 발송
# ==============================================================================
def run_auto_audit(report_text, payload, docs_status):
    warnings = []
    required_markers = ("## 1.", "## 2.", "## 3.", "(3-1)", "(3-2)", "(3-3)", "(3-4)", "## 4.", "(4-1)", "(4-2)", "## 5.")
    for mk in required_markers:
        if mk not in report_text:
            warnings.append(f"섹션누락({mk})")

    core_list = payload.get("section1_core_and_watchlist_8", [])
    core_missing = [c["name"] for c in core_list if c.get("price") is None]
    if core_missing:
        warnings.append(f"코어현재가결측({','.join(core_missing)})")

    kr_cnt = (payload.get("section5_new_radar_kr") or {}).get("total_events", 0)
    us_cnt = (payload.get("section5_new_radar_us") or {}).get("total_verified", 0)
    if us_cnt == 0:
        warnings.append("미국레이더0건")

    summary_tag = (
        f"코어8종({8 - len(core_missing)}/8) | "
        f"8개국30업종(240종목·유망16선) | "
        f"배당성장Top10·구루주월간8선 | "
        f"레이더(KR:{kr_cnt}건/US:{us_cnt}사) | "
        f"Docs:{docs_status}"
    )
    if warnings:
        return f"⚠️ **[자동 감사 검증 경고]** {' ; '.join(warnings)} || {summary_tag}"
    return f"✔ **[자동 감사 검증 통과]** {summary_tag}"


def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id:
        return "미설정"
    try:
        if GCP_SA_JSON:
            from google.oauth2 import service_account
            creds = service_account.Credentials.from_service_account_info(
                json.loads(GCP_SA_JSON), scopes=["https://www.googleapis.com/auth/documents"]
            )
            docs_service = build("docs", "v1", credentials=creds)
        else:
            from google.colab import auth
            auth.authenticate_user()
            docs_service = build("docs", "v1")

        doc = docs_service.documents().get(documentId=doc_id).execute()
        content_list = doc.get("body", {}).get("content") or []
        end_idx = content_list[-1].get("endIndex", 1) if content_list else 1
        reqs = []
        if end_idx > 2:
            reqs.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}})
        reqs.append({"insertText": {"location": {"index": 1}, "text": text}})
        docs_service.documents().batchUpdate(documentId=doc_id, body={"requests": reqs}).execute()
        return "동기화완료"
    except Exception as e:
        return f"오류({type(e).__name__})"


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 환경변수가 설정되지 않아 메일을 발송할 수 없습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 원칙 — 한 항목도 생략 금지]:
1. 절대 투자금액(원화/외화 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 표기하라.
2. 원장 JSON에 없는 수치는 절대 추정하거나 지어내지 말고 'N/A'로 표기하라.
3. 아래 지정된 5개 대섹션(`## 1.` ~ `## 5.`)과 모든 하위 소섹션(`(3-1)`~`(3-4)`, `(4-1)`~`(4-2)`, `(5-1)`~`(5-2)`)을 **단 하나도 빠짐없이 전부 마크다운 표 중심으로 작성하라.**

[기준 시각]: {NOW_KST}
[실시간 정제 원장]:
{json.dumps(payload, ensure_ascii=False)}

아래 구조를 정확히 준수하여 작성하라:

## 1. [🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]
- 코어 4종목·지정 관찰 4종목·배당성장 유니버스 내부에서 발생한 금일(`{TODAY_STR}`) 공시 및 `RedFlag`만 간결히 요약하라. (없으면 "기존 유니버스 내 금일 신규 공시 및 악성 Red Flag 없음" 명시)

## 2. [코어 4종목 & 지정 관찰 4종목 정밀 점검표]
- 마크다운 표 컬럼: `| 종목명 (티커) | 역할 | 현재 비중 (목표 밴드) | 현재가 (KRW) | PER | PBR | 배당률 (%) | 최신 공시 (doc_id / 일자) | 실행 의견 |`

## 3. [글로벌 10개 권역 ETF & 8개국 30개 업종 대표주 추세 및 국가별 유망주]
### (3-1) 10개 권역 대표 ETF 매크로 비교표
- 마크다운 표 컬럼: `| 권역 | 티커 | ETF 명칭 | 현재가 (USD) | 1D (%) | 1M (%) | 6M (%) | PER | 배당률 (%) |`

### (3-2) 8개 핵심국 업종 추세 요약표 (업종명·대표종목 매칭)
- 반드시 **마크다운 표**로 작성하며, `section3_country_sector_summary` 원장의 `top3_sector_stocks`와 `bottom3_sector_stocks`에 담긴 **업종명 + 대표종목 + 수익률(%) 매칭 포맷**을 그대로 표기하라:
- 컬럼: `| 국가 | 상승 업종 수 | 1M 평균 (%) | 6M 평균 (%) | 강세 업종 Top 3 (업종명 · 대표종목 1M) | 약세 업종 Bottom 3 (업종명 · 대표종목 1M) |`

### (3-3) 30개 글로벌 업종별 대표기업 매트릭스
- `section3_sector_matrix_30`의 30개 업종 전수에 대해 8개국 대표종목과 1M 글로벌 주도국을 마크다운 표로 정리하라:
- 컬럼: `| 업종명 | 1M 글로벌 주도 | 한국(KR) | 미국(US) | 중국(CN) | 일본(JP) | 대만(TW) | 홍콩(HK) | 베트남(VN) | 인도(IN) |`

### (3-4) 8개국 30업종 데이터 기반 국가별 유망주 선별 (16선)
- `section3_country_promising_picks_16` 원장 전체(8개국 × 2종목 = 16종목)를 빠짐없이 마크다운 표로 출력하고, 핵심 투자 포인트를 요약하라:
- 컬럼: `| 국가 | 선별 트랙 | 업종명 | 종목명 (티커) | 현재가 | 1M (%) | 6M (%) | PER | PBR | ROE (%) | 배당률 (%) | 선별 근거 |`

## 4. [배당성장주 유니버스 통합 Top 10 & 주간·월간 4대 구루 추천]
### (4-1) 배당성장주 통합 스코어 상위 Top 10 (보통주·우선주 스프레드 통합)
- 컬럼: `| 순위 | 종목명 (티커) | 시장/프로파일 | 현재가 | PER | PBR | ROE (%) | 보통주 배당률 | 우선주 할인율·초과스프레드 | 최종점수 | 특이사항 |`

### (4-2) 주간(Weekly) & 월간(Monthly) 4대 투자 구루 추천 (버핏 · 멍거 · 단융핑 · 리루)
- `section4_guru_recommendations`의 **주간(Weekly) 4선**과 **월간(Monthly) 4선**을 각각 마크다운 표로 제시하고 거장별 1줄 코멘트를 작성하라:
- 컬럼: `| 추천 주기 | 투자 구루 (철학 렌즈) | 추천 종목 (티커) | 시장/업종 | 현재가 | PER | PBR | ROE (%) | 배당률 (%) | 선정 사유 |`

## 5. [미편입 한·미 신규 특이공시·기업이벤트 레이더 (DART + SEC/월가 통합)]
### (5-1) 한국 OpenDART 전 시장 신규 공시 레이더 (일간 · 주간 · 월간)
- `section5_new_radar_kr`의 일간(Daily) / 주간(Weekly) / 월간(Monthly) 신규 포착 종목을 공시명, `doc_id`, 접수일, 현재가·PER·PBR·배당률과 함께 정리하라.

### (5-2) 미국 SEC EDGAR + 월가 기업이벤트 레이더 (일간 · 주간 · 월간)
- `section5_new_radar_us`의 일간(Daily) / 주간(Weekly) / 월간(Monthly) 포착 종목을 출처(`SEC_EDGAR` / `GlobeNewswire` / `YF_NEWS`), 이벤트 내용, `doc_id`, 현재가·PER·PBR·배당률과 함께 정리하라.

### [깐깐한 김이사 감사 총평]
- 포트폴리오 건전성, 글로벌 업종·유망주 흐름, 신규 레이더 포착 종목에 대한 실행 지침을 3~4문장으로 마무리하라.
"""
    last_err = None
    for model_name in GEMINI_MODEL_CANDIDATES:
        for attempt in range(2):
            try:
                resp = client.models.generate_content(
                    model=model_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(
                        temperature=0.1,
                        max_output_tokens=16384,
                    ),
                )
                if resp and getattr(resp, "text", None) and resp.text.strip():
                    print(f"✅ AI 리포트 생성 완료 (사용 모델: {model_name})")
                    return model_name, resp.text.strip()
            except Exception as e:
                last_err = e
                print(f"⚠️ 모델 {model_name} 호출 재시도/폴백 ({attempt+1}/2): {e}")
                time.sleep(2.5 * (attempt + 1))
    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


# ==============================================================================
# 8. 통합 무인 파이프라인 메인 실행부
# ==============================================================================
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default=os.environ.get("RUN_MODE", "daily"))
    args, _ = parser.parse_known_args()
    run_mode = args.mode if args.mode in ("daily", "weekly", "monthly") else "daily"

    os.makedirs("cache", exist_ok=True)
    os.makedirs("reports", exist_ok=True)

    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("DART_API_KEY 및 GEMINI_API_KEY 환경변수가 필요합니다.")

    session_tag = get_session_label(NOW_DT)
    print(f"⏳ [1/5] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중 ({NOW_KST} | {session_tag})...")
    code_to_corp, _, _ = get_corp_map()
    watchlist = load_dividend_watchlist()
    core_records = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("⏳ [2/5] 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 30개 업종(업종+대표종목 매칭) 및 국가별 유망주 16선 선별 중...")
    sector_bundle = collect_country_sector_leaders_and_picks()

    print("⏳ [3/5] 배당성장주 유니버스 v2.0 (81개 티커) 통합 Top 10 및 주간·월간 4대 구루 추천 산출 중...")
    div_groups = build_grouped_dividend_universe(watchlist, code_to_corp)
    guru_recs = build_guru_weekly_monthly_picks(div_groups, core_records, sector_bundle["country_promising_picks_16"])

    print("⏳ [4/5] 미편입 한·미 신규 특이공시·기업이벤트 레이더(DART + SEC/월가 3중 엔진) 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        t.replace(".KS", "").replace(".KQ", "") for _, t, _ in COUNTRY_SECTOR_LEADERS["KR"]
    }
    for w in watchlist:
        if w["market"] == "KR":
            excluded_kr.add(w["ticker"])
            excluded_kr.add(w.get("parent_ticker", w["ticker"]))

    excluded_us = (
        {t.upper() for _, t, _ in COUNTRY_SECTOR_LEADERS["US"]}
        | {e["ticker"].upper() for e in REGION_ETFS}
        | {w["ticker"].upper() for w in watchlist if w["market"] == "US"}
    )

    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us)

    prompt_payload = {
        "run_mode": run_mode,
        "timestamp_kst": NOW_KST,
        "session_tag": session_tag,
        "section1_core_and_watchlist_8": core_records,
        "section3_region_etfs_10": region_etfs,
        "section3_country_sector_summary": sector_bundle["country_summary_table"],
        "section3_sector_matrix_30": sector_bundle["sector_matrix_30"],
        "section3_country_promising_picks_16": sector_bundle["country_promising_picks_16"],
        "section4_dividend_top10_grouped": div_groups[:10],
        "section4_dividend_unusual_alerts": [g for g in div_groups if g["unusual_flags"]][:15],
        "section4_guru_recommendations": guru_recs,
        "section5_new_radar_kr": kr_radar,
        "section5_new_radar_us": us_radar,
    }

    full_ledger = {**prompt_payload, "section3_all_240_sector_leaders": sector_bundle["raw_240"]}
    ts_tag = NOW_DT.strftime("%Y%m%d_%H%M")
    ledger_path = f"reports/berkshire_ledger_{ts_tag}.json"
    with open(ledger_path, "w", encoding="utf-8") as f:
        json.dump(full_ledger, f, ensure_ascii=False, indent=2)

    print("🧠 [5/5] AI 버크셔 & 깐깐한 김이사 정밀 감사 리포트 생성 및 발송...")
    used_model, report_body = generate_ai_report(prompt_payload)

    prelim_report = (
        f"# 📊 [AI 버크셔 정기 감사 브리핑] {session_tag}\n"
        f"- **갱신 시각:** {NOW_KST} | **적용 모델:** {used_model}\n\n"
        f"{report_body}"
    )

    docs_status = update_google_doc(GOOGLE_DOC_ID, prelim_report)
    audit_footer = run_auto_audit(prelim_report, prompt_payload, docs_status)

    full_report = (
        f"{prelim_report}\n\n---\n"
        f"수신처: {RECEIVER_EMAIL} · 모델: {used_model}\n"
        f"{audit_footer}"
    )

    report_path = f"reports/berkshire_audit_{ts_tag}.md"
    with open(report_path, "w", encoding="utf-8") as f:
        f.write(full_report)
    print(f"✅ [아티팩트 백업 저장 완료] {report_path}, {ledger_path}")

    send_naver_email(f"[AI 버크셔 통합브리핑] {NOW_DT.strftime('%m/%d %H:%M')} ({session_tag})", full_report)
    print(f"✅ 전체 파이프라인 완료! ({audit_footer})")


if __name__ == "__main__":
    main()
