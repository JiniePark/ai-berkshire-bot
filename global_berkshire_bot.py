import os
import io
import re
import json
import time
import math
import zipfile
import smtplib
import argparse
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

CACHE_DIR = "cache"
REPORT_DIR = "reports"

DART_API_BASE = "https://opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE = "https://m.stock.naver.com/api/stock"
SEC_RSS_BASE = "https://www.sec.gov/cgi-bin/browse-edgar"
SEC_DAILY_IDX_BASE = "https://www.sec.gov/Archives/edgar/daily-index"
SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"

PR_NEWSWIRE_RSS = "https://www.prnewswire.com/rss/financial-services-latest-news/financial-services-latest-news-list.rss"
GLOBENEWSWIRE_RSS = "https://www.globenewswire.com/RssFeed/subjectcode/13-Mergers%20and%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20and%20Acquisitions"

SEC_HEADERS = {
    "User-Agent": "GlobalBerkshireAudit/5.0 (contact: pakjuny@naver.com)",
    "Accept-Encoding": "gzip, deflate",
    "Accept": "application/json, text/xml, application/atom+xml, */*",
}

KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

# 미국 동부시간 시차(14시간) 보정용 날짜 창
US_DAILY_START_DASH = (NOW_DT - timedelta(days=2)).strftime("%Y-%m-%d")
US_D7_DASH = (NOW_DT - timedelta(days=8)).strftime("%Y-%m-%d")
US_D30_DASH = (NOW_DT - timedelta(days=31)).strftime("%Y-%m-%d")

# ------------------------------------------------------------------------------
# 유효 Gemini 모델 라우터 우선순위 (단종된 2.0/2.5 및 미지원 3.8-pro 제외)
# ------------------------------------------------------------------------------
PRIMARY_GEMINI_MODELS = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
    "gemini-3.7-flash",
    "gemini-3.6-flash",
    "gemini-3.5-flash",
]

DEPRECATED_MODEL_KEYWORDS = (
    "gemini-1.",
    "gemini-2.0",
    "gemini-2.5",
    "gemini-3.8-pro",
    "embedding",
    "aqa",
    "imagen",
    "veo",
)

# ==============================================================================
# 2. 유니버스 정의: 코어·관찰 8종목 / 10개 권역 ETF / 8개국 30업종 대표 240종목
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "market": "KR", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재", "target_price": None},
    "111710": {"name": "남화산업", "market": "KR", "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐", "target_price": None},
    "028100": {"name": "동아지질", "market": "KR", "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스", "market": "KR", "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "배당성장+자사주상폐", "target_price": None},
    "036560": {"name": "KZ정밀", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "자산가치+배당성장", "target_price": None},
    "015360": {"name": "INVENI", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "지주밸류업+배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스", "market": "KR", "role": "지정 관찰 (목표 밴드 0~5%)", "track": "고배당성장+자사주소각", "target_price": None},
}

REGION_ETFS = [
    {"region": "한국 (KR)", "ticker": "EWY", "name": "iShares MSCI South Korea"},
    {"region": "미국 (US)", "ticker": "SPY", "name": "SPDR S&P 500"},
    {"region": "일본 (JP)", "ticker": "EWJ", "name": "iShares MSCI Japan"},
    {"region": "중국 본토 (CN)", "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만 (TW)", "ticker": "EWT", "name": "iShares MSCI Taiwan"},
    {"region": "홍콩 (HK)", "ticker": "EWH", "name": "iShares MSCI Hong Kong"},
    {"region": "신흥-베트남 (VN)", "ticker": "VNM", "name": "VanEck Vietnam"},
    {"region": "신흥-인도 (IN)", "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "신흥-남미 (LATAM)", "ticker": "ILF", "name": "iShares Latin America 40"},
    {"region": "신흥-동남아 (ASEAN)", "ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
]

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
        ("조선·해양", "601989.SS", "China Shipbuilding"),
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
        ("제약·CDMO", "4743.TW", "Oneness Biotech"),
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
        ("조선·해양", "PVS.VN", "PetroVietnam Tech Services"),
        ("방위산업", "VEA.VN", "Vietnam Engine & Agri"),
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
        ("게임", "VNZ.VN", "VNG Corp"),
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

POSITIVE_TRIGGERS = (
    "공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주",
    "기업가치제고", "단일판매", "공급계약", "무상증자", "분할"
)
RED_FLAG_WORDS = (
    "유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자",
    "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분"
)

session = requests.Session()


# ==============================================================================
# 3. 공통 유틸리티 & 정규화 함수
# ==============================================================================
def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
    except Exception:
        return None


def parse_num_str(s):
    if s is None:
        return None
    cleaned = re.sub(r"[^0-9.-]", "", str(s))
    return safe_round(cleaned, 2) if cleaned not in ("", "-", ".") else None


def normalize_div_yield(price, div_rate, raw_dy):
    """yfinance dividendYield 100배 뻥튀기 방지 및 배당률 정규화"""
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


def get_session_label(dt: datetime) -> str:
    h = dt.hour
    if 5 <= h < 11:
        return "1회차·미장마감/국장개장전"
    elif 11 <= h < 16:
        return "2회차·아시아장중/DART중간점검"
    elif 16 <= h < 22:
        return "3회차·국장마감/장후공시집중"
    else:
        return "4회차·미장장중/SEC실시간"


# ==============================================================================
# 4. OpenDART & SEC CIK 캐시 로더 + 시세/재무 수집기
# ==============================================================================
def get_corp_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"dart_corp_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    res = session.get(
        f"{DART_API_BASE}/corpCode.xml",
        params={"crtfc_key": DART_API_KEY},
        timeout=25,
    )
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
        code_to_corp = {}
        for x in root.findall("list"):
            sc = (x.findtext("stock_code") or "").strip()
            cc = (x.findtext("corp_code") or "").strip()
            if len(sc) == 6 and cc:
                code_to_corp[sc] = cc

    if code_to_corp:
        with open(cache_path, "w", encoding="utf-8") as f:
            json.dump(code_to_corp, f, ensure_ascii=False)
    return code_to_corp


def get_sec_cik_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"sec_cik_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    cik_map = {}
    try:
        resp = session.get(SEC_TICKERS_URL, headers=SEC_HEADERS, timeout=15)
        if resp.status_code == 200:
            raw = resp.json()
            for _, row in raw.items():
                cik_10 = str(row.get("cik_str", "")).zfill(10)
                tkr = str(row.get("ticker", "")).upper().strip()
                title = str(row.get("title", "")).strip()
                if cik_10 and tkr:
                    cik_map[cik_10] = {"ticker": tkr, "title": title}
            if cik_map:
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(cik_map, f, ensure_ascii=False)
        else:
            print(f"⚠️ SEC CIK 매핑 로드 경고: HTTP {resp.status_code}")
    except Exception as e:
        print(f"⚠️ SEC CIK 매핑 로드 예외: {e}")
    return cik_map


def fetch_yf_metrics(yf_ticker):
    out = {
        "price": None,
        "chg_1d_pct": None,
        "ret_1m_pct": None,
        "ret_6m_pct": None,
        "per": None,
        "fwd_per": None,
        "pbr": None,
        "roe_pct": None,
        "div_yield_pct": None,
        "payout_pct": None,
        "mcap_usd_m": None,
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
            out["price"] = safe_round(
                inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"),
                2,
            )

        out["per"] = safe_round(inf.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)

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
        if inf.get("marketCap") is not None:
            out["mcap_usd_m"] = safe_round(float(inf["marketCap"]) / 1_000_000.0, 1)

        out["div_yield_pct"] = normalize_div_yield(
            out["price"], inf.get("dividendRate"), inf.get("dividendYield")
        )
    except Exception:
        pass
    return out


def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None, "mcap_eok": None}
    try:
        r1 = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        p_str = str(r1.get("closePrice", "")).replace(",", "").strip()
        if p_str.isdigit():
            out["price"] = int(p_str)
        out["chg_pct"] = safe_round(r1.get("fluctuationsRatio"), 2)
    except Exception:
        pass

    try:
        r2 = session.get(f"{NAVER_M_BASE}/{code}/integration", headers={"User-Agent": "Mozilla/5.0"}, timeout=8).json()
        for item in (r2.get("totalInfos") or []):
            k = item.get("code", "")
            v = str(item.get("value", "")).strip()
            if k == "per" and out["per"] is None:
                out["per"] = parse_num_str(v)
            elif k == "pbr" and out["pbr"] is None:
                out["pbr"] = parse_num_str(v)
            elif k in ("dividendYieldRatio", "dividendYield") and out["div_yield"] is None:
                dy_val = parse_num_str(v)
                if dy_val is not None and 0 <= dy_val <= 25.0:
                    out["div_yield"] = dy_val
            elif k == "marketValue":
                out["mcap_eok"] = v.replace("억", "").replace(",", "").strip()
    except Exception:
        pass

    if out["price"] is None or out["pbr"] is None or out["per"] is None or out["div_yield"] is None:
        for suffix in (".KS", ".KQ"):
            ym = fetch_yf_metrics(f"{code}{suffix}")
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


def fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15):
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
# 5. [1/5] 코어·관찰 8종목 & 10개 권역 대표 ETF 수집
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    records = []
    for code, meta in CORE_WATCH_UNIVERSE.items():
        rt = fetch_kr_realtime(code)
        disc = fetch_dart_disclosures(code_to_corp.get(code, ""), bgn_de=D90_STR, page_count=15)
        tp = meta.get("target_price")
        gap_pct = safe_round((tp / rt["price"] - 1) * 100, 1) if (tp and rt.get("price")) else None
        records.append({
            "ticker": code,
            "name": meta["name"],
            "role": meta["role"],
            "track": meta["track"],
            "metrics": rt,
            "target_price": tp,
            "upside_to_target_pct": gap_pct,
            "today_disclosures": [d for d in disc if d["is_today"]],
            "red_flags_90d": [d for d in disc if d["is_red_flag"]],
            "recent_disclosures": disc[:4],
        })
    return records


def collect_region_etfs():
    def _fetch_etf(item):
        m = fetch_yf_metrics(item["ticker"])
        return {**item, "metrics": m}

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_etf, REGION_ETFS))


# ==============================================================================
# 6. [2/5] 8개 핵심국 × 30개 업종 시총 대표 240종목 일괄 추세 분석
# ==============================================================================
def collect_country_sector_leaders():
    all_tickers = []
    for _, pairs in COUNTRY_SECTOR_LEADERS.items():
        for _, tkr, _ in pairs:
            if tkr not in all_tickers:
                all_tickers.append(tkr)

    price_series_map = {}
    try:
        df = yf.download(
            tickers=all_tickers,
            period="6mo",
            interval="1d",
            group_by="ticker",
            auto_adjust=True,
            threads=True,
            progress=False,
        )
        if df is not None and not df.empty:
            for tkr in all_tickers:
                try:
                    if len(all_tickers) == 1:
                        close_s = df["Close"].dropna()
                    elif tkr in df.columns.get_level_values(0):
                        close_s = df[tkr]["Close"].dropna()
                    else:
                        continue
                    if len(close_s) >= 2:
                        price_series_map[tkr] = close_s
                except Exception:
                    continue
    except Exception as e:
        print(f"⚠️ 240종목 일괄 다운로드 경고: {e}")

    full_leaders_by_country = {}
    country_summaries = []
    sector_buckets = {}

    for ctry, pairs in COUNTRY_SECTOR_LEADERS.items():
        ctry_rows = []
        d1_vals, m1_vals, m6_vals = [], [], []
        up_cnt, down_cnt = 0, 0

        for sector_name, tkr, comp_name in pairs:
            s = price_series_map.get(tkr)
            p_now = safe_round(s.iloc[-1], 2) if (s is not None and len(s) >= 1) else None
            r1d = safe_round((s.iloc[-1] / s.iloc[-2] - 1) * 100, 2) if (s is not None and len(s) >= 2) else None
            r1m = safe_round((s.iloc[-1] / s.iloc[-21] - 1) * 100, 2) if (s is not None and len(s) >= 21) else None
            r6m = safe_round((s.iloc[-1] / s.iloc[0] - 1) * 100, 2) if (s is not None and len(s) >= 2) else None

            if r1m is not None and r6m is not None:
                if r1m > 0 and r6m > 0:
                    trend = "상승추세"
                    up_cnt += 1
                elif r1m > 0 and r6m <= 0:
                    trend = "단기반등"
                elif r1m <= 0 and r6m > 0:
                    trend = "조정국면"
                else:
                    trend = "하락추세"
                    down_cnt += 1
            else:
                trend = "N/A"

            if r1d is not None:
                d1_vals.append(r1d)
            if r1m is not None:
                m1_vals.append(r1m)
            if r6m is not None:
                m6_vals.append(r6m)

            row_obj = {
                "country": ctry,
                "sector": sector_name,
                "ticker": tkr,
                "name": comp_name,
                "price": p_now,
                "ret_1d_pct": r1d,
                "ret_1m_pct": r1m,
                "ret_6m_pct": r6m,
                "trend": trend,
            }
            ctry_rows.append(row_obj)
            sector_buckets.setdefault(sector_name, []).append(row_obj)

        full_leaders_by_country[ctry] = ctry_rows
        sorted_1m = sorted([x for x in ctry_rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries.append({
            "country": ctry,
            "matched_count": len(d1_vals),
            "avg_1d_pct": safe_round(sum(d1_vals) / len(d1_vals), 2) if d1_vals else None,
            "avg_1m_pct": safe_round(sum(m1_vals) / len(m1_vals), 2) if m1_vals else None,
            "avg_6m_pct": safe_round(sum(m6_vals) / len(m6_vals), 2) if m6_vals else None,
            "uptrend_sectors": up_cnt,
            "downtrend_sectors": down_cnt,
            "top3_1m": [f"{x['sector']}:{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[:3]],
            "bottom3_1m": [f"{x['sector']}:{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[-3:]],
        })

    sector_matrix_30 = []
    for sec_name, rows in sector_buckets.items():
        valid_1m = [r["ret_1m_pct"] for r in rows if r["ret_1m_pct"] is not None]
        valid_6m = [r["ret_6m_pct"] for r in rows if r["ret_6m_pct"] is not None]
        best_r = max([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], default=None)
        worst_r = min([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], default=None)
        sector_matrix_30.append({
            "sector": sec_name,
            "global_avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "global_avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "leader_1m": f"{best_r['country']}:{best_r['name']}({best_r['ret_1m_pct']:+.1f}%)" if best_r else "N/A",
            "laggard_1m": f"{worst_r['country']}:{worst_r['name']}({worst_r['ret_1m_pct']:+.1f}%)" if worst_r else "N/A",
        })

    return {
        "meta": {"countries": 8, "sectors_per_country": 30, "total_universe": 240, "matched": len(price_series_map)},
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix_30,
        "full_leaders_by_country": full_leaders_by_country,
    }


# ==============================================================================
# 7. [3/5] 배당성장주 유니버스 v2.0 (보통주 통합 + 우선주 배당우위 가산점)
# ==============================================================================
def load_dividend_watchlist():
    for path in ("dividend_growth_watchlist_v2.json", "dividend_growth_watchlist.json"):
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and "stocks" in data:
                return data["stocks"], str(data.get("schema_version", "2.0"))
            if isinstance(data, dict) and "watchlist" in data:
                return data["watchlist"], "1.0"
            if isinstance(data, list):
                return data, "1.0"
    fallback = [
        {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
        {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
        {"ticker": "CLX", "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
    ]
    return fallback, "fallback"


def build_dividend_top10(watchlist, code_to_corp):
    parent_kr_codes = {
        item.get("parent_ticker", item["ticker"])
        for item in watchlist
        if item.get("market") == "KR"
    }
    all_kr_codes = {item["ticker"] for item in watchlist if item.get("market") == "KR"} | parent_kr_codes

    kr_cache = {}

    def _fetch_kr(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr, all_kr_codes):
            kr_cache[sc] = {"rt": rt, "yf": yf_m, "disc": disc}

    non_kr = [it for it in watchlist if it.get("market") != "KR"]
    global_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker", it["ticker"])): it["ticker"] for it in non_kr}
        for fut in as_completed(futs):
            global_cache[futs[fut]] = fut.result()

    grouped = {}
    for item in watchlist:
        mkt = item.get("market", "KR")
        tkr = item["ticker"]
        p_tkr = item.get("parent_ticker", tkr)
        p_name = item.get("parent_name", item["name"])
        is_pref = bool(item.get("is_preferred", False))

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": item.get("sector", ""),
            "eval_profile": item.get("eval_profile", ""),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "unusual_flags": [],
        })

        if mkt == "KR":
            b = kr_cache.get(tkr, {})
            rt, ym = b.get("rt", {}), b.get("yf", {})
            price = rt.get("price") or ym.get("price")
            dy = rt.get("div_yield") if rt.get("div_yield") is not None else ym.get("div_yield_pct")
            chg_1d = rt.get("chg_pct") if rt.get("chg_pct") is not None else ym.get("chg_1d_pct")

            if not grp["common_metrics"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pym = pb.get("rt", {}), pb.get("yf", {})
                grp["common_metrics"] = {
                    "price": prt.get("price") or pym.get("price"),
                    "chg_1d_pct": prt.get("chg_pct") if prt.get("chg_pct") is not None else pym.get("chg_1d_pct"),
                    "per": prt.get("per") or pym.get("per"),
                    "pbr": prt.get("pbr") or pym.get("pbr"),
                    "roe_pct": pym.get("roe_pct"),
                    "div_yield_pct": prt.get("div_yield") if prt.get("div_yield") is not None else pym.get("div_yield_pct"),
                }
                grp["disclosures_30d"] = pb.get("disc", [])[:3]

            if is_pref:
                c_price = grp["common_metrics"].get("price")
                c_dy = grp["common_metrics"].get("div_yield_pct")
                disc_pct = safe_round((1 - price / c_price) * 100, 1) if (price and c_price) else None
                dy_spread = safe_round(dy - c_dy, 2) if (dy is not None and c_dy is not None) else None
                bonus = 0.0
                if dy_spread and dy_spread > 0:
                    bonus += dy_spread * 3.0
                if disc_pct and disc_pct > 0:
                    bonus += disc_pct * 0.1
                bonus = min(10.0, round(bonus, 1))
                grp["preferred_variants"].append({
                    "ticker": tkr,
                    "name": item["name"],
                    "price": price,
                    "chg_1d_pct": chg_1d,
                    "div_yield_pct": dy,
                    "common_discount_pct": disc_pct,
                    "div_yield_spread_pct": dy_spread,
                    "pref_bonus_score": bonus,
                })
        else:
            grp["common_metrics"] = global_cache.get(tkr, {})

        cm = grp["common_metrics"]
        if cm.get("chg_1d_pct") is not None and abs(cm["chg_1d_pct"]) >= 4.0:
            grp["unusual_flags"].append(f"일간급등락({cm['chg_1d_pct']:+.1f}%)")
        for d in grp["disclosures_30d"]:
            if d.get("is_today"):
                grp["unusual_flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                grp["unusual_flags"].append(f"RedFlag:{d['title']}")

    scored = []
    for _, g in grouped.items():
        cm = g["common_metrics"]
        pbr, per, dy, roe = cm.get("pbr"), cm.get("per"), cm.get("div_yield_pct"), cm.get("roe_pct")
        s_val = 30 if (pbr and pbr <= 0.8) else (22 if (pbr and pbr <= 1.2) else (15 if (per and per <= 12) else 10))
        s_div = 35 if (dy and dy >= 5.0) else (28 if (dy and dy >= 3.5) else (20 if (dy and dy >= 2.0) else 10))
        s_roe = 25 if (roe and roe >= 12.0) else (18 if (roe and roe >= 8.0) else 12)
        base_score = s_val + s_div + s_roe
        max_bonus = max([pv["pref_bonus_score"] for pv in g["preferred_variants"]], default=0.0)
        if max_bonus > 0:
            g["unusual_flags"].append(f"우선주배당우위(+{max_bonus}점)")
        g["base_score"] = base_score
        g["pref_bonus"] = max_bonus
        g["final_score"] = round(base_score + max_bonus, 1)
        g["unusual_flags"] = list(dict.fromkeys(g["unusual_flags"]))
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    return scored[:10], len(watchlist), len(scored)


# ==============================================================================
# 8. [4/5] 미편입 한·미 신규 특이공시 레이더 (DART + SEC 공식피드·인덱스·보도자료 RSS)
# ==============================================================================
def scan_kr_new_radar(excluded_codes):
    radar_map = {}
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
                    ent = radar_map.setdefault(sc, {
                        "ticker": sc,
                        "name": cname,
                        "market": "KR",
                        "events": [],
                        "daily_cnt": 0,
                        "weekly_cnt": 0,
                        "monthly_cnt": 0,
                        "score": 0,
                        "reasons": [],
                    })
                    ent["events"].append({
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                    })
                    ent["monthly_cnt"] += 1
                    w_pts = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3 if "대량보유" in rnm else 2)
                    if rdt == TODAY_STR:
                        ent["daily_cnt"] += 1
                        ent["score"] += w_pts * 3
                    elif rdt >= D7_STR:
                        ent["weekly_cnt"] += 1
                        ent["score"] += w_pts * 2
                    else:
                        ent["score"] += w_pts
                    ent["reasons"].append(f"{rdt}:{rnm}(+{w_pts})")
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
            it["reasons"] = it["reasons"][:3]

    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def _resolve_us_target_by_cik(cik_str, cik_map):
    cik_10 = str(cik_str).strip().zfill(10)
    if cik_10 in cik_map:
        return cik_map[cik_10]["ticker"], cik_map[cik_10]["title"], cik_10
    try:
        time.sleep(0.15)
        r = session.get(f"https://data.sec.gov/submissions/CIK{cik_10}.json", headers=SEC_HEADERS, timeout=10)
        if r.status_code == 200:
            j = r.json()
            tkrs = j.get("tickers") or []
            tkr = str(tkrs[0]).upper().strip() if tkrs else ""
            if tkr:
                return tkr, str(j.get("name", tkr)).strip(), cik_10
    except Exception:
        pass
    return "", "", cik_10


def scan_us_new_radar(excluded_tickers, cik_map):
    """SEC 공식 실시간 Atom 피드 + 일일 마스터 인덱스 + 보도자료 RSS + yfinance 교차검증 하이브리드"""
    us_hits = {}

    def _register_hit(tkr, name, date_str, form_label, doc_id, base_pts, source_tag):
        tkr_clean = re.sub(r"[^A-Z.-]", "", str(tkr).upper().strip())
        if not tkr_clean or len(tkr_clean) > 6 or tkr_clean in excluded_tickers:
            return
        if any(bad in name.upper() for bad in ("ACQUISITION CORP", "SPAC", "BLANK CHECK", "TRUST")):
            return
        ent = us_hits.setdefault(tkr_clean, {
            "ticker": tkr_clean,
            "name": name or tkr_clean,
            "market": "US",
            "events": [],
            "daily_cnt": 0,
            "weekly_cnt": 0,
            "monthly_cnt": 0,
            "score": 0,
            "reasons": [],
        })
        ent["events"].append({
            "date": date_str,
            "title": form_label,
            "doc_id": doc_id,
            "source": source_tag,
        })
        ent["monthly_cnt"] += 1
        if date_str >= US_DAILY_START_DASH:
            ent["daily_cnt"] += 1
            ent["score"] += base_pts * 3
        elif date_str >= US_D7_DASH:
            ent["weekly_cnt"] += 1
            ent["score"] += base_pts * 2
        else:
            ent["score"] += base_pts
        ent["reasons"].append(f"[{source_tag}] {form_label} (+{base_pts})")

    # 1) SEC 공식 Current Filings Atom 피드 (SC TO-T, SC 13D, SC 13D/A, 8-K)
    form_specs = [
        ("SC TO-T", 5),
        ("SC 13D", 4),
        ("SC 13D/A", 4),
        ("8-K", 2),
    ]
    for f_type, pts in form_specs:
        try:
            time.sleep(0.2)
            resp = session.get(
                SEC_RSS_BASE,
                params={"action": "getcurrent", "type": f_type, "count": "40", "output": "atom"},
                headers=SEC_HEADERS,
                timeout=15,
            )
            if resp.status_code == 200 and "<entry>" in resp.text:
                root = ET.fromstring(resp.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for ent in root.findall("atom:entry", ns):
                    title_txt = ent.findtext("atom:title", default="", namespaces=ns)
                    updated_txt = ent.findtext("atom:updated", default="", namespaces=ns)[:10] or TODAY_DASH
                    id_txt = ent.findtext("atom:id", default="", namespaces=ns)
                    ciks_found = re.findall(r"\((\d{10})\)", title_txt)
                    if not ciks_found:
                        continue
                    target_cik = ciks_found[-1]
                    tkr, comp_name, _ = _resolve_us_target_by_cik(target_cik, cik_map)
                    if not tkr and len(ciks_found) > 1:
                        tkr, comp_name, _ = _resolve_us_target_by_cik(ciks_found[0], cik_map)
                    adsh_m = re.search(r"accession-number=([0-9-]+)", id_txt)
                    doc_id = adsh_m.group(1) if adsh_m else target_cik
                    if tkr:
                        _register_hit(tkr, comp_name, updated_txt, f"SEC {f_type}", doc_id, pts, "SEC-ATOM")
        except Exception as e:
            print(f"⚠️ SEC Atom 피드({f_type}) 경고: {e}")

    # 2) 최근 영업일 SEC 일일 마스터 인덱스(master.YYYYMMDD.idx) 보완 스캔
    for back_days in range(1, 6):
        dt_chk = NOW_DT - timedelta(days=back_days)
        if dt_chk.weekday() >= 5:
            continue
        qtr = (dt_chk.month - 1) // 3 + 1
        ymd = dt_chk.strftime("%Y%m%d")
        ydash = dt_chk.strftime("%Y-%m-%d")
        idx_url = f"{SEC_DAILY_IDX_BASE}/{dt_chk.year}/QTR{qtr}/master.{ymd}.idx"
        try:
            time.sleep(0.2)
            r_idx = session.get(idx_url, headers=SEC_HEADERS, timeout=15)
            if r_idx.status_code == 200 and "CIK|Company Name|" in r_idx.text:
                lines = r_idx.text.splitlines()
                added_from_idx = 0
                for ln in lines:
                    parts = ln.split("|")
                    if len(parts) < 5:
                        continue
                    cik_raw, cname_raw, fm_raw, fdate_raw, fname_raw = parts[:5]
                    fm_up = fm_raw.strip().upper()
                    if fm_up in ("SC TO-T", "SC TO-I", "SC 13D", "SC 13D/A"):
                        tkr, comp_name, _ = _resolve_us_target_by_cik(cik_raw, cik_map)
                        if tkr:
                            acc_no = fname_raw.split("/")[-1].replace(".txt", "")
                            pts_idx = 5 if "TO" in fm_up else 4
                            _register_hit(tkr, comp_name or cname_raw, fdate_raw.strip() or ydash, f"SEC {fm_up}", acc_no, pts_idx, "SEC-INDEX")
                            added_from_idx += 1
                            if added_from_idx >= 12:
                                break
                if added_from_idx > 0:
                    break
        except Exception:
            continue

    # 3) 공식 보도자료 RSS (PR Newswire / GlobeNewswire: 자사주 매입·특별배당·공개매수)
    rss_keywords = ("share repurchase", "stock buyback", "tender offer", "special dividend")
    for rss_url, tag_nm in ((PR_NEWSWIRE_RSS, "PRN-RSS"), (GLOBENEWSWIRE_RSS, "GNW-RSS")):
        try:
            r_rss = session.get(rss_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=12)
            if r_rss.status_code == 200 and "<item>" in r_rss.text:
                root = ET.fromstring(r_rss.text)
                for item in root.findall(".//item")[:40]:
                    ttl = item.findtext("title", default="")
                    desc = item.findtext("description", default="")
                    blob = f"{ttl} {desc}".lower()
                    if any(kw in blob for kw in rss_keywords):
                        m_tkr = re.search(r"\((?:NYSE|NASDAQ|AMEX)\s*:\s*([A-Z]{1,5})\)", f"{ttl} {desc}")
                        if m_tkr:
                            tkr_rss = m_tkr.group(1).upper()
                            _register_hit(tkr_rss, tkr_rss, TODAY_DASH, ttl[:60], f"{tag_nm}-{TODAY_STR}", 3, tag_nm)
        except Exception:
            continue

    # 4) yfinance 2차 정량·뉴스 교차 검증 및 초소형/동전주 필터링
    all_candidates = sorted(us_hits.values(), key=lambda x: x["score"], reverse=True)[:15]
    verified_hits = []
    for cand in all_candidates:
        ym = fetch_yf_metrics(cand["ticker"])
        p = ym.get("price")
        mcap = ym.get("mcap_usd_m")
        if p is not None and p < 5.0:
            continue
        if mcap is not None and mcap < 300.0:
            continue
        bonus = 0
        if ym.get("pbr") is not None and ym["pbr"] <= 1.2:
            bonus += 2
        if ym.get("div_yield_pct") is not None and ym["div_yield_pct"] >= 3.0:
            bonus += 2
        if ym.get("roe_pct") is not None and ym["roe_pct"] >= 12.0:
            bonus += 1
        cand["score"] += bonus
        cand["metrics"] = ym
        cand["events"] = cand["events"][:3]
        cand["reasons"] = cand["reasons"][:3]
        verified_hits.append(cand)

    daily_us = sorted([x for x in verified_hits if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_us = sorted([x for x in verified_hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_us = sorted(verified_hits, key=lambda x: (x["monthly_cnt"], x["score"]), reverse=True)[:5]

    return {"daily": daily_us, "weekly": weekly_us, "monthly": monthly_us}


# ==============================================================================
# 9. [5/5] AI 버크셔 4인 거장(이중 트랙) 리포트 생성기 + 자동 폴백 라우터
# ==============================================================================
def build_deterministic_fallback_report(payload, last_err):
    """모든 Gemini 모델이 일시적 503 과부하를 겪을 때 프로세스 중단을 막는 정량 폴백 리포트"""
    lines = [
        "> **[시스템 자동 폴백 안내]** 현재 Google Gemini API 서버의 일시적 트래픽 폭주(503)로 인해 수집 완료된 실시간 정량·공시 원장을 기반으로 자동 요약 리포트를 생성했습니다.",
        f"> - 마지막 API 응답: `{str(last_err)[:180]}`",
        "",
        "## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑 (이중 트랙 점검)]",
        "| 종목명 (티커) | 역할 | 현재가 | 등락률 | PER | PBR | 배당률 | 최근 공시 (doc_id) | Red Flag |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- | :---: |",
    ]
    for item in payload.get("core_and_watch_8", []):
        m = item.get("metrics") or {}
        discs = item.get("recent_disclosures") or []
        d_str = f"{discs[0]['title'][:18]} ({discs[0]['doc_id']})" if discs else "N/A"
        rf_str = "주의" if item.get("red_flags_90d") else "정상(Clean)"
        lines.append(
            f"| **{item['name']}** ({item['ticker']}) | {item['role']} | "
            f"{m.get('price', 'N/A')} | {m.get('chg_pct', 'N/A')}% | "
            f"{m.get('per', 'N/A')} | {m.get('pbr', 'N/A')} | {m.get('div_yield', 'N/A')}% | "
            f"{d_str} | {rf_str} |"
        )

    lines.extend([
        "",
        "## 2. [배당성장주 유니버스 Top 10 & 특이점 요약]",
        "| 모회사 (티커) | 시장 | 현재가 | PER | PBR | 배당률 | 우선주 우위가산점 | 최종점수 |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for g in payload.get("dividend_top10", []):
        cm = g.get("common_metrics") or {}
        lines.append(
            f"| **{g['parent_name']}** ({g['parent_ticker']}) | {g['market']} | "
            f"{cm.get('price', 'N/A')} | {cm.get('per', 'N/A')} | {cm.get('pbr', 'N/A')} | "
            f"{cm.get('div_yield_pct', 'N/A')}% | +{g.get('pref_bonus', 0)}점 | **{g.get('final_score', 'N/A')}** |"
        )

    lines.extend([
        "",
        "## 3. [글로벌 10개 권역 ETF & 8개국 30업종 대표주 매크로 요약]",
        "| 권역 | ETF | 현재가 | 1D | 1M | 6M | 배당률 |",
        "| :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for e in payload.get("region_etfs_10", []):
        em = e.get("metrics") or {}
        lines.append(
            f"| {e['region']} | {e['ticker']} | {em.get('price', 'N/A')} | "
            f"{em.get('chg_1d_pct', 'N/A')}% | {em.get('ret_1m_pct', 'N/A')}% | "
            f"{em.get('ret_6m_pct', 'N/A')}% | {em.get('div_yield_pct', 'N/A')}% |"
        )

    lines.extend([
        "",
        "## 4. [미편입 한·미 신규 특이공시 레이더 포착 요약]",
        f"- **한국 DART 신규 포착:** 일간 {len((payload.get('new_radar') or {}).get('kr', {}).get('daily', []))}건 / "
        f"주간 {len((payload.get('new_radar') or {}).get('kr', {}).get('weekly', []))}건 / "
        f"월간 {len((payload.get('new_radar') or {}).get('kr', {}).get('monthly', []))}건",
        f"- **미국 SEC·RSS 신규 포착:** 일간 {len((payload.get('new_radar') or {}).get('us', {}).get('daily', []))}건 / "
        f"주간 {len((payload.get('new_radar') or {}).get('us', {}).get('weekly', []))}건 / "
        f"월간 {len((payload.get('new_radar') or {}).get('us', {}).get('monthly', []))}건",
    ])
    return "\n".join(lines)


def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    compact_json = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자, 증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 규율 — 위반 금지]:
1. 절대 투자금액(원화/외화 평가액·보유주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%)만 사용하라.
2. 원장에 없는 수치는 절대 추정하거나 지어내지 말고 'N/A'로 표기하라.
3. 공시 날짜(`date`)와 접수번호(`doc_id`)는 반드시 아래 JSON 원장에 실제 존재하는 값만 그대로 인용하라.
4. 모든 핵심 종목에 대해 이중 트랙 판정을 병기하라:
   - **Track A (정통 거버넌스 품질 등급):** `COMPOUNDER_PASS` / `CONDITIONAL_PASS` / `GOVERNANCE_DISCOUNT`
   - **Track B (실전 포트폴리오 액션):** `STRONG_BUY` / `ACCUMULATE_DIP` / `HOLD_TRACK` / `INVALIDATED_SELL`

[기준 시각]: {NOW_KST}
[통합 수집 원장]:
{compact_json}

아래 4개 섹션을 정확히 `## 1.`, `## 2.`, `## 3.`, `## 4.` 헤더로 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑 (이중 트랙 판정)]
- 금일(`{TODAY_STR}`) 신규 공시 및 Red Flag 긴급 점검 요약 후, 8종목(신대양제지, 남화산업, 동아지질, F&F홀딩스, 텔코웨어, KZ정밀, INVENI, SNT홀딩스)의 현재가, 1D 등락률, PER, PBR, 배당률, 목표가 괴리율, 최근 공시(`doc_id` 및 `date`), Red Flag 여부, **Track A 등급**, **Track B 액션**을 마크다운 표와 4인 거장 핵심 코멘트로 제시하라.

## 2. [배당성장주 유니버스 Top 10 (보통주 통합 & 우선주 배당 우위)]
- 모회사 보통주 기준으로 통합된 상위 Top 10 그룹 표(종목명, 시장, 현재가, PER, PBR, ROE, 보통주 배당률, 우선주 할인율·초과 배당스프레드, 가산점, 최종점수)와 특이점(급등락·금일공시·Red Flag)을 요약하라.

## 3. [글로벌 10개 권역 ETF & 8개국 30업종 시총 대표 240종목 매크로 추세]
- 10개 권역 대표 ETF(EWY, SPY, EWJ, MCHI, EWT, EWH, VNM, INDA, ILF, ASEA) 비교표와 함께, 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) × 30개 업종 대표 240종목의 국가별 강세/약세 요약표 및 주요 업종 리더·래거드 매트릭스를 분석하라.

## 4. [미편입 한·미 신규 특이공시 레이더 & 깐깐한 김이사 감사 총평]
- 한국 DART 신규 레이더(일간/주간/월간 Top 5) 및 미국 SEC·RSS 신규 레이더(일간/주간/월간 Top 5)의 도출 근거, 공시 `doc_id`, 밸류에이션(PER/PBR/배당률)을 정리하고, 마지막에 **[깐깐한 김이사 감사 총평]** 3문장으로 마무리하라.
"""

    last_err = None
    tried = set()

    def _call_with_backoff(model_list):
        nonlocal last_err
        for raw_name in model_list:
            m_name = raw_name.replace("models/", "").strip()
            if not m_name or m_name in tried:
                continue
            if any(bad in m_name.lower() for bad in DEPRECATED_MODEL_KEYWORDS):
                continue
            tried.add(m_name)

            # 일시적 503/429 트래픽 집중 시 지수 백오프(3초 -> 7초 -> 15초)로 최대 3회 재시도
            for attempt in range(1, 4):
                try:
                    resp = client.models.generate_content(
                        model=m_name,
                        contents=prompt,
                        config=types.GenerateContentConfig(temperature=0.1),
                    )
                    txt = getattr(resp, "text", None)
                    if txt and txt.strip():
                        print(f"✅ AI 리포트 생성 완료 (사용 모델: {m_name}, 시도 {attempt}회차)")
                        return m_name, txt.strip()
                except Exception as e:
                    last_err = e
                    err_str = str(e)
                    # 404 단종/미지원 모델은 대기 없이 즉시 다음 후보 모델로 전환
                    if "404" in err_str or "NOT_FOUND" in err_str:
                        print(f"⚠️ [모델 폴백 전환] {m_name} 미지원(404) -> 다음 후보 모델로 즉시 전환")
                        break
                    # 503 과부하 / 429 할당량 지연은 지수 백오프 대기 후 재시도
                    if any(k in err_str for k in ("503", "UNAVAILABLE", "429", "RESOURCE_EXHAUSTED", "500")):
                        wait_sec = (2 ** attempt) + 1
                        print(f"⚠️ [모델 재시도 대기] {m_name} 일시 과부하({attempt}/3) -> {wait_sec}초 후 재시도")
                        time.sleep(wait_sec)
                        continue
                    print(f"⚠️ [모델 폴백 전환] {m_name} 예외: {e}")
                    break
        return None, None

    # 1단계: 검증된 최신 모델 리스트 순차 호출
    used_model, report_text = _call_with_backoff(PRIMARY_GEMINI_MODELS)
    if report_text:
        return used_model, report_text

    # 2단계: API 키에서 현재 사용 가능한 generateContent 모델 동적 탐색 후 폴백
    try:
        discovered = []
        for m in client.models.list():
            name_low = getattr(m, "name", "").lower()
            actions = getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or []
            if "gemini" in name_low and "generateContent" in actions:
                if not any(bad in name_low for bad in DEPRECATED_MODEL_KEYWORDS):
                    discovered.append(m.name)
        discovered.sort(reverse=True)
        used_model, report_text = _call_with_backoff(discovered[:6])
        if report_text:
            return used_model, report_text
    except Exception as e:
        last_err = e
        print(f"⚠️ [동적 모델 목록 조회 실패]: {e}")

    # 3단계: 최종 무중단 정량 폴백 리포트 반환 (exit code 1 방지 및 원장·메일 정상 발송 보장)
    print("⚠️ 모든 Gemini 모델 일시 응답 지연 -> 수집 완료된 정량 원장 기반 자동 폴백 리포트로 전환합니다.")
    return "QUANT_FALLBACK (503-Safe)", build_deterministic_fallback_report(payload, last_err)


# ==============================================================================
# 10. 자동 무결성 감사 + 아티팩트 저장 + Google Docs + 네이버 HTML 메일 발송
# ==============================================================================
def run_auto_audit(report_text, payload, docs_status):
    warnings = []
    for sec in ("## 1.", "## 2.", "## 3.", "## 4."):
        if sec not in report_text:
            warnings.append(f"섹션누락({sec})")

    core_list = payload.get("core_and_watch_8", [])
    missing_core = [c["name"] for c in core_list if (c.get("metrics") or {}).get("price") is None]
    if missing_core:
        warnings.append(f"코어현재가결측({','.join(missing_core)})")

    sec_meta = (payload.get("country_sector_leaders_240") or {}).get("meta") or {}
    matched_240 = sec_meta.get("matched", 0)
    kr_d = len(((payload.get("new_radar") or {}).get("kr") or {}).get("daily") or [])
    us_m = len(((payload.get("new_radar") or {}).get("us") or {}).get("monthly") or [])

    tag = (
        f"## 1~4.OK | 8개국240종목매칭({matched_240}/240) | "
        f"레이더(KR일간:{kr_d}건/US월간:{us_m}건) | Docs:{docs_status}"
    )
    if warnings:
        return f"⚠️ **[자동 감사 검증 경고]** {' ; '.join(warnings)} || {tag}"
    return f"✔ **[자동 감사 검증 통과]** {tag}"


def save_local_artifacts(report_text, full_ledger):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(full_ledger, f, ensure_ascii=False, indent=2)
    print(f"✅ [아티팩트 백업 저장 완료] {md_path}, {json_path}")


def update_google_doc(doc_id, text):
    if not doc_id or "여기에_" in doc_id:
        return "미설정"
    try:
        if GCP_SA_JSON:
            from google.oauth2 import service_account
            creds = service_account.Credentials.from_service_account_info(
                json.loads(GCP_SA_JSON),
                scopes=["https://www.googleapis.com/auth/documents"],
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
        print("✅ [Google Docs 동기화 완료]")
        return "동기화완료"
    except Exception as e:
        print(f"⚠️ [Google Docs 오류]: {e}")
        return f"오류({type(e).__name__})"


def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.6; max-width: 1020px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []
    bold_pat = re.compile(r"\*\*(.+?)\*\*")

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            return
        html_parts.append(
            '<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 13px;">'
        )
        for idx, r_line in enumerate(table_rows):
            cells = [c.strip() for c in r_line.strip("|").split("|")]
            if idx == 1 and all(set(c) <= set("-: ") for c in cells):
                continue
            tag = "th" if idx == 0 else "td"
            bg = "#f3f4f6" if idx == 0 else ("#ffffff" if idx % 2 == 1 else "#f9fafb")
            row_cells = []
            for c in cells:
                c_html = bold_pat.sub(r"<strong>\1</strong>", c)
                row_cells.append(
                    f'<{tag} style="border: 1px solid #d1d5db; padding: 6px 8px; text-align: left; background: {bg};">'
                    f'{c_html}</{tag}>'
                )
            html_parts.append("<tr>" + "".join(row_cells) + "</tr>")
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

        formatted = bold_pat.sub(r"<strong>\1</strong>", line)
        if s.startswith("# "):
            html_parts.append(f'<h2 style="color: #111827; border-bottom: 2px solid #2563eb; padding-bottom: 6px;">{formatted[2:]}</h2>')
        elif s.startswith("## "):
            html_parts.append(f'<h3 style="color: #1e3a8a; margin-top: 22px;">{formatted[3:]}</h3>')
        elif s.startswith("### "):
            html_parts.append(f'<h4 style="color: #374151; margin-top: 14px;">{formatted[4:]}</h4>')
        elif s.startswith("> "):
            html_parts.append(f'<blockquote style="border-left: 3px solid #2563eb; padding-left: 10px; color: #4b5563; margin: 8px 0;">{formatted[2:]}</blockquote>')
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin-left: 12px;">• {formatted[2:]}</div>')
        elif s == "---":
            html_parts.append('<hr style="border: none; border-top: 1px solid #e5e7eb; margin: 18px 0;">')
        elif s:
            html_parts.append(f"<p style='margin: 6px 0;'>{formatted}</p>")

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)


def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS or "여기에_" in NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 환경변수가 설정되지 않아 메일을 발송할 수 없습니다.")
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
# 11. 메인 실행 파이프라인
# ==============================================================================
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default=os.environ.get("RUN_MODE", "daily"))
    args, _ = parser.parse_known_args()
    run_mode = args.mode if args.mode in ("daily", "weekly", "monthly") else "daily"

    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    session_label = get_session_label(NOW_DT)
    print(f"⏳ [1/5] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중 ({NOW_KST} | {session_label})...")
    code_to_corp = get_corp_map()
    sec_cik_map = get_sec_cik_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("🌍 [2/5] 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 30개 업종 시총 대표 240종목 추세 수집 중...")
    sector_leaders = collect_country_sector_leaders()

    watchlist, schema_ver = load_dividend_watchlist()
    print(f"💰 [3/5] 배당성장주 유니버스 v{schema_ver} ({len(watchlist)}개 티커) 정량 스코어링 중...")
    div_top10, total_tickers, total_groups = build_dividend_top10(watchlist, code_to_corp)

    print("📡 [4/5] 미편입 한·미 신규 특징주 레이더(DART + SEC 공식피드·인덱스·보도자료 RSS) 스캔 중...")
    excluded_kr = (
        set(CORE_WATCH_UNIVERSE.keys())
        | {it["ticker"] for it in watchlist if it.get("market") == "KR"}
        | {it.get("parent_ticker", "") for it in watchlist if it.get("market") == "KR"}
        | {tkr.split(".")[0] for _, tkr, _ in COUNTRY_SECTOR_LEADERS["KR"]}
    )
    excluded_us = (
        {it["ticker"].upper() for it in watchlist if it.get("market") != "KR"}
        | {etf["ticker"].upper() for etf in REGION_ETFS}
        | {tkr.upper() for _, tkr, _ in COUNTRY_SECTOR_LEADERS["US"]}
    )
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us, sec_cik_map)

    sector_leaders_for_ai = {
        "meta": sector_leaders["meta"],
        "country_summaries": sector_leaders["country_summaries"],
        "sector_matrix_30": sector_leaders["sector_matrix_30"],
    }

    payload_for_ai = {
        "run_mode": run_mode,
        "session_label": session_label,
        "timestamp_kst": NOW_KST,
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "country_sector_leaders_240": sector_leaders_for_ai,
        "dividend_universe_meta": {
            "schema_version": schema_ver,
            "total_tickers": total_tickers,
            "total_groups": total_groups,
        },
        "dividend_top10": div_top10,
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    full_ledger_backup = dict(payload_for_ai)
    full_ledger_backup["country_sector_leaders_240_full"] = sector_leaders["full_leaders_by_country"]

    print("🧠 [5/5] AI 버크셔 4인 거장(이중 트랙 판정) + 증거기반 감사관 통합 브리핑 생성 및 발송...")
    used_model, report_body = generate_ai_report(payload_for_ai)

    prelim_report = (
        f"# 📊 [AI 버크셔 정밀감사] {session_label}\n"
        f"- **갱신 시각:** {NOW_KST} | **적용 모델:** {used_model}\n\n"
        f"{report_body}"
    )

    docs_status = update_google_doc(GOOGLE_DOC_ID, prelim_report)
    audit_footer = run_auto_audit(prelim_report, payload_for_ai, docs_status)

    final_report = (
        f"{prelim_report}\n\n---\n"
        f"수신처: {RECEIVER_EMAIL} · 모델: {used_model}\n"
        f"{audit_footer}"
    )

    save_local_artifacts(final_report, full_ledger_backup)
    send_naver_email(
        f"[AI 버크셔 정밀감사] {NOW_DT.strftime('%m/%d %H:%M')} ({session_label}) 포트폴리오·30업종·SEC발굴",
        final_report,
    )
    print(f"✅ 전체 파이프라인 완료! ({audit_footer})")


if __name__ == "__main__":
    main()
