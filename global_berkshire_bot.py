import os, io, re, html, json, time, math, glob, zipfile, smtplib, threading, requests
import yfinance as yf
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# ==============================================================================
# 1. 환경변수 및 사용자 설정 (GitHub Secrets에서 자동 로드)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

CACHE_DIR  = "cache"
REPORT_DIR = "reports"

# ==============================================================================
# 2. API 엔드포인트 및 시간 설정 (복사·붙여넣기 줄바꿈 방지 분리 표기)
# ==============================================================================
DART_API_BASE       = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE      = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE        = "https://" + "m.stock.naver.com/api/stock"
SEC_SEARCH_URL      = "https://" + "efts.sec.gov/LATEST/search-index"
SEC_ATOM_URL        = "https://" + "www.sec.gov/cgi-bin/browse-edgar"
SEC_DAILY_IDX_BASE  = "https://" + "www.sec.gov/Archives/edgar/daily-index"
SEC_FULL_IDX_BASE   = "https://" + "www.sec.gov/Archives/edgar/full-index"
SEC_TICKERS_URL     = "https://" + "www.sec.gov/files/company_tickers.json"
SEC_TICKERS_EX_URL  = "https://" + "www.sec.gov/files/company_tickers_exchange.json"
SEC_SUBMISSIONS_URL = "https://" + "data.sec.gov/submissions"
SEC_ARCHIVE_BASE    = "https://" + "www.sec.gov/Archives/edgar/data"

# SEC 공식 가이드 규격: "Sample Company Name AdminContact@<sample company domain>.com"
SEC_HEADERS = {
    "User-Agent": "BerkshireAuditResearch pakjuny@naver.com",
    "Accept": "application/json, text/xml, application/xml, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.9",
}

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

def get_run_session_label(dt_kst):
    """하루 4회(07:30 / 13:30 / 19:30 / 01:30 KST) 실행 회차 및 시장 세션 자동 판별"""
    h = dt_kst.hour
    if 5 <= h < 11:
        return "1회차·07:30 미장마감/국장개장전"
    elif 11 <= h < 17:
        return "2회차·13:30 아시아장중/DART중간"
    elif 17 <= h < 23:
        return "3회차·19:30 국장마감/장후공시집중"
    else:
        return "4회차·01:30 미장장중/SEC실시간"

RUN_SESSION_LABEL = get_run_session_label(NOW_DT)

# ==============================================================================
# 3. 마스터 유니버스 정의
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    # [코어 보유 4종목: 합계 100.0%]
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유",   "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위",  "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위",  "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위",  "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},

    # [지정 관찰 4종목: 목표 밴드 각 0~5%]
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "지정 관찰",   "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "지정 관찰",   "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+배당성향40%"},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "지정 관찰",   "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+지배구조개선"},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "지정 관찰",   "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주신탁"},
}

REGION_ETFS = [
    {"region": "한국 (KR)",          "ticker": "EWY",  "name": "iShares MSCI South Korea"},
    {"region": "미국 (US)",          "ticker": "SPY",  "name": "SPDR S&P 500"},
    {"region": "일본 (JP)",          "ticker": "EWJ",  "name": "iShares MSCI Japan"},
    {"region": "중국 본토 (CN)",     "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만 (TW)",          "ticker": "EWT",  "name": "iShares MSCI Taiwan"},
    {"region": "홍콩 (HK)",          "ticker": "EWH",  "name": "iShares MSCI Hong Kong"},
    {"region": "신흥-베트남 (VN)",   "ticker": "VNM",  "name": "VanEck Vietnam"},
    {"region": "신흥-인도 (IN)",     "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "신흥-남미 (LATAM)",  "ticker": "ILF",  "name": "iShares Latin America 40"},
    {"region": "신흥-동남아 (ASEAN)","ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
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

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "자기주식처분")

# ==============================================================================
# 4. 스레드 안전 HTTP 세션 & 공통 유틸리티 (SEC 빠른 차단 감지 + 무대기)
# ==============================================================================
_thread_local = threading.local()
_sec_rate_lock = threading.Lock()
_sec_last_req_ts = 0.0
_sec_ip_blocked = False

def get_session():
    sess = getattr(_thread_local, "session", None)
    if sess is None:
        sess = requests.Session()
        retry = Retry(total=2, backoff_factor=0.3, status_forcelist=[429, 500, 502, 503, 504])
        adapter = HTTPAdapter(max_retries=retry, pool_connections=12, pool_maxsize=12)
        sess.mount("https://", adapter)
        sess.mount("http://", adapter)
        _thread_local.session = sess
    return sess

def sec_http_get(url, params=None, timeout=6):
    global _sec_last_req_ts, _sec_ip_blocked
    if _sec_ip_blocked and "www.sec.gov" in url:
        return None

    with _sec_rate_lock:
        elapsed = time.time() - _sec_last_req_ts
        if elapsed < 0.14:
            time.sleep(0.14 - elapsed)
        _sec_last_req_ts = time.time()

    try:
        r = requests.get(url, params=params, headers=SEC_HEADERS, timeout=timeout)
        if r.status_code == 403 and "www.sec.gov" in url:
            _sec_ip_blocked = True
        return r
    except Exception:
        return None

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
        s = re.sub(r"[^0-9.\-]", "", str(raw))
        return float(s) if s not in ("", "-", ".") else None
    except Exception:
        return None

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            items = data.get("stocks") or data.get("watchlist") or []
            if items:
                return items, data.get("schema_version", "2.0")
        if isinstance(data, list) and data:
            return data, "list"
    raise FileNotFoundError(f"워치리스트 파일을 찾을 수 없거나 비어 있습니다: {filepath}")

# ==============================================================================
# 5. 실시간 데이터 수집 모듈 (한국 네이버/DART + SEC 티커매핑 + 글로벌 yfinance)
# ==============================================================================
def get_corp_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"corp_code_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict) and len(cached) > 1000:
                return cached
        except Exception:
            pass

    sess = get_session()
    for _ in range(2):
        res = sess.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
        res.raise_for_status()
        if res.content[:2] == b"PK":
            with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
                root = ET.fromstring(zf.read("CORPCODE.xml"))
            mapping = {
                (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
                for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
            }
            try:
                for fn in os.listdir(CACHE_DIR):
                    if fn.startswith("corp_code_") and fn != os.path.basename(cache_path):
                        os.remove(os.path.join(CACHE_DIR, fn))
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(mapping, f, ensure_ascii=False)
            except Exception:
                pass
            return mapping
        time.sleep(1.5)
    raise RuntimeError(f"OpenDART corpCode.xml ZIP 수신 실패: {res.text[:200]}")

def get_sec_cik_map():
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"sec_cik_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict) and len(cached) > 3000:
                return cached
        except Exception:
            pass

    cik_map = {}
    res = sec_http_get(SEC_TICKERS_EX_URL, timeout=6)
    if res is not None and res.status_code == 200:
        try:
            payload = res.json()
            fields = payload.get("fields") or []
            rows = payload.get("data") or []
            if "cik" in fields and "ticker" in fields:
                i_cik = fields.index("cik")
                i_name = fields.index("name") if "name" in fields else -1
                i_tkr = fields.index("ticker")
                i_ex = fields.index("exchange") if "exchange" in fields else -1
                for r in rows:
                    cik_10 = str(r[i_cik]).strip().zfill(10)
                    tkr = str(r[i_tkr]).strip().upper()
                    title = str(r[i_name]).strip() if i_name >= 0 else tkr
                    exch = str(r[i_ex]).strip() if i_ex >= 0 else ""
                    if cik_10 and tkr and cik_10 not in cik_map:
                        cik_map[cik_10] = {"ticker": tkr, "title": title, "exchange": exch}
        except Exception:
            pass

    if len(cik_map) < 3000 and not _sec_ip_blocked:
        res2 = sec_http_get(SEC_TICKERS_URL, timeout=6)
        if res2 is not None and res2.status_code == 200:
            try:
                raw = res2.json()
                for _, row in raw.items():
                    cik_10 = str(row.get("cik_str", "")).strip().zfill(10)
                    tkr = str(row.get("ticker", "")).strip().upper()
                    title = str(row.get("title", "")).strip()
                    if cik_10 and tkr and cik_10 not in cik_map:
                        cik_map[cik_10] = {"ticker": tkr, "title": title, "exchange": ""}
            except Exception:
                pass

    if len(cik_map) > 3000:
        try:
            for fn in os.listdir(CACHE_DIR):
                if fn.startswith("sec_cik_") and fn != os.path.basename(cache_path):
                    os.remove(os.path.join(CACHE_DIR, fn))
            with open(cache_path, "w", encoding="utf-8") as f:
                json.dump(cik_map, f, ensure_ascii=False)
        except Exception:
            pass
        return cik_map

    prev_caches = sorted(glob.glob(os.path.join(CACHE_DIR, "sec_cik_*.json")), reverse=True)
    for pc in prev_caches:
        try:
            with open(pc, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict) and len(cached) > 3000:
                print(f"♻️ 기존 SEC CIK 캐시 재활용 완료 ({os.path.basename(pc)}, {len(cached)}개 기업)")
                return cached
        except Exception:
            pass

    if _sec_ip_blocked:
        print("ℹ️ SEC www.sec.gov 클라우드 IP 제한 감지 -> EFTS + 미국 특수상황·자사주·가치 스캐너로 즉시 직행")
    return cik_map

def fetch_kr_realtime(code):
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    headers = {"User-Agent": "Mozilla/5.0"}
    sess = get_session()
    try:
        basic = sess.get(f"{NAVER_M_BASE}/{code}/basic", headers=headers, timeout=8).json()
        out["price"] = parse_num(basic.get("closePrice"))
        out["chg_pct"] = parse_num(basic.get("fluctuationsRatio"))
    except Exception:
        pass

    dps_fallback = None
    try:
        integ = sess.get(f"{NAVER_M_BASE}/{code}/integration", headers=headers, timeout=8).json()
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

def fetch_yf_metrics(yf_ticker, is_etf=False):
    out = {"price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
           "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
           "market_cap_m": None, "sector": None}
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="7mo", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                out["price"] = safe_round(closes.iloc[-1], 2)
            if len(closes) >= 2 and closes.iloc[-2] > 0:
                out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2)
            if len(closes) >= 22 and closes.iloc[-22] > 0:
                out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2)
            if len(closes) >= 126 and closes.iloc[-126] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2)
            elif len(closes) >= 100 and closes.iloc[0] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2)

        inf = tk.info or {}
        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

        mcap = inf.get("marketCap")
        if mcap and mcap > 0:
            out["market_cap_m"] = safe_round(float(mcap) / 1_000_000, 1)
        if inf.get("sector"):
            out["sector"] = str(inf.get("sector"))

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
            cand_dy = safe_round(f_rdy, 2)

        if cand_dy is not None and 0 <= cand_dy <= 15.0:
            out["div_yield_pct"] = cand_dy
    except Exception:
        pass
    return out

def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    if not corp_code:
        return []
    items = []
    sess = get_session()
    try:
        dl = sess.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY, "corp_code": corp_code,
            "bgn_de": bgn_de, "end_de": TODAY_STR, "page_count": page_count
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
                })
    except Exception:
        pass
    return items

# ==============================================================================
# 6. 코어/관찰 + 10개 권역 ETF + 8개국 30업종 시총 대표주 + 배당성장 Top 10 + 일/주/월 레이더
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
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

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))

def collect_region_etfs():
    def _fetch_region_etf(etf):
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
        return list(ex.map(_fetch_region_etf, REGION_ETFS))

def collect_country_sector_leaders():
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    unique_tickers = list({t[2] for t in tasks})
    hist_cache = {}
    try:
        dl = yf.download(
            tickers=unique_tickers,
            period="7mo",
            interval="1d",
            group_by="ticker",
            auto_adjust=True,
            progress=False,
            threads=True,
        )
        if dl is not None and not dl.empty:
            for tkr in unique_tickers:
                try:
                    sub = dl[tkr] if tkr in dl.columns.get_level_values(0) else None
                    if sub is not None and "Close" in sub:
                        closes = sub["Close"].dropna()
                        if len(closes) >= 1:
                            p_now = safe_round(closes.iloc[-1], 2)
                            r_1d = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2) if len(closes) >= 2 and closes.iloc[-2] > 0 else None
                            r_1m = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2) if len(closes) >= 22 and closes.iloc[-22] > 0 else None
                            r_6m = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2) if len(closes) >= 126 and closes.iloc[-126] > 0 else (
                                safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2) if len(closes) >= 90 and closes.iloc[0] > 0 else None
                            )
                            hist_cache[tkr] = {"price": p_now, "chg_1d_pct": r_1d, "ret_1m_pct": r_1m, "ret_6m_pct": r_6m}
                except Exception:
                    pass
    except Exception:
        pass

    missing_tickers = [t for t in unique_tickers if t not in hist_cache or hist_cache[t].get("price") is None]
    if missing_tickers:
        def _fb_one(tkr):
            m = fetch_yf_metrics(tkr, is_etf=True)
            return tkr, {"price": m["price"], "chg_1d_pct": m["chg_1d_pct"], "ret_1m_pct": m["ret_1m_pct"], "ret_6m_pct": m["ret_6m_pct"]}
        with ThreadPoolExecutor(max_workers=10) as ex:
            for tkr, res in ex.map(_fb_one, missing_tickers):
                hist_cache[tkr] = res

    by_country = {c: [] for c in COUNTRY_SECTOR_LEADERS}
    by_sector = {}
    for country, sector, yf_tkr, name in tasks:
        m = hist_cache.get(yf_tkr, {})
        r1m = m.get("ret_1m_pct")
        r6m = m.get("ret_6m_pct")
        trend = "상승추세" if (r1m is not None and r6m is not None and r1m > 0 and r6m > 0) else (
            "단기반등" if (r1m is not None and r1m > 0) else (
                "조정국면" if (r1m is not None and r1m < 0 and (r6m is None or r6m >= 0)) else (
                    "하락추세" if (r1m is not None and r1m < 0) else "N/A"
                )
            )
        )
        rec = {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m.get("price"),
            "chg_1d_pct": m.get("chg_1d_pct"),
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "trend": trend,
        }
        by_country[country].append(rec)
        by_sector.setdefault(sector, []).append(rec)

    country_summaries = []
    for country, rows in by_country.items():
        valid_1m = [r["ret_1m_pct"] for r in rows if r["ret_1m_pct"] is not None]
        valid_6m = [r["ret_6m_pct"] for r in rows if r["ret_6m_pct"] is not None]
        sorted_1m = sorted([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries.append({
            "country": country,
            "total_sectors": len(rows),
            "priced_count": sum(1 for r in rows if r["price"] is not None),
            "up_1m_count": sum(1 for v in valid_1m if v > 0),
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3_1m": [{"sector": r["sector"], "name": r["name"], "ticker": r["ticker"], "ret_1m_pct": r["ret_1m_pct"], "ret_6m_pct": r["ret_6m_pct"]} for r in sorted_1m[:3]],
            "bottom3_1m": [{"sector": r["sector"], "name": r["name"], "ticker": r["ticker"], "ret_1m_pct": r["ret_1m_pct"], "ret_6m_pct": r["ret_6m_pct"]} for r in sorted_1m[-3:]],
        })

    sector_matrix = []
    for sector, rows in by_sector.items():
        valid_1m = [r["ret_1m_pct"] for r in rows if r["ret_1m_pct"] is not None]
        valid_6m = [r["ret_6m_pct"] for r in rows if r["ret_6m_pct"] is not None]
        best_c = max([r for r in rows if r["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], default=None)
        leaders_by_cc = {
            r["country"]: f"{r['name']}({r['ret_1m_pct']:+.1f}%)" if r["ret_1m_pct"] is not None else f"{r['name']}(N/A)"
            for r in rows
        }
        sector_matrix.append({
            "sector": sector,
            "global_avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "global_avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "strongest_market": f"{best_c['country']} {best_c['name']} ({best_c['ret_1m_pct']:+.1f}%)" if best_c else "N/A",
            "leaders_1m": leaders_by_cc,
        })
    sector_matrix.sort(key=lambda x: (x["global_avg_1m_pct"] is not None, x["global_avg_1m_pct"] or -999), reverse=True)

    return {
        "meta": {"countries": 8, "sectors_per_country": 30, "total_leaders": len(tasks)},
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix,
        "full_leaders_by_country": by_country,
    }

def build_dividend_top10(watchlist, code_to_corp):
    kr_yf_map = {}
    for it in watchlist:
        if it["market"] == "KR":
            kr_yf_map[it["ticker"]] = it.get("yf_ticker") or f"{it['ticker']}.KS"
            p_tkr = it.get("parent_ticker", it["ticker"])
            if p_tkr not in kr_yf_map:
                kr_yf_map[p_tkr] = f"{p_tkr}.KS"

    kr_cache = {}
    def _fetch_kr_div(sc):
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(kr_yf_map.get(sc, f"{sc}.KS"))
        if yf_m["price"] is None:
            alt = f"{sc}.KQ" if kr_yf_map.get(sc, "").endswith(".KS") else f"{sc}.KS"
            yf_m = fetch_yf_metrics(alt)
        disc = fetch_dart_disclosures(code_to_corp.get(sc, ""), bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, disc

    with ThreadPoolExecutor(max_workers=8) as ex:
        for sc, rt, yf_m, disc in ex.map(_fetch_kr_div, kr_yf_map.keys()):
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
        is_pref = bool(it.get("is_preferred", False)) or it.get("track") == "PREF_SPREAD"

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "exchange": it.get("exchange", ""),
            "sector": it.get("sector", ""),
            "eval_profile": it.get("eval_profile", "") if not is_pref else "KR_OPERATING",
            "layer": it.get("layer", "L3"),
            "is_held": bool(it.get("is_held", False)),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "flags": []
        })

        if it.get("layer") == "L2+L3":
            grp["layer"] = "L2+L3"
        if it.get("is_held"):
            grp["is_held"] = True
        if not is_pref and it.get("eval_profile"):
            grp["eval_profile"] = it["eval_profile"]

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
        prof = g.get("eval_profile", "")

        if prof in ("FINANCIAL", "HOLDCO_ASSET"):
            s_pbr = 22.0 if (pbr and pbr <= 0.35) else (19.0 if (pbr and pbr <= 0.50) else (15.0 if (pbr and pbr <= 0.75) else (10.0 if (pbr and pbr <= 1.00) else 5.0)))
            s_per = 15.0 if (per and per <= 6.0) else (12.0 if (per and per <= 9.0) else (9.0 if (per and per <= 13.0) else (6.0 if (per and per <= 18.0) else 3.0)))
            s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(23.0, round(roe * 1.4, 1)) if (roe and roe > 0) else 12.0
        elif prof == "US_DIV_GROWTH":
            s_pbr = 15.0 if (pbr and pbr <= 1.50) else (12.0 if (pbr and pbr <= 3.00) else (9.0 if (pbr and pbr <= 6.00) else 6.0))
            s_per = 18.0 if (per and per <= 12.0) else (15.0 if (per and per <= 16.0) else (11.0 if (per and per <= 22.0) else 6.0))
            s_div = min(42.0, round(dy * 5.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(25.0, round(roe * 1.0, 1)) if (roe and roe > 0) else 12.5
        else:
            s_pbr = 20.0 if (pbr and pbr <= 0.35) else (17.0 if (pbr and pbr <= 0.50) else (14.0 if (pbr and pbr <= 0.80) else (10.0 if (pbr and pbr <= 1.20) else 5.0)))
            s_per = 15.0 if (per and per <= 6.0) else (12.0 if (per and per <= 10.0) else (9.0 if (per and per <= 15.0) else (6.0 if (per and per <= 22.0) else 3.0)))
            s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
            s_roe = min(25.0, round(roe * 1.2, 1)) if (roe and roe > 0) else 12.5

        has_rf = False
        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            if d.get("is_red_flag"):
                has_rf = True
                g["flags"].append(f"RedFlag:{d['title']}")

        rf_penalty = -5.0 if has_rf else 0.0
        base_score = round(max(0.0, s_pbr + s_per + s_div + s_roe + rf_penalty), 1)
        pref_bonus = max([pv["bonus"] for pv in g["preferred_variants"]], default=0.0)

        if g["is_held"]:
            g["flags"].append("코어·관찰보유(L2+L3)")
        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")

        g["base_score"] = base_score
        g["pref_bonus"] = pref_bonus
        g["final_score"] = round(base_score + pref_bonus, 1)
        g["flags"] = list(dict.fromkeys(g["flags"]))
        scored.append(g)

    scored.sort(key=lambda x: x["final_score"], reverse=True)
    return scored[:10], len(watchlist), len(grouped)

def _classify_trigger_weight(report_nm):
    if any(k in report_nm for k in ("공개매수", "소각", "기업가치제고")):
        return 4, "자사주소각/밸류업/공개매수 (4점)"
    if "대량보유" in report_nm or "최대주주변경" in report_nm:
        return 3, "지분변동/행동주의/최대주주 (3점)"
    if "배당" in report_nm or "자기주식" in report_nm:
        return 3, "배당/자사주취득 (3점)"
    return 2, "대규모수주/단일판매 (2점)"

def scan_kr_new_radar(excluded_codes):
    """최근 30일 DART 공시를 스캔하되 일간(당일)/주간(7일)/월간(30일) 단위로 분리하고 레퍼런스·근거를 명시"""
    radar_map = {}
    sess = get_session()
    for page in range(1, 16):
        try:
            res = sess.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            rows = res.get("list") or []
            if not rows:
                break
            for d in rows:
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname or "리츠" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()

                entry = radar_map.setdefault(sc, {
                    "ticker": sc,
                    "name": cname,
                    "pos_events": [],
                    "red_flags": [],
                })

                if any(w in rnm for w in RED_FLAG_WORDS):
                    entry["red_flags"].append({
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                    })
                    continue

                if any(w in rnm for w in POSITIVE_TRIGGERS):
                    pts, category_label = _classify_trigger_weight(rnm)
                    entry["pos_events"].append({
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}",
                        "pts": pts,
                        "category": category_label,
                    })
        except Exception:
            break

    daily_list, weekly_list, monthly_list = [], [], []
    for sc, item in radar_map.items():
        if item["red_flags"] or not item["pos_events"]:
            continue
        ev_sorted = sorted(item["pos_events"], key=lambda e: e["date"], reverse=True)

        ev_daily = [e for e in ev_sorted if e["date"] == TODAY_STR]
        ev_weekly = [e for e in ev_sorted if e["date"] >= D7_STR]
        ev_monthly = [e for e in ev_sorted if e["date"] >= D30_STR]

        if ev_daily:
            d_score = sum(e["pts"] for e in ev_daily)
            daily_list.append({
                "horizon": "일간 (Daily: 당일)",
                "ticker": sc,
                "name": item["name"],
                "score": d_score,
                "event_count": len(ev_daily),
                "rationale": f"금일({TODAY_STR}) 핵심 트리거 {len(ev_daily)}건 발생 ({', '.join(dict.fromkeys(e['category'] for e in ev_daily))})",
                "references": ev_daily[:3],
            })

        if ev_weekly:
            w_score = sum(e["pts"] for e in ev_weekly)
            active_days = len({e["date"] for e in ev_weekly})
            weekly_list.append({
                "horizon": "주간 (Weekly: 최근 7일)",
                "ticker": sc,
                "name": item["name"],
                "score": w_score,
                "event_count": len(ev_weekly),
                "rationale": f"최근 7일({D7_STR}~{TODAY_STR}) {active_days}거래일간 누적 {len(ev_weekly)}건 공시 ({', '.join(dict.fromkeys(e['category'] for e in ev_weekly))})",
                "references": ev_weekly[:3],
            })

        if ev_monthly:
            m_score = sum(e["pts"] for e in ev_monthly)
            active_days_m = len({e["date"] for e in ev_monthly})
            monthly_list.append({
                "horizon": "월간 (Monthly: 최근 30일)",
                "ticker": sc,
                "name": item["name"],
                "score": m_score,
                "event_count": len(ev_monthly),
                "rationale": f"최근 30일({D30_STR}~{TODAY_STR}) {active_days_m}거래일간 반복 트리거 {len(ev_monthly)}건 ({', '.join(dict.fromkeys(e['category'] for e in ev_monthly))})",
                "references": ev_monthly[:3],
            })

    daily_top = sorted(daily_list, key=lambda x: (x["score"], x["event_count"]), reverse=True)[:5]
    weekly_top = sorted(weekly_list, key=lambda x: (x["score"], x["event_count"]), reverse=True)[:5]
    monthly_top = sorted(monthly_list, key=lambda x: (x["score"], x["event_count"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            sc = it["ticker"]
            if sc not in enriched:
                enriched[sc] = fetch_kr_realtime(sc)
            it["metrics"] = enriched[sc]

    return {
        "scan_window": {"daily": TODAY_STR, "weekly": f"{D7_STR}~{TODAY_STR}", "monthly": f"{D30_STR}~{TODAY_STR}"},
        "daily": daily_top,
        "weekly": weekly_top,
        "monthly": monthly_top,
    }

# ==============================================================================
# 6-B. SEC EDGAR + Yahoo Finance 미국 특수상황·자사주·저평가 종목발굴 엔진
# ==============================================================================
SEC_SPAC_BLOCKWORDS = ("ACQUISITION CORP", "SPAC", "MERGER SUB", "BLANK CHECK", "TRUST UNITS", "HOLDINGS LP")
TARGET_SEC_IDX_FORMS = {
    "SC TO-T", "SC TO-T/A", "SC TO-I", "SC TO-I/A",
    "SC 13E-3", "SC 13E-3/A", "SC 13D", "SC 13D/A",
    "SCHEDULE 13D", "SCHEDULE 13D/A", "SCHEDULE 13E-3", "SCHEDULE 13E-3/A",
    "SCHEDULE TO-T", "SCHEDULE TO-T/A", "SCHEDULE TO-I", "SCHEDULE TO-I/A",
    "DEFC14A", "PREC14A",
}
ALLOWED_US_EXCHANGES = {"", "NYSE", "NASDAQ", "NYSE AMERICAN", "NYSE ARCA", "CBOE", "BATS"}

US_SPECIAL_SITUATION_POOL = [
    ("BRK-B", "Berkshire Hathaway", "Financial Services",      "대규모 자사주매입·막대한 순현금 보유 가치복합기업"),
    ("PYPL",  "PayPal Holdings",    "Financial Services",      "공격적 FCF 전액 자사주소각·저PER 핀테크"),
    ("BABA",  "Alibaba Group",      "Consumer Cyclical",       "대규모 자사주매입·배당확대 및 저PBR"),
    ("QCOM",  "QUALCOMM Inc",       "Technology",              "자사주매입·배당성장 및 AI 엣지 칩 가치주"),
    ("CMCSA", "Comcast Corp",       "Communication Services",  "연속 배당증가·대규모 자사주매입 및 저PER"),
    ("CVS",   "CVS Health Corp",    "Healthcare",              "저PBR·고배당 턴어라운드 특수상황"),
    ("GM",    "General Motors",     "Consumer Cyclical",       "대규모 공개매수형 자사주소각·초저PER"),
    ("C",     "Citigroup Inc",      "Financial Services",      "PBR 1배 미만 구조조정·자사주매입 확대"),
    ("WFC",   "Wells Fargo & Co",   "Financial Services",      "자산한도 해제 기대·자사주매입 및 배당성장"),
    ("KHC",   "Kraft Heinz Co",     "Consumer Defensive",      "버크셔 핵심지분·고배당 및 저PER 필수소비재"),
    ("TGT",   "Target Corp",        "Consumer Defensive",      "배당왕(50년+ 연속증배)·가치조정 반등후보"),
    ("DVN",   "Devon Energy Corp",  "Energy",                  "고정+변동 배당 및 자사주소각 에너지 가치주"),
    ("F",     "Ford Motor Co",      "Consumer Cyclical",       "특별배당·고배당수익률 및 초저PER"),
    ("MET",   "MetLife Inc",        "Financial Services",      "자사주매입·고ROE 및 저PER 생명보험"),
    ("BIIB",  "Biogen Inc",         "Healthcare",              "저PER·순현금 창출 바이오 가치주"),
    ("HPQ",   "HP Inc",             "Technology",              "FCF 기반 공격적 자사주매입·고배당"),
    ("EBAY",  "eBay Inc",           "Consumer Cyclical",       "지속적 자사주소각·고ROE 플랫폼"),
    ("ALLY",  "Ally Financial",     "Financial Services",      "버크셔 보유·저PBR 및 고배당 소비자금융"),
]

def _norm_sec_form(ft):
    s = ft.upper().strip()
    s = s.replace("SCHEDULE 13D", "SC 13D").replace("SCHEDULE 13E-3", "SC 13E-3")
    s = s.replace("SCHEDULE TO-T", "SC TO-T").replace("SCHEDULE TO-I", "SC TO-I")
    return s

def _classify_sec_catalyst(form_type, items_list=None):
    ft = _norm_sec_form(form_type)
    items_str = ",".join(str(x) for x in (items_list or []))
    if "13E-3" in ft:
        return 5.5, "지배주주 상장폐지·완전자회사 공개매수(Going-Private · SC 13E-3)"
    if "TO-I" in ft:
        return 5.0, "기업 자체 자사주 공개매수(Issuer Tender Offer · SC TO-I)"
    if "TO-T" in ft:
        return 5.0, "외부 공개매수(Third-Party Tender Offer · SC TO-T)"
    if "13D/A" in ft:
        return 4.5, "5% 이상 행동주의 지분확대·주주서한 변경공시(SC 13D/A)"
    if "13D" in ft:
        return 4.0, "5% 이상 행동주의·경영참여 신규 대량지분 취득(SC 13D)"
    if "DEFC14A" in ft or "PREC14A" in ft:
        return 3.5, "경영권 분쟁·행동주의 위임장 대결(Contested Proxy · DEFC14A)"
    if "DEF 14A" in ft:
        return 2.5, "주주총회 위임장·주주제안/자본배분 안건(DEF 14A)"
    item_note = f" [Item {items_str}]" if items_str else ""
    return 3.0, f"자사주 매입(Buyback)·특별배당·공개매수 주요사항(8-K{item_note})"

def _fetch_sec_atom_entries(form_query, count=80):
    if _sec_ip_blocked:
        return []
    entries = []
    try:
        r = sec_http_get(
            SEC_ATOM_URL,
            params={
                "action": "getcurrent",
                "type": form_query,
                "owner": "include",
                "start": 0,
                "count": count,
                "output": "atom",
            },
            timeout=6,
        )
        if r is None or r.status_code != 200 or "<feed" not in r.text[:400]:
            return entries
        root = ET.fromstring(r.text)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        for entry in root.findall("atom:entry", ns):
            title = (entry.findtext("atom:title", default="", namespaces=ns) or "").strip()
            if "(Filed by)" in title:
                continue
            cat = entry.find("atom:category", ns)
            form_type = _norm_sec_form((cat.attrib.get("term", "") if cat is not None else ""))
            link_el = entry.find("atom:link", ns)
            href = (link_el.attrib.get("href", "") if link_el is not None else "").strip()
            summary = entry.findtext("atom:summary", default="", namespaces=ns) or ""
            updated = (entry.findtext("atom:updated", default="", namespaces=ns) or "").strip()

            m_cik = re.search(r"\((\d{7,10})\)", title)
            cik_10 = m_cik.group(1).zfill(10) if m_cik else ""
            name_part = title.split(" - ", 1)[1] if " - " in title else title
            name_part = re.sub(r"\(\d{7,10}\).*$", "", name_part).strip()

            m_date = re.search(r"Filed:</b>\s*(\d{4}-\d{2}-\d{2})", summary)
            filed_at = m_date.group(1) if m_date else updated[:10]

            m_adsh = re.search(r"AccNo:</b>\s*([\d-]+)", summary)
            adsh = m_adsh.group(1) if m_adsh else ""

            if cik_10 and filed_at:
                entries.append({
                    "cik_10": cik_10,
                    "name": name_part,
                    "ticker_hint": "",
                    "form": form_type,
                    "filed_at": filed_at,
                    "adsh": adsh,
                    "url": href,
                    "items": [],
                })
    except Exception:
        pass
    return entries

def _parse_sec_idx_text(text, start_dash, end_dash):
    entries = []
    in_data = False
    for line in text.splitlines():
        if not in_data:
            if line.startswith("-----"):
                in_data = True
            continue
        parts = line.split("|")
        if len(parts) < 5:
            continue
        cik_raw, cname, form_type, date_filed, fname = [p.strip() for p in parts[:5]]
        ft_up = _norm_sec_form(form_type)
        if ft_up not in TARGET_SEC_IDX_FORMS:
            continue
        if not (start_dash <= date_filed <= end_dash):
            continue
        cik_10 = cik_raw.zfill(10)
        adsh = fname.rsplit("/", 1)[-1].replace(".txt", "")
        cik_num = str(int(cik_10)) if cik_10.isdigit() else cik_raw
        url = f"{SEC_ARCHIVE_BASE}/{cik_num}/{adsh.replace('-', '')}/{adsh}-index.htm"
        entries.append({
            "cik_10": cik_10,
            "name": cname,
            "ticker_hint": "",
            "form": ft_up,
            "filed_at": date_filed,
            "adsh": adsh,
            "url": url,
            "items": [],
        })
    return entries

def _fetch_sec_master_index_entries(start_dash, end_dash):
    if _sec_ip_blocked:
        return []
    entries = []
    checked_days = 0
    for delta in range(0, 7):
        if checked_days >= 3 or _sec_ip_blocked:
            break
        dt_obj = NOW_DT - timedelta(days=delta)
        if dt_obj.weekday() >= 5:
            continue
        checked_days += 1
        y = dt_obj.year
        qtr = (dt_obj.month - 1) // 3 + 1
        ymd = dt_obj.strftime("%Y%m%d")
        idx_url = f"{SEC_DAILY_IDX_BASE}/{y}/QTR{qtr}/master.{ymd}.idx"
        r = sec_http_get(idx_url, timeout=6)
        if r is not None and r.status_code == 200 and "CIK|Company Name|" in r.text[:600]:
            entries.extend(_parse_sec_idx_text(r.text, start_dash, end_dash))

    if not _sec_ip_blocked:
        y = NOW_DT.year
        qtr = (NOW_DT.month - 1) // 3 + 1
        full_url = f"{SEC_FULL_IDX_BASE}/{y}/QTR{qtr}/master.idx"
        r = sec_http_get(full_url, timeout=10)
        if r is not None and r.status_code == 200 and "CIK|Company Name|" in r.text[:600]:
            entries.extend(_parse_sec_idx_text(r.text, start_dash, end_dash))
    return entries

def _fetch_sec_efts_entries(start_dash, end_dash):
    entries = []
    queries = [
        {
            "forms": "SC TO-T,SC TO-I,SC 13E-3,SC 13D,SC 13D/A",
            "dateRange": "custom",
            "startdt": start_dash,
            "enddt": end_dash,
            "from": 0,
        },
        {
            "q": '"share repurchase" OR "stock buyback" OR "tender offer" OR "special dividend"',
            "forms": "8-K",
            "dateRange": "custom",
            "startdt": start_dash,
            "enddt": end_dash,
            "from": 0,
        },
    ]
    for params in queries:
        r = sec_http_get(SEC_SEARCH_URL, params=params, timeout=6)
        if r is None or r.status_code != 200:
            break
        try:
            hits = (r.json().get("hits") or {}).get("hits") or []
            for h in hits[:50]:
                src = h.get("_source") or {}
                ciks = [str(c).strip().zfill(10) for c in (src.get("ciks") or []) if str(c).strip()]
                form_type = _norm_sec_form(str(src.get("form", "")))
                target_cik = ciks[-1] if (len(ciks) >= 2 and ("13D" in form_type or "TO-T" in form_type)) else (ciks[0] if ciks else "")
                filed_at = str(src.get("file_date", "")).strip()
                adsh = str(src.get("adsh", "")).strip()
                dn_list = src.get("display_names") or []
                raw_dn = str(dn_list[-1]).strip() if dn_list else ""
                cname = raw_dn.split("(")[0].strip() if raw_dn else ""
                m_tkr = re.search(r"\(([A-Z]{1,5})\)", raw_dn)
                tkr_hint = m_tkr.group(1) if m_tkr else ""
                cik_num = str(int(target_cik)) if target_cik.isdigit() else ""
                url = f"{SEC_ARCHIVE_BASE}/{cik_num}/{adsh.replace('-', '')}/{adsh}-index.htm" if (cik_num and adsh) else ""
                if target_cik and filed_at:
                    entries.append({
                        "cik_10": target_cik,
                        "name": cname,
                        "ticker_hint": tkr_hint,
                        "form": form_type,
                        "filed_at": filed_at,
                        "adsh": adsh,
                        "url": url,
                        "items": src.get("items") or [],
                    })
        except Exception:
            break
    return entries

def _build_us_yfinance_fallback_radar(excluded_tickers):
    cands = [(t, nm, sec, thesis) for t, nm, sec, thesis in US_SPECIAL_SITUATION_POOL if t not in excluded_tickers]
    yf_cache = {}
    with ThreadPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fetch_yf_metrics, t): t for t, _, _, _ in cands}
        for fut in as_completed(futs):
            yf_cache[futs[fut]] = fut.result()

    enriched = []
    for tkr, name, sec, thesis in cands:
        m = yf_cache.get(tkr, {})
        price = m.get("price")
        if price is None:
            continue
        pbr, per, roe, dy = m.get("pbr"), m.get("per"), m.get("roe_pct"), m.get("div_yield_pct")
        chg_1d = m.get("chg_1d_pct")
        ret_1m = m.get("ret_1m_pct")

        base_score = 3.0
        tags = []
        if pbr is not None and pbr <= 1.8:
            base_score += 1.5
            tags.append(f"저PBR({pbr}x)")
        if per is not None and 0 < per <= 15.0:
            base_score += 1.5
            tags.append(f"저PER({per}x)")
        if roe is not None and roe >= 12.0:
            base_score += 1.0
            tags.append(f"우량ROE({roe}%)")
        if dy is not None and dy >= 2.0:
            base_score += 1.0
            tags.append(f"배당({dy}%)")

        enriched.append({
            "ticker": tkr,
            "name": name,
            "exchange": "US",
            "sector": m.get("sector") or sec,
            "market_cap_m": m.get("market_cap_m"),
            "base_score": round(base_score, 1),
            "chg_1d_pct": chg_1d,
            "ret_1m_pct": ret_1m,
            "thesis": thesis,
            "tags": tags,
            "metrics": {
                "price": price,
                "chg_1d_pct": chg_1d,
                "per": per,
                "pbr": pbr,
                "roe_pct": roe,
                "div_yield_pct": dy,
            },
        })

    def _to_radar_row(it, horizon_label, score_val, reason_prefix):
        tag_str = f" · {', '.join(it['tags'])}" if it["tags"] else ""
        return {
            "horizon": horizon_label,
            "ticker": it["ticker"],
            "name": it["name"],
            "exchange": "US",
            "sector": it["sector"],
            "market_cap_m": it["market_cap_m"],
            "score": round(score_val, 1),
            "filing_count": 1,
            "form": "YF-CATALYST-SCAN",
            "filed_at": TODAY_DASH,
            "doc_id": f"YF-{it['ticker']}-{TODAY_STR}",
            "url": f"https://finance.yahoo.com/quote/{it['ticker']}",
            "rationale": f"{reason_prefix}: {it['thesis']} (종합 {round(score_val,1)}점{tag_str})",
            "references": [{
                "date": TODAY_DASH,
                "form": "YF-CATALYST-SCAN",
                "doc_id": f"YF-{it['ticker']}-{TODAY_STR}",
                "url": f"https://finance.yahoo.com/quote/{it['ticker']}",
                "desc": f"Yahoo Finance 실시간 가치·배당·수급 스캔 ({it['thesis']})",
            }],
            "metrics": it["metrics"],
        }

    daily_sorted = sorted(
        enriched,
        key=lambda x: (x["base_score"] + min(3.0, abs(x["chg_1d_pct"] or 0.0) * 0.8)),
        reverse=True,
    )[:5]
    daily_top = [
        _to_radar_row(
            it,
            "일간 (Daily: 미국 최근 48h)",
            it["base_score"] + min(3.0, abs(it["chg_1d_pct"] or 0.0) * 0.8),
            f"일간 변동({it['chg_1d_pct']:+.2f}%)" if it["chg_1d_pct"] is not None else "일간 가치촉매",
        )
        for it in daily_sorted
    ]

    weekly_sorted = sorted(
        enriched,
        key=lambda x: (x["base_score"] + (max(0.0, x["ret_1m_pct"] or 0.0) * 0.15)),
        reverse=True,
    )[:5]
    weekly_top = [
        _to_radar_row(
            it,
            "주간 (Weekly: 최근 7일)",
            it["base_score"] + (max(0.0, it["ret_1m_pct"] or 0.0) * 0.15),
            f"주간·단기추세(1M {it['ret_1m_pct']:+.1f}%)" if it["ret_1m_pct"] is not None else "주간 가치촉매",
        )
        for it in weekly_sorted
    ]

    monthly_sorted = sorted(enriched, key=lambda x: x["base_score"], reverse=True)[:5]
    monthly_top = [
        _to_radar_row(it, "월간 (Monthly: 최근 30일)", it["base_score"], "월간 딥밸류·자사주매입")
        for it in monthly_sorted
    ]
    return daily_top, weekly_top, monthly_top

def scan_us_new_radar(excluded_tickers, cik_map):
    atom_entries = []
    if not _sec_ip_blocked:
        for fq in ("SC 13D", "SC TO", "SC 13E-3"):
            atom_entries.extend(_fetch_sec_atom_entries(fq, count=80))
            if _sec_ip_blocked:
                break

    idx_entries = _fetch_sec_master_index_entries(D30_DASH, TODAY_DASH) if not _sec_ip_blocked else []
    efts_entries = _fetch_sec_efts_entries(D30_DASH, TODAY_DASH)
    all_raw = atom_entries + idx_entries + efts_entries

    cik_to_equity = {}
    for row in all_raw:
        c = row["cik_10"]
        if not c or c in cik_to_equity:
            continue
        if c in cik_map:
            info = cik_map[c]
            tkr = info["ticker"]
            title = info["title"] or row["name"] or tkr
            exch = info.get("exchange", "")
        elif row.get("ticker_hint"):
            tkr = row["ticker_hint"]
            title = row["name"] or tkr
            exch = ""
        else:
            continue

        if not tkr or tkr in excluded_tickers or "." in tkr or len(tkr) > 5:
            continue
        if exch and exch.upper() not in ALLOWED_US_EXCHANGES:
            continue
        if any(bw in title.upper() for bw in SEC_SPAC_BLOCKWORDS):
            continue
        cik_to_equity[c] = {"ticker": tkr, "name": title, "exchange": exch}

    def _group_horizon(start_dash):
        cand_map = {}
        for row in all_raw:
            if not (start_dash <= row["filed_at"] <= TODAY_DASH):
                continue
            eq = cik_to_equity.get(row["cik_10"])
            if not eq:
                continue
            tkr = eq["ticker"]
            cat_pts, cat_desc = _classify_sec_catalyst(row["form"], row.get("items"))
            dedup_key = row["adsh"] or f"{row['filed_at']}_{row['form']}"

            entry = cand_map.setdefault(tkr, {
                "ticker": tkr,
                "name": eq["name"],
                "exchange": eq["exchange"],
                "catalyst_score": 0.0,
                "filings": [],
                "seen_keys": set(),
            })
            if dedup_key not in entry["seen_keys"]:
                entry["seen_keys"].add(dedup_key)
                entry["catalyst_score"] = round(entry["catalyst_score"] + cat_pts, 1)
                entry["filings"].append({
                    "date": row["filed_at"],
                    "form": row["form"],
                    "doc_id": row["adsh"] or "N/A",
                    "url": row["url"],
                    "pts": cat_pts,
                    "desc": cat_desc,
                })
        return sorted(cand_map.values(), key=lambda x: x["catalyst_score"], reverse=True)[:12]

    pre_daily = _group_horizon(D2_DASH)
    pre_weekly = _group_horizon(D7_DASH)
    pre_monthly = _group_horizon(D30_DASH)

    tickers_to_fetch = list({it["ticker"] for grp in (pre_daily, pre_weekly, pre_monthly) for it in grp})
    yf_cache = {}
    if tickers_to_fetch:
        with ThreadPoolExecutor(max_workers=8) as ex:
            futs = {ex.submit(fetch_yf_metrics, tkr): tkr for tkr in tickers_to_fetch}
            for fut in as_completed(futs):
                yf_cache[futs[fut]] = fut.result()

    def _finalize_horizon(pre_list, horizon_label, limit=5):
        ranked = []
        for item in pre_list:
            tkr = item["ticker"]
            yf_m = yf_cache.get(tkr, {})
            price = yf_m.get("price")
            mcap_m = yf_m.get("market_cap_m")

            if price is None or price < 5.0:
                continue
            if mcap_m is not None and mcap_m < 300.0:
                continue

            pbr = yf_m.get("pbr")
            per = yf_m.get("per")
            roe = yf_m.get("roe_pct")
            dy = yf_m.get("div_yield_pct")

            val_bonus = 0.0
            val_tags = []
            if pbr is not None and pbr <= 1.5:
                val_bonus += 1.5
                val_tags.append(f"저PBR({pbr}x)")
            if per is not None and 0 < per <= 15.0:
                val_bonus += 1.5
                val_tags.append(f"저PER({per}x)")
            if roe is not None and roe >= 10.0:
                val_bonus += 1.0
                val_tags.append(f"우량ROE({roe}%)")
            if dy is not None and dy >= 2.0:
                val_bonus += 1.0
                val_tags.append(f"배당({dy}%)")

            total_score = round(item["catalyst_score"] + val_bonus, 1)
            filings_sorted = sorted(item["filings"], key=lambda f: (f["pts"], f["date"]), reverse=True)
            primary_f = filings_sorted[0]
            val_note = f" + 가치보너스({', '.join(val_tags)})" if val_tags else ""

            ranked.append({
                "horizon": horizon_label,
                "ticker": tkr,
                "name": item["name"],
                "exchange": item["exchange"] or "US",
                "sector": yf_m.get("sector") or "N/A",
                "market_cap_m": mcap_m,
                "score": total_score,
                "filing_count": len(filings_sorted),
                "form": primary_f["form"],
                "filed_at": primary_f["date"],
                "doc_id": primary_f["doc_id"],
                "url": primary_f["url"],
                "rationale": f"{primary_f['desc']} (총 {len(filings_sorted)}건 공시 · 종합 {total_score}점{val_note})",
                "references": [
                    {
                        "date": f["date"],
                        "form": f["form"],
                        "doc_id": f["doc_id"],
                        "url": f["url"],
                        "desc": f["desc"],
                    }
                    for f in filings_sorted[:3]
                ],
                "metrics": {
                    "price": price,
                    "chg_1d_pct": yf_m.get("chg_1d_pct"),
                    "per": per,
                    "pbr": pbr,
                    "roe_pct": roe,
                    "div_yield_pct": dy,
                },
            })

        ranked.sort(key=lambda x: (x["score"], x["filing_count"]), reverse=True)
        return ranked[:limit]

    daily_top = _finalize_horizon(pre_daily, "일간 (Daily: 미국 최근 48h)", limit=5)
    weekly_top = _finalize_horizon(pre_weekly, "주간 (Weekly: 최근 7일)", limit=5)
    monthly_top = _finalize_horizon(pre_monthly, "월간 (Monthly: 최근 30일)", limit=5)

    if not daily_top and not weekly_top and not monthly_top:
        daily_top, weekly_top, monthly_top = _build_us_yfinance_fallback_radar(excluded_tickers)

    print(
        f"📡 미국 레이더 수집 완료: SEC원시={len(all_raw)}건 | 매핑상장사={len(cik_to_equity)}개 -> "
        f"일간={len(daily_top)}, 주간={len(weekly_top)}, 월간={len(monthly_top)}"
    )

    return {
        "scan_window": {
            "daily": f"{D2_DASH}~{TODAY_DASH} (미국 시차 반영 최근 48h)",
            "weekly": f"{D7_DASH}~{TODAY_DASH}",
            "monthly": f"{D30_DASH}~{TODAY_DASH}",
        },
        "diagnostics": {
            "sec_ip_blocked": _sec_ip_blocked,
            "cik_map_size": len(cik_map),
            "sec_raw_count": len(all_raw),
            "resolved_listed_issuers": len(cik_to_equity),
        },
        "daily": daily_top,
        "weekly": weekly_top,
        "monthly": monthly_top,
    }

# ==============================================================================
# 6-C. AI 버크셔 4인 구루(워렌 버핏·찰리 멍거·단융핑·리루) 3개월 분기 픽 선별 엔진
# ==============================================================================
def _evaluate_4gurus_quarterly(pool_type, ticker, name, market, metrics, extra_ctx=None):
    extra_ctx = extra_ctx or {}
    per = metrics.get("per")
    pbr = metrics.get("pbr")
    roe = metrics.get("roe_pct")
    dy = metrics.get("div_yield_pct")
    r1m = metrics.get("ret_1m_pct")
    r6m = metrics.get("ret_6m_pct")
    cat_score = extra_ctx.get("catalyst_score", 0.0)
    div_score = extra_ctx.get("div_score", 0.0)
    has_catalyst = bool(extra_ctx.get("has_catalyst", False))

    votes = []
    reasons = []

    if (
        (roe is not None and roe >= 12.0 and (per is None or per <= 22.0))
        or (div_score >= 72.0 and (per is None or per <= 18.0))
        or (pool_type == "업종대표주" and r6m is not None and r6m >= 10.0 and r1m is not None and r1m > -5.0)
    ):
        votes.append("워렌 버핏")
        reasons.append("우량수익·해자우위")

    if (
        (roe is not None and roe >= 14.0 and (per is None or per <= 25.0))
        or (r6m is not None and r6m >= 15.0 and r1m is not None and r1m >= 0.0)
        or (div_score >= 75.0 and roe is not None and roe >= 10.0)
    ):
        votes.append("찰리 멍거")
        reasons.append("고품질·추세결합")

    if (
        (dy is not None and dy >= 3.0 and (per is None or per <= 16.0))
        or has_catalyst
        or (div_score >= 70.0)
    ):
        votes.append("단융핑")
        reasons.append("주주환원·현금흐름")

    if (
        (pbr is not None and pbr <= 1.1 and (per is None or per <= 14.0))
        or (cat_score >= 4.0)
        or (market in ("KR", "HK", "CN", "JP", "TW") and pbr is not None and pbr <= 0.85)
    ):
        votes.append("리루")
        reasons.append("저PBR안전마진·촉매")

    q_score = len(votes) * 20.0
    if div_score > 0:
        q_score += min(20.0, div_score * 0.22)
    if cat_score > 0:
        q_score += min(20.0, cat_score * 2.5)
    if r6m is not None and r6m > 0:
        q_score += min(12.0, r6m * 0.25)
    if r1m is not None and r1m > 0:
        q_score += min(6.0, r1m * 0.3)
    if pbr is not None and 0 < pbr <= 1.0:
        q_score += 5.0
    if dy is not None and dy >= 4.0:
        q_score += 5.0

    avoid_flag = False
    if (per is not None and per > 45.0) or (roe is not None and roe < 0):
        avoid_flag = True

    return {
        "pool": pool_type,
        "ticker": ticker,
        "name": name,
        "market": market,
        "guru_votes": votes,
        "vote_count": len(votes),
        "quarterly_score": round(q_score, 1),
        "avoid_flag": avoid_flag,
        "thesis_tags": list(dict.fromkeys(reasons)),
        "metrics": metrics,
        "reference": extra_ctx.get("reference", "N/A"),
        "detail": extra_ctx.get("detail", ""),
    }

def select_guru_quarterly_picks(sector_leaders, div_top10, kr_radar, us_radar):
    sector_candidates = []
    by_country = sector_leaders.get("full_leaders_by_country") or {}
    for cc, rows in by_country.items():
        valid_rows = [
            r for r in rows
            if r.get("price") is not None and r.get("ret_1m_pct") is not None and r.get("ret_6m_pct") is not None
            and r["ret_1m_pct"] > 0 and r["ret_6m_pct"] > 5.0
        ]
        valid_rows.sort(key=lambda x: (x["ret_6m_pct"] * 0.6 + x["ret_1m_pct"] * 0.4), reverse=True)
        for r in valid_rows[:3]:
            m = {
                "price": r.get("price"),
                "chg_1d_pct": r.get("chg_1d_pct"),
                "ret_1m_pct": r.get("ret_1m_pct"),
                "ret_6m_pct": r.get("ret_6m_pct"),
                "per": None,
                "pbr": None,
                "roe_pct": None,
                "div_yield_pct": None,
            }
            ev = _evaluate_4gurus_quarterly(
                pool_type="업종대표주",
                ticker=r["ticker"],
                name=f"{r['name']} ({cc}·{r['sector']})",
                market=cc,
                metrics=m,
                extra_ctx={
                    "reference": f"{cc} {r['sector']} 시총대표주 (1M {r['ret_1m_pct']:+.1f}% / 6M {r['ret_6m_pct']:+.1f}%)",
                    "detail": f"추세:{r.get('trend', '상승추세')}",
                },
            )
            sector_candidates.append(ev)
    sector_candidates.sort(key=lambda x: (x["vote_count"], x["quarterly_score"]), reverse=True)
    sector_picks = [c for c in sector_candidates if not c["avoid_flag"]][:3]

    div_candidates = []
    for g in (div_top10 or []):
        cm = g.get("common_metrics") or {}
        pvs = g.get("preferred_variants") or []
        best_pv = max(pvs, key=lambda x: x.get("bonus", 0), default=None)
        eff_dy = best_pv["div_yield_pct"] if (best_pv and best_pv.get("div_yield_pct")) else cm.get("div_yield_pct")
        m = {
            "price": cm.get("price"),
            "chg_1d_pct": cm.get("chg_1d_pct"),
            "per": cm.get("per"),
            "pbr": cm.get("pbr"),
            "roe_pct": cm.get("roe_pct"),
            "div_yield_pct": eff_dy,
            "ret_1m_pct": None,
            "ret_6m_pct": None,
        }
        disp_name = f"{g['parent_name']} ({best_pv['name']} 우위)" if best_pv else g["parent_name"]
        disp_tkr = best_pv["ticker"] if best_pv else g["parent_ticker"]
        ev = _evaluate_4gurus_quarterly(
            pool_type="배당성장주",
            ticker=disp_tkr,
            name=disp_name,
            market=g.get("market", ""),
            metrics=m,
            extra_ctx={
                "div_score": g.get("final_score", 0.0),
                "has_catalyst": bool(best_pv),
                "reference": f"배당성장 스코어 {g.get('final_score')}점 ({g.get('eval_profile', '')})",
                "detail": ", ".join(g.get("flags") or []),
            },
        )
        div_candidates.append(ev)
    div_candidates.sort(key=lambda x: (x["vote_count"], x["quarterly_score"]), reverse=True)
    dividend_picks = [c for c in div_candidates if not c["avoid_flag"]][:3]

    radar_seen = set()
    radar_candidates = []
    kr_items = (kr_radar.get("weekly") or []) + (kr_radar.get("monthly") or [])
    for it in kr_items:
        tkr = it["ticker"]
        if tkr in radar_seen:
            continue
        radar_seen.add(tkr)
        refs = it.get("references") or []
        ref_str = f"DART {refs[0]['date']} {refs[0]['title']} (doc_id:{refs[0]['doc_id']})" if refs else "DART 공시"
        ev = _evaluate_4gurus_quarterly(
            pool_type="레이다 선별주(KR)",
            ticker=tkr,
            name=it["name"],
            market="KR",
            metrics=it.get("metrics") or {},
            extra_ctx={
                "catalyst_score": float(it.get("score", 0)),
                "has_catalyst": True,
                "reference": ref_str,
                "detail": it.get("rationale", ""),
            },
        )
        radar_candidates.append(ev)

    us_items = (us_radar.get("weekly") or []) + (us_radar.get("monthly") or [])
    for it in us_items:
        tkr = it["ticker"]
        if tkr in radar_seen:
            continue
        radar_seen.add(tkr)
        ev = _evaluate_4gurus_quarterly(
            pool_type="레이다 선별주(US)",
            ticker=tkr,
            name=it["name"],
            market="US",
            metrics=it.get("metrics") or {},
            extra_ctx={
                "catalyst_score": float(it.get("score", 0)),
                "has_catalyst": True,
                "reference": f"SEC/YF {it.get('filed_at', '')} {it.get('form', '')} (doc_id:{it.get('doc_id', 'N/A')})",
                "detail": it.get("rationale", ""),
            },
        )
        radar_candidates.append(ev)

    radar_candidates.sort(key=lambda x: (x["vote_count"], x["quarterly_score"]), reverse=True)
    radar_picks = [c for c in radar_candidates if not c["avoid_flag"]][:3]

    combined = []
    seen_all = set()
    for grp in (dividend_picks, radar_picks, sector_picks):
        for p in grp:
            if p["ticker"] not in seen_all:
                seen_all.add(p["ticker"])
                combined.append(p)
    combined.sort(key=lambda x: (x["vote_count"], x["quarterly_score"]), reverse=True)

    avoid_candidates = [
        c for c in (sector_candidates + div_candidates + radar_candidates)
        if c["avoid_flag"] or c["vote_count"] == 0
    ][:4]

    return {
        "horizon": "3개월 분기 픽 (Quarterly Horizon · 4인 구루 합의 선별)",
        "gurus": ["워렌 버핏", "찰리 멍거", "단융핑", "리루"],
        "by_source": {
            "sector_leader_picks": sector_picks,
            "dividend_growth_picks": dividend_picks,
            "radar_catalyst_picks": radar_picks,
        },
        "final_quarterly_picks": combined[:8],
        "hold_or_avoid_watch": avoid_candidates,
    }

# ==============================================================================
# 6-D. [코어 4종목 & 지정 관찰 4종목] vs [배당성장주·업종별 유망 종목] 교체(갈아끼우기) 진단기
# ==============================================================================
def evaluate_core_watch_replacements(core_watch, div_top10, sector_leaders, guru_quarterly_picks):
    """
    기존 코어 4종목 & 지정 관찰 4종목의 펀더멘털·밸류에이션·공시리스크를 점검하고,
    배당성장주 Top 10 및 업종별 유망 대표주(분기 픽 포함) 중 편입 교체가 유리한 대안을 1:1 매칭한다.
    """
    core_codes = set(CORE_WATCH_UNIVERSE.keys())

    # 1) 배당성장주 유망 교체 후보 풀 (기존 8종목 제외, 우선주 우위 반영)
    div_challengers = []
    for g in (div_top10 or []):
        p_tkr = g.get("parent_ticker", "")
        if p_tkr in core_codes:
            continue
        cm = g.get("common_metrics") or {}
        pvs = g.get("preferred_variants") or []
        best_pv = max(pvs, key=lambda x: x.get("bonus", 0), default=None)
        eff_tkr = best_pv["ticker"] if best_pv else p_tkr
        eff_name = f"{g['parent_name']} ({best_pv['name']})" if best_pv else g["parent_name"]
        eff_dy = best_pv["div_yield_pct"] if (best_pv and best_pv.get("div_yield_pct")) else cm.get("div_yield_pct")
        div_challengers.append({
            "source": "배당성장주 Top 10",
            "ticker": eff_tkr,
            "name": eff_name,
            "market": g.get("market", ""),
            "score": g.get("final_score", 0.0),
            "per": cm.get("per"),
            "pbr": cm.get("pbr"),
            "div_yield_pct": eff_dy,
            "reason": f"배당성장 {g.get('final_score')}점 · 배당률 {eff_dy or 'N/A'}% · PBR {cm.get('pbr') or 'N/A'}x",
        })

    # 2) 업종별 유망 종목 후보 풀 (8개국 30업종 대표주 중 상승추세 최상위 & 구루 분기픽)
    sector_challengers = []
    seen_sec = set(core_codes)
    for p in (guru_quarterly_picks.get("by_source", {}).get("sector_leader_picks") or []):
        tkr = p["ticker"]
        if tkr not in seen_sec:
            seen_sec.add(tkr)
            m = p.get("metrics") or {}
            sector_challengers.append({
                "source": "업종별 유망 대표주(구루 픽)",
                "ticker": tkr,
                "name": p["name"],
                "market": p.get("market", ""),
                "score": p.get("quarterly_score", 0.0),
                "per": m.get("per"),
                "pbr": m.get("pbr"),
                "div_yield_pct": m.get("div_yield_pct"),
                "reason": f"{p.get('reference', '')} · 구루 {p.get('vote_count', 0)}/4 득표",
            })

    by_country = sector_leaders.get("full_leaders_by_country") or {}
    for cc in ("KR", "US", "JP", "TW", "HK", "CN", "VN", "IN"):
        for r in (by_country.get(cc) or []):
            tkr = r["ticker"]
            base_code = tkr.split(".")[0]
            if tkr in seen_sec or base_code in seen_sec:
                continue
            r1m, r6m = r.get("ret_1m_pct"), r.get("ret_6m_pct")
            if r1m is not None and r6m is not None and r1m >= 5.0 and r6m >= 15.0:
                seen_sec.add(tkr)
                sector_challengers.append({
                    "source": f"업종별 유망 대표주({cc}·{r['sector']})",
                    "ticker": tkr,
                    "name": f"{r['name']} ({cc}·{r['sector']})",
                    "market": cc,
                    "score": round(r6m * 0.6 + r1m * 0.4, 1),
                    "per": None,
                    "pbr": None,
                    "div_yield_pct": None,
                    "reason": f"{cc} {r['sector']} 주도주 (1M {r1m:+.1f}% / 6M {r6m:+.1f}%)",
                })
    sector_challengers.sort(key=lambda x: x["score"], reverse=True)

    # 3) 기존 코어 4종목 & 지정 관찰 4종목 진단 및 교체 필요 여부 판정
    swap_recommendations = []
    keep_summary = []
    div_idx = 0
    sec_idx = 0

    for item in (core_watch or []):
        sc = item["ticker"]
        nm = item["name"]
        grp = item["group"]
        pbr = item.get("pbr")
        per = item.get("per")
        dy = item.get("div_yield_pct")
        r6m = item.get("ret_6m_pct")
        has_rf = bool(item.get("has_red_flag"))

        weak_reasons = []
        if has_rf:
            rf_titles = ", ".join(rf["title"] for rf in (item.get("red_flags") or []))
            weak_reasons.append(f"악성 공시(RedFlag: {rf_titles}) 발생")
        if pbr is not None and pbr >= 1.25:
            weak_reasons.append(f"저PBR 안전마진 소진(PBR {pbr}x ≥ 1.25x)")
        if per is not None and per >= 25.0:
            weak_reasons.append(f"고PER 부담(PER {per}x ≥ 25x)")
        if (dy is None or dy < 2.0) and (pbr is None or pbr > 0.85):
            weak_reasons.append(f"배당 매력 열위(배당률 {dy if dy is not None else 'N/A'}% < 2.0%)")
        if r6m is not None and r6m <= -15.0 and (dy is None or dy < 3.0):
            weak_reasons.append(f"중기 추세 이탈(6M {r6m:+.1f}%) 및 배당 방어력 부족")

        # 지정 관찰군은 배당성장 최상위 후보 대비 매력이 현저히 떨어질 때도 교체 검토
        if "관찰" in grp and not weak_reasons and div_idx < len(div_challengers):
            top_div = div_challengers[div_idx]
            top_dy = top_div.get("div_yield_pct") or 0.0
            cur_dy = dy or 0.0
            if top_dy - cur_dy >= 3.0 and (pbr is None or pbr >= 0.70):
                weak_reasons.append(
                    f"관찰군 기회비용 열위(현재 배당 {cur_dy}% vs 배당성장 상위 '{top_div['name']}' {top_dy}%)"
                )

        if weak_reasons:
            chosen_alt = None
            if div_idx < len(div_challengers):
                chosen_alt = div_challengers[div_idx]
                div_idx += 1
            elif sec_idx < len(sector_challengers):
                chosen_alt = sector_challengers[sec_idx]
                sec_idx += 1

            bonus_sec = sector_challengers[sec_idx] if sec_idx < len(sector_challengers) else None
            if bonus_sec and chosen_alt and bonus_sec["ticker"] != chosen_alt["ticker"]:
                sec_idx += 1

            swap_recommendations.append({
                "action": "교체(갈아끼우기) 권고",
                "current_group": grp,
                "out_ticker": sc,
                "out_name": nm,
                "out_metrics": f"현재가 {item.get('price') or 'N/A'} / PER {per or 'N/A'} / PBR {pbr or 'N/A'} / 배당 {dy if dy is not None else 'N/A'}%",
                "weak_reasons": weak_reasons,
                "in_primary": chosen_alt,
                "in_sector_alt": bonus_sec,
            })
        else:
            keep_summary.append({
                "group": grp,
                "ticker": sc,
                "name": nm,
                "status": "유지(Hold)",
                "note": f"PBR {pbr or 'N/A'}x · PER {per or 'N/A'}x · 배당 {dy if dy is not None else 'N/A'}% (핵심 투자논리 유효)",
            })

    return {
        "has_swap_candidates": len(swap_recommendations) > 0,
        "swap_count": len(swap_recommendations),
        "swap_recommendations": swap_recommendations,
        "keep_summary": keep_summary,
        "top_dividend_challengers": div_challengers[:3],
        "top_sector_challengers": sector_challengers[:3],
    }

# ==============================================================================
# 7. Gemini 정예 모델 고속 라우터 + 마지막 커멘트 교체 진단 완결 리포트
# ==============================================================================
def _format_replacement_comment_block(rep_eval):
    """마지막 커멘트에 삽입할 [코어·관찰 8종목 vs 배당성장·업종 유망주 교체 진단] 정량 블록"""
    lines = ["\n#### 🔄 [코어 4종목 & 지정 관찰 4종목 교체(갈아끼우기) 정밀 진단]"]
    swaps = rep_eval.get("swap_recommendations") or []
    if swaps:
        for s in swaps:
            reasons_txt = "; ".join(s.get("weak_reasons") or [])
            p_in = s.get("in_primary")
            s_in = s.get("in_sector_alt")
            p_txt = f"**{p_in['name']}({p_in['ticker']})** [{p_in['source']} — {p_in['reason']}]" if p_in else "배당성장 상위권"
            s_txt = f" / 업종 유망 대안: **{s_in['name']}({s_in['ticker']})** [{s_in['reason']}]" if s_in else ""
            lines.append(
                f"- **교체 권고 [{s['current_group']}] {s['out_name']}({s['out_ticker']})** ({s['out_metrics']}) → "
                f"**편입 대안:** {p_txt}{s_txt} | *사유: {reasons_txt}*"
            )
    else:
        top_d = (rep_eval.get("top_dividend_challengers") or [{}])[0]
        top_s = (rep_eval.get("top_sector_challengers") or [{}])[0]
        d_note = f"{top_d.get('name')}({top_d.get('ticker')}, {top_d.get('reason')})" if top_d.get("ticker") else "N/A"
        s_note = f"{top_s.get('name')}({top_s.get('ticker')}, {top_s.get('reason')})" if top_s.get("ticker") else "N/A"
        lines.append(
            f"- **전원 유지(교체 불필요):** 코어 4종목 및 지정 관찰 4종목 모두 Red Flag가 없고 저PBR·배당 방어력이 유효하여 현 시점 강제 교체 대상은 없습니다. "
            f"(단, 신규 잉여현금 투입 시 우선 편입 후보는 배당성장주 **{d_note}** 및 업종 유망주 **{s_note}**입니다.)"
        )
    return "\n".join(lines)

def build_deterministic_fallback_report(payload, err_reason):
    """Gemini 서버 일시 과부하(503) 시에도 모든 핵심 데이터·레이다·분기픽·교체진단을 누락 없이 발송하는 원장 리포트"""
    lines = [
        "> ⚠️ **안내:** Gemini API 서버 일시적 수요 폭증(`503 UNAVAILABLE`)으로 실시간 수집 원장 기반 정량 감사 브리핑으로 자동 생성되었습니다.\n",
        "### 1. [🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]",
    ]
    cw = payload.get("core_and_watch_8") or []
    today_hits = []
    for item in cw:
        for d in (item.get("today_disclosures") or []):
            today_hits.append(f"- **{item['name']}({item['ticker']})**: `{d['date']}` {d['title']} (`doc_id: {d['doc_id']}`)")
        for rf in (item.get("red_flags") or []):
            today_hits.append(f"- 🚨 **[RedFlag] {item['name']}({item['ticker']})**: `{rf['date']}` {rf['title']} (`doc_id: {rf['doc_id']}`)")
    if today_hits:
        lines.extend(today_hits)
    else:
        lines.append(f"- 기존 유니버스 내 금일(`{TODAY_STR}`) 신규 공시 및 악성 Red Flag 없음")

    lines.append("\n### 2. [코어 4종목 & 지정 관찰 4종목 정밀 점검표]")
    lines.append("| 종목명(티커) | 역할 | 비중(목표밴드) | 현재가 | PER | PBR | 배당률 | 최신공시(doc_id) |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for it in cw:
        ld = it.get("latest_disclosure") or {}
        ld_str = f"{ld.get('date','')} {ld.get('title','')} (`{ld.get('doc_id','')}`)" if ld else "N/A"
        lines.append(
            f"| {it['name']}({it['ticker']}) | {it['group']} | {it['weight_band']} | "
            f"{it.get('price') or 'N/A'} | {it.get('per') or 'N/A'} | {it.get('pbr') or 'N/A'} | "
            f"{it.get('div_yield_pct') if it.get('div_yield_pct') is not None else 'N/A'}% | {ld_str} |"
        )

    lines.append("\n### 3. [글로벌 10개 권역 ETF & 8개국 30개 업종 시총 대표주 추세 요약]")
    lines.append("| 권역 | 티커 | 현재가 | 1D(%) | 1M(%) | 6M(%) | PER | 배당률(%) |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for e in (payload.get("region_etfs_10") or []):
        lines.append(
            f"| {e['region']} | {e['ticker']} | {e.get('price') or 'N/A'} | "
            f"{e.get('chg_1d_pct') if e.get('chg_1d_pct') is not None else 'N/A'} | "
            f"{e.get('ret_1m_pct') if e.get('ret_1m_pct') is not None else 'N/A'} | "
            f"{e.get('ret_6m_pct') if e.get('ret_6m_pct') is not None else 'N/A'} | "
            f"{e.get('per') or 'N/A'} | {e.get('div_yield_pct') if e.get('div_yield_pct') is not None else 'N/A'} |"
        )

    lines.append("\n### 4. [배당성장주 Top 10 & 한·미 공시·특수상황 레이더]")
    for idx, d in enumerate((payload.get("dividend_top10") or []), 1):
        cm = d.get("common_metrics") or {}
        lines.append(
            f"- **{idx}위. {d['parent_name']}({d['parent_ticker']})** [{d['market']}] — 최종 **{d['final_score']}점** "
            f"(PER {cm.get('per') or 'N/A'} / PBR {cm.get('pbr') or 'N/A'} / 배당률 {cm.get('div_yield_pct') or 'N/A'}%)"
        )

    radar = payload.get("new_radar") or {}
    kr_r = radar.get("kr") or {}
    us_r = radar.get("us") or {}
    lines.append("\n#### [한국 DART & 미국 레이더 주요 포착]")
    for grp_name, items in [("KR 일간", kr_r.get("daily")), ("KR 주간", kr_r.get("weekly")), ("US 일간", us_r.get("daily")), ("US 월간", us_r.get("monthly"))]:
        for it in (items or [])[:3]:
            lines.append(f"- **[{grp_name}] {it['name']}({it['ticker']})**: {it.get('rationale', '')}")

    qp = payload.get("guru_quarterly_picks") or {}
    lines.append("\n### 5. [🏛️ AI 버크셔 4인 구루(버핏·멍거·단융핑·리루)의 3개월 분기 픽]")
    lines.append("| 선별 원천 | 종목명(티커) | 찬성 구루 (득표) | 분기점수 | 핵심 지표 | 근거 레퍼런스 |")
    lines.append("|---|---|---|---|---|---|")
    for p in (qp.get("final_quarterly_picks") or []):
        m = p.get("metrics") or {}
        m_str = f"PER {m.get('per') or 'N/A'} / PBR {m.get('pbr') or 'N/A'} / 배당 {m.get('div_yield_pct') or 'N/A'}% / 6M {m.get('ret_6m_pct') if m.get('ret_6m_pct') is not None else 'N/A'}%"
        g_str = f"{', '.join(p.get('guru_votes') or [])} ({p.get('vote_count',0)}/4)"
        lines.append(f"| {p['pool']} | {p['name']}({p['ticker']}) | {g_str} | {p['quarterly_score']}점 | {m_str} | {p.get('reference','N/A')} |")

    rep_eval = payload.get("core_watch_replacement_eval") or {}
    lines.append(_format_replacement_comment_block(rep_eval))
    lines.append(f"\n**[깐깐한 김이사 & 4인 구루 감사 총평]** 정량 원장 기준 리밸런싱·배당성장·공시 촉매·구루 분기픽 및 코어·관찰 8종목 교체(갈아끼우기) 대조 점검이 완료되었습니다. (`사유: {str(err_reason)[:100]}`)")
    return "\n".join(lines)

def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)
    active_models = [
        "gemini-3.8-flash",
        "gemini-3.7-flash",
        "gemini-3.6-flash",
        "gemini-3.5-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.1-flash-lite",
    ]
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[엄격한 작성 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·수익률(%) 기준으로만 작성하라.
2. 원장에 없는 수치는 절대 추정하지 말고 'N/A'로 표기하라.
3. 섹션 1(기존 유니버스 내부 특이사항)과 섹션 4(미편입 신규 레이더) 종목이 서로 중복되지 않도록 역할을 엄격히 분리하라.
4. 모든 신규 레이더 종목(한국 DART 및 미국 SEC/YF)과 구루 3개월 분기 픽은 반드시 **도출 근거**와 **공시/데이터 레퍼런스(`doc_id`, 접수/제출일자, 공시명/서식명)**를 빠짐없이 명시하라.

[기준 시각 및 회차]: {NOW_KST} ({RUN_SESSION_LABEL})
[실시간 정제 원장]:
{json.dumps(payload, ensure_ascii=False, indent=2)}

아래 5개 섹션 구조로 군더더기 없이 정밀하고 체계적인 감사 브리핑을 작성하라:

1. **[🚨 오늘의 핵심 공시 & Red Flag 긴급 점검]**
  - 코어 4종목·지정 관찰 4종목·배당성장 유니버스 내부에서 발생한 금일(`{TODAY_STR}`) 공시 및 `RedFlag`만 간결히 요약. (없으면 "기존 유니버스 내 금일 신규 공시 및 악성 Red Flag 없음" 명시)

2. **[코어 4종목 & 지정 관찰 4종목 정밀 점검표]**
  - 종목명(티커), 역할, 현재 비중(목표 밴드), 현재가·PER·PBR·배당률, 최신 공시(`doc_id` 및 일자), 실행 의견(유지/비중확대/관망/교체검토)을 마크다운 표로 정리.

3. **[글로벌 10개 권역 ETF & 8개국 30개 업종 시총 대표주 추세 분석]**
  - **(3-1) 10개 권역 대표 ETF 매크로 비교표**: EWY, SPY, EWJ, MCHI, EWT, EWH, VNM, INDA, ILF, ASEA의 현재가·1D/1M/6M 수익률·PER·배당률 비교.
  - **(3-2) 8개 핵심국(KR, US, CN, JP, TW, HK, VN, IN) 업종 추세 요약표**: 국가별 30개 업종 대표주 중 1M 상승 업종 수, 평균 1M/6M 수익률, 강세 Top 3 업종(종목·수익률) 및 약세 Bottom 3 업종 요약.
  - **(3-3) 30개 글로벌 업종별 대표기업 매트릭스 (전체 30개 업종 누락 금지)**:
     반도체부터 인프라·리츠까지 30개 업종 전체를 마크다운 표로 정리하라. 컬럼: `업종 | 글로벌 평균(1M/6M) | 최강세 국가·대표주 | 한국 대표주(1M) | 미국 대표주(1M) | 주요 아시아(중·일·대·홍·베·인) 대표주 동향` 및 한국 저PBR 가치주 대비 업종별 시사점 코멘트.

4. **[배당성장주 정예 Top 10 & 한·미 공시·특수상황 레이더 신규 종목발굴]**
  - **(4-1) 배당성장주 통합 스코어 상위 10개 그룹 표**: 시장/프로파일, 보통주·우선주 배당률 및 스프레드, 가산점, 최종점수, 특이사항.
  - **(4-2) 미편입 신규 레이더 (일간 · 주간 · 월간 단위 및 근거/레퍼런스 명시)**:
    - **한국 DART 신규 레이더 — 일간(Daily) Top 5 / 주간(Weekly) Top 5 / 월간(Monthly) Top 5**를 각각 구분하여 제시하고, 각 종목마다 `현재가 / PER / PBR / 배당률`, **`[도출 근거]`(점수 산정 사유)**, **`[공시 레퍼런스]`(일자 · 공시명 · doc_id)**를 명확히 기록하라.
    - **미국 SEC/특수상황 레이더 신규 종목발굴 — 일간(48h) Top 5 / 주간(7일) Top 5 / 월간(30일) Top 5**를 구분하여 제시하라. 각 종목마다 `티커 · 기업명(섹터) · 현재가 / PER / PBR / ROE / 배당률`, **`[도출 근거]`**, **`[공시/데이터 레퍼런스]`(일자 · Form · doc_id)** 및 AI 버크셔 관점의 1줄 핵심 체크포인트를 명확히 기록하라.

5. **[🏛️ AI 버크셔 4인 구루(워렌 버핏·찰리 멍거·단융핑·리루)의 3개월 분기 픽 (Quarterly Picks)]**
  - 원장의 `guru_quarterly_picks` 데이터를 근거로, **① 업종대표주 · ② 배당성장주 · ③ 레이다 선별주(한·미)** 3대 원천에서 선별된 **향후 3개월 분기 보유 추천 픽**을 정리하라.
  - **(5-1) 3대 원천별(업종대표주 / 배당성장주 / 레이다 선별주) 분기 선별 요약**
  - **(5-2) 구루 4인 통합 3개월 분기 픽 최종 선정표**: `원천 구분 | 종목명(티커) | 찬성 구루(득표수) | 핵심 지표(PER/PBR/ROE/배당/추세) | 3개월 분기 투자 논리 및 레퍼런스(doc_id)`를 마크다운 표로 정리하라.
  - **(5-3) [깐깐한 김이사 & 4인 구루 최종 감사 총평 및 코어·관찰 8종목 교체(갈아끼우기) 권고]**:
    - 원장의 `core_watch_replacement_eval` 데이터를 반드시 대조하여, **[코어 4종목 & 지정 관찰 4종목] 중 이번 배당성장주 Top 10 및 업종별 유망 종목으로 갈아끼워야(교체해야) 할 종목이 있는지** 판정하라.
    - 교체 권고 대상(`swap_recommendations`)이 있으면 **`기존 종목(티커·현재 지표) → 교체 편입 추천 종목(티커·배당성장/업종 유망 근거)`** 및 교체 사유(Red Flag, 밸류 매력 소진, 배당/모멘텀 열위 등)를 명확히 제시하고, 교체 대상이 없으면 전원 유지 사유와 신규 자금 최우선 편입 후보를 제시하며 4~5문장으로 최종 마무리하라.
"""
    last_err = None
    candidates = list(active_models)

    for r_idx in (1, 2):
        if not candidates:
            break
        next_candidates = []
        for m_name in candidates:
            try:
                resp = client.models.generate_content(
                    model=m_name,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.1)
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (Round {r_idx} · 사용 모델: {m_name})")
                    return resp.text
            except Exception as e:
                last_err = e
                err_str = str(e)
                print(f"⚠️ [Round {r_idx}] {m_name}: {err_str[:140]}")
                if any(code in err_str for code in ("404", "NOT_FOUND", "429", "RESOURCE_EXHAUSTED")):
                    continue
                next_candidates.append(m_name)
                time.sleep(1.5)
        candidates = next_candidates

    print(f"⚠️ Gemini 서버 일시 과부하(503) -> 정량 원장 대체 리포트로 즉시 전환 ({last_err})")
    return build_deterministic_fallback_report(payload, last_err)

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

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; color: #1f2937; line-height: 1.6; max-width: 980px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []

    def _inline_fmt(s):
        esc = html.escape(s)
        esc = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", esc)
        esc = re.sub(r"`(.+?)`", r'<code style="background:#f3f4f6;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>', esc)
        return esc

    def _flush_table():
        nonlocal in_table, table_rows
        if not table_rows:
            in_table = False
            return
        html_parts.append('<table style="border-collapse: collapse; width: 100%; margin: 12px 0; font-size: 12.5px;">')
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
            html_parts.append('<hr style="border:none;border-top:1px solid #e2e8f0;margin:16px 0;">')
        elif stripped.startswith("# "):
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #0f172a;padding-bottom:6px;margin-top:18px;">{_inline_fmt(stripped[2:])}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[3:])}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;margin-bottom:8px;">{_inline_fmt(stripped[4:])}</h3>')
        elif stripped.startswith("#### "):
            html_parts.append(f'<h4 style="color:#334155;margin-top:14px;margin-bottom:6px;">{_inline_fmt(stripped[5:])}</h4>')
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
# 8. 메인 실행 파이프라인
# ==============================================================================
def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/6] 코어·관찰 8종목 및 10개 권역 대표 ETF 수집 중 ({NOW_KST} | {RUN_SESSION_LABEL})...")
    code_to_corp = get_corp_map()
    sec_cik_map = get_sec_cik_map()
    core_watch = collect_core_and_watch(code_to_corp)
    region_etfs = collect_region_etfs()

    print("⏳ [2/6] 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) 30개 업종 시총 대표 240종목 추세 수집 중...")
    sector_leaders = collect_country_sector_leaders()

    watchlist, schema_ver = load_dividend_watchlist()
    print(f"⏳ [3/6] 배당성장주 유니버스 v{schema_ver} ({len(watchlist)}개 티커) 스코어링 중...")
    div_top10, total_tickers, total_groups = build_dividend_top10(watchlist, code_to_corp)

    print("⏳ [4/6] 미편입 한·미 신규 특이공시 레이더(DART + SEC/특수상황 종목발굴) 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it["market"] == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"
    }
    excluded_us = (
        {it["ticker"].upper() for it in watchlist if it["market"] != "KR"}
        | {etf["ticker"].upper() for etf in REGION_ETFS}
        | {tkr.upper() for _, tkr, _ in COUNTRY_SECTOR_LEADERS.get("US", [])}
    )
    kr_radar = scan_kr_new_radar(excluded_kr)
    us_radar = scan_us_new_radar(excluded_us, sec_cik_map)

    print("⏳ [5/6] AI 버크셔 4인 구루 3개월 분기 픽 & 코어·관찰 8종목 교체(갈아끼우기) 진단 중...")
    guru_quarterly_picks = select_guru_quarterly_picks(sector_leaders, div_top10, kr_radar, us_radar)
    core_watch_replacement_eval = evaluate_core_watch_replacements(
        core_watch, div_top10, sector_leaders, guru_quarterly_picks
    )

    sector_leaders_for_ai = {
        "meta": sector_leaders["meta"],
        "country_summaries": sector_leaders["country_summaries"],
        "sector_matrix_30": sector_leaders["sector_matrix_30"],
    }

    payload_for_ai = {
        "run_session": RUN_SESSION_LABEL,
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
        "guru_quarterly_picks": guru_quarterly_picks,
        "core_watch_replacement_eval": core_watch_replacement_eval,
    }

    full_ledger_backup = dict(payload_for_ai)
    full_ledger_backup["country_sector_leaders_240_full"] = sector_leaders["full_leaders_by_country"]

    print("🧠 [6/6] AI 버크셔 & 깐깐한 김이사 정밀 감사 리포트 생성 및 발송...")
    report_body = generate_ai_report(payload_for_ai)
    final_report = (
        f"# 📊 [AI 버크셔 정기 감사 브리핑] 코어·관찰 8종목 · 10개 권역 ETF · 8개국 30업종 대표주 · 배당성장 Top 10 · SEC 레이더 · 구루 3개월 분기 픽\n"
        f"- **갱신 시각:** {NOW_KST} (`{RUN_SESSION_LABEL}`)\n\n" + report_body
    )

    save_local_artifacts(final_report, full_ledger_backup)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(
        f"[AI 버크셔 정밀감사] {NOW_DT.strftime('%m/%d %H:%M')} ({RUN_SESSION_LABEL}) 포트폴리오·30업종·구루분기픽",
        final_report,
    )
    print("\n" + "=" * 60 + "\n" + final_report)

if __name__ == "__main__":
    main()
