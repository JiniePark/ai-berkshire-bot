import os
import io
import re
import json
import time
import math
import zipfile
import smtplib
import threading
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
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

# ==============================================================================
# 2. API 엔드포인트 및 시간/회차 설정 (복사·붙여넣기 줄바꿈 방지 분리 표기)
# ==============================================================================
DART_API_BASE       = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE      = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE        = "https://" + "m.stock.naver.com/api/stock"

SEC_BROWSE_ATOM     = "https://" + "www.sec.gov/cgi-bin/browse-edgar"
SEC_DAILY_IDX_BASE  = "https://" + "www.sec.gov/Archives/edgar/daily-index"
SEC_ARCHIVES_BASE   = "https://" + "www.sec.gov/Archives"
SEC_COMPANY_TICKERS = "https://" + "www.sec.gov/files/company_tickers.json"

US_NEWS_RSS_FEEDS = [
    ("GlobeNewswire-Dividends", "https://" + "www.globenewswire.com/RssFeed/subjectcode/13-Dividends/feedTitle/GlobeNewswire%20-%20Dividends"),
    ("GlobeNewswire-MA",        "https://" + "www.globenewswire.com/RssFeed/subjectcode/27-Mergers%20and%20Acquisitions/feedTitle/GlobeNewswire%20-%20Mergers%20and%20Acquisitions"),
    ("GlobeNewswire-CorpAct",   "https://" + "www.globenewswire.com/RssFeed/subjectcode/12-Corporate%20Actions/feedTitle/GlobeNewswire%20-%20Corporate%20Actions"),
    ("PRNewswire-Fin",          "https://" + "www.prnewswire.com/rss/financial-services-latest-news/financial-services-latest-news-list.rss"),
]

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/3.2 (pakjuny@naver.com)"}

KST        = timezone(timedelta(hours=9))
NOW_DT     = datetime.now(KST)
NOW_KST    = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR  = NOW_DT.strftime("%Y%m%d")
D7_STR     = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR    = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR    = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_DASH    = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")

CACHE_DIR  = ".cache_berkshire"
os.makedirs(CACHE_DIR, exist_ok=True)


def get_session_label(dt_kst):
    """하루 4회(6시간 간격: 07:30, 13:30, 19:30, 01:30 KST) 실행 회차 라벨"""
    h = dt_kst.hour
    if 5 <= h < 11:
        return "1회차 (07:30 KST · 亞장전/미장마감 브리핑)"
    elif 11 <= h < 17:
        return "2회차 (13:30 KST · 亞장중/수급점검 브리핑)"
    elif 17 <= h < 23:
        return "3회차 (19:30 KST · 韓장마감공시/미장프리마켓 브리핑)"
    else:
        return "4회차 (01:30 KST · 미장본장/SEC공시 브리핑)"


SESSION_LABEL = get_session_label(NOW_DT)

# ==============================================================================
# 3. 마스터 유니버스 정의 (코어·관찰 8종 + 10권역 ETF + 8개국 30업종 240종)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    # [코어 보유 4종목: 합계 100.0%]
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유",  "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},
    # [지정 관찰 4종목: 목표 밴드 각 0~5%]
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

# 8개 핵심국(KR, US, CN, JP, TW, HK, VN, IN) x 30개 업종별 시가총액 대표 1종목 (총 240종목)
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
        ("제약·CDMO", "DRREDDY.NS", "Dr. Reddy's Labs"), ("IT하드웨어·전자", "DIXON.NS", "Dixon Technologies"),
        ("게임", "NAZARA.NS", "Nazara Technologies"), ("항공·여행", "INDIGO.NS", "InterGlobe Aviation"),
        ("섬유·의류", "PAGEIND.NS", "Page Industries"), ("제지·포장", "JKPAPER.NS", "JK Paper"),
        ("가전·디스플레이", "HAVELLS.NS", "Havells India"), ("인프라·리츠", "DLF.NS", "DLF Ltd"),
    ],
}

POSITIVE_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지실질심사", "관리종목", "횡령", "배임", "자기주식처분", "회생", "파산")

# 내장 폴백 배당성장주 리스트 (dividend_growth_watchlist.json 미존재 시 자동 작동)
DEFAULT_DIVIDEND_WATCHLIST = [
    # 중국(홍콩상장 6종)
    {"ticker": "0762.HK", "yf_ticker": "0762.HK", "name": "China Unicom", "market": "CN", "sector": "통신", "parent_ticker": "0762.HK", "parent_name": "China Unicom", "is_preferred": False},
    {"ticker": "1044.HK", "yf_ticker": "1044.HK", "name": "HengAn International", "market": "CN", "sector": "필수소비", "parent_ticker": "1044.HK", "parent_name": "HengAn International", "is_preferred": False},
    {"ticker": "1919.HK", "yf_ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운·물류", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False},
    {"ticker": "0857.HK", "yf_ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "에너지", "parent_ticker": "0857.HK", "parent_name": "PetroChina", "is_preferred": False},
    {"ticker": "0135.HK", "yf_ticker": "0135.HK", "name": "Kunlun Energy", "market": "CN", "sector": "에너지", "parent_ticker": "0135.HK", "parent_name": "Kunlun Energy", "is_preferred": False},
    {"ticker": "3988.HK", "yf_ticker": "3988.HK", "name": "Bank of China", "market": "CN", "sector": "금융", "parent_ticker": "3988.HK", "parent_name": "Bank of China", "is_preferred": False},
    # 미국(18종)
    {"ticker": "GIS",  "yf_ticker": "GIS",  "name": "General Mills", "market": "US", "sector": "필수소비", "parent_ticker": "GIS", "parent_name": "General Mills", "is_preferred": False},
    {"ticker": "KHC",  "yf_ticker": "KHC",  "name": "Kraft Heinz", "market": "US", "sector": "필수소비", "parent_ticker": "KHC", "parent_name": "Kraft Heinz", "is_preferred": False},
    {"ticker": "VZ",   "yf_ticker": "VZ",   "name": "Verizon", "market": "US", "sector": "통신", "parent_ticker": "VZ", "parent_name": "Verizon", "is_preferred": False},
    {"ticker": "UPS",  "yf_ticker": "UPS",  "name": "UPS", "market": "US", "sector": "물류", "parent_ticker": "UPS", "parent_name": "UPS", "is_preferred": False},
    {"ticker": "EIX",  "yf_ticker": "EIX",  "name": "Edison International", "market": "US", "sector": "전력", "parent_ticker": "EIX", "parent_name": "Edison International", "is_preferred": False},
    {"ticker": "PFE",  "yf_ticker": "PFE",  "name": "Pfizer", "market": "US", "sector": "제약바이오", "parent_ticker": "PFE", "parent_name": "Pfizer", "is_preferred": False},
    {"ticker": "MO",   "yf_ticker": "MO",   "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
    {"ticker": "AMCR", "yf_ticker": "AMCR", "name": "Amcor", "market": "US", "sector": "포장", "parent_ticker": "AMCR", "parent_name": "Amcor", "is_preferred": False},
    {"ticker": "CLX",  "yf_ticker": "CLX",  "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
    {"ticker": "KMB",  "yf_ticker": "KMB",  "name": "Kimberly-Clark", "market": "US", "sector": "필수소비", "parent_ticker": "KMB", "parent_name": "Kimberly-Clark", "is_preferred": False},
    {"ticker": "PRU",  "yf_ticker": "PRU",  "name": "Prudential Financial", "market": "US", "sector": "금융", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False},
    {"ticker": "PEP",  "yf_ticker": "PEP",  "name": "PepsiCo", "market": "US", "sector": "필수소비", "parent_ticker": "PEP", "parent_name": "PepsiCo", "is_preferred": False},
    {"ticker": "HON",  "yf_ticker": "HON",  "name": "Honeywell", "market": "US", "sector": "산업재", "parent_ticker": "HON", "parent_name": "Honeywell", "is_preferred": False},
    {"ticker": "NKE",  "yf_ticker": "NKE",  "name": "Nike", "market": "US", "sector": "소비재", "parent_ticker": "NKE", "parent_name": "Nike", "is_preferred": False},
    {"ticker": "HPQ",  "yf_ticker": "HPQ",  "name": "HP Inc.", "market": "US", "sector": "IT하드웨어", "parent_ticker": "HPQ", "parent_name": "HP Inc.", "is_preferred": False},
    {"ticker": "PAYX", "yf_ticker": "PAYX", "name": "Paychex", "market": "US", "sector": "비즈니스서비스", "parent_ticker": "PAYX", "parent_name": "Paychex", "is_preferred": False},
    {"ticker": "BMY",  "yf_ticker": "BMY",  "name": "Bristol-Myers Squibb", "market": "US", "sector": "제약바이오", "parent_ticker": "BMY", "parent_name": "Bristol-Myers Squibb", "is_preferred": False},
    {"ticker": "BBY",  "yf_ticker": "BBY",  "name": "Best Buy", "market": "US", "sector": "소매유통", "parent_ticker": "BBY", "parent_name": "Best Buy", "is_preferred": False},
    # 한국 대표 샘플 (실제 운영 시 dividend_growth_watchlist.json의 57종목 자동 로드)
    {"ticker": "005380", "yf_ticker": "005380.KS", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
    {"ticker": "005385", "yf_ticker": "005385.KS", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "005387", "yf_ticker": "005387.KS", "name": "현대차2우B", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "005389", "yf_ticker": "005389.KS", "name": "현대차3우B", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "120110", "yf_ticker": "120110.KS", "name": "코오롱인더", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False},
    {"ticker": "120115", "yf_ticker": "120115.KS", "name": "코오롱인더우", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True},
    {"ticker": "097950", "yf_ticker": "097950.KS", "name": "CJ제일제당", "market": "KR", "sector": "음식료", "parent_ticker": "097950", "parent_name": "CJ제일제당", "is_preferred": False},
    {"ticker": "097955", "yf_ticker": "097955.KS", "name": "CJ제일제당우", "market": "KR", "sector": "음식료", "parent_ticker": "097950", "parent_name": "CJ제일제당", "is_preferred": True},
    {"ticker": "001680", "yf_ticker": "001680.KS", "name": "대상", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": False},
    {"ticker": "001685", "yf_ticker": "001685.KS", "name": "대상우", "market": "KR", "sector": "음식료", "parent_ticker": "001680", "parent_name": "대상", "is_preferred": True},
]

# ==============================================================================
# 4. 공통 유틸리티 및 스레드 안전 HTTP 세션 / 일일 캐시 로더
# ==============================================================================
_thread_local = threading.local()


def get_session():
    if not hasattr(_thread_local, "session"):
        s = requests.Session()
        s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; GlobalBerkshireBot/3.2)"})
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


def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        with open(filepath, "r", encoding="utf-8") as f:
            data = json.load(f)
        if isinstance(data, dict):
            ver = str(data.get("schema_version") or data.get("version") or "2.0")
            items = data.get("stocks") or data.get("watchlist") or []
            if items:
                return items, ver
        if isinstance(data, list) and data:
            return data, "1.0"
    return DEFAULT_DIVIDEND_WATCHLIST, "fallback-1.0"


def get_corp_map():
    """OpenDART 기업 고유번호 XML 일일 로컬 캐시 로드"""
    cache_file = os.path.join(CACHE_DIR, f"dart_corp_map_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    code_to_corp = {}
    if not DART_API_KEY:
        return code_to_corp
    try:
        sess = get_session()
        r = sess.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=30)
        with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
            xml_bytes = zf.read(zf.namelist()[0])
        root = ET.fromstring(xml_bytes)
        for item in root.findall(".//list"):
            sc = (item.findtext("stock_code") or "").strip()
            cc = (item.findtext("corp_code") or "").strip()
            if len(sc) == 6 and cc:
                code_to_corp[sc] = cc
        if code_to_corp:
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(code_to_corp, f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ [OpenDART 기업코드 로드 경고]: {e}")
    return code_to_corp


def get_sec_cik_map():
    """SEC 공식 company_tickers.json 일일 로컬 캐시 로드 (CIK ↔ 티커·기업명 양방향 매핑)"""
    cache_file = os.path.join(CACHE_DIR, f"sec_cik_map_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    cik_map = {"by_cik": {}, "by_name": {}, "by_ticker": {}}
    try:
        sess = get_session()
        r = sess.get(SEC_COMPANY_TICKERS, headers=SEC_HEADERS, timeout=20)
        if r.status_code == 200:
            raw = r.json()
            for _, item in raw.items():
                cik_10 = str(item.get("cik_str", "")).strip().zfill(10)
                tkr = str(item.get("ticker", "")).strip().upper()
                title = str(item.get("title", "")).strip()
                if not cik_10 or not tkr:
                    continue
                cik_map["by_cik"][cik_10] = {"ticker": tkr, "name": title}
                cik_map["by_ticker"][tkr] = {"cik": cik_10, "name": title}
                norm_name = re.sub(r"[^A-Z0-9 ]", "", title.upper()).strip()
                if norm_name:
                    cik_map["by_name"][norm_name] = {"ticker": tkr, "cik": cik_10, "name": title}
            if cik_map["by_cik"]:
                with open(cache_file, "w", encoding="utf-8") as f:
                    json.dump(cik_map, f, ensure_ascii=False)
    except Exception as e:
        print(f"⚠️ [SEC CIK 매핑 로드 경고]: {e}")
    return cik_map


# ==============================================================================
# 5. 시세·재무·공시 수집기 (Naver Mobile + yfinance + OpenDART)
# ==============================================================================
def fetch_kr_realtime(stock_code):
    """네이버 모바일 증권 API로 국내 종목 실시간 시세·PER·PBR·배당률 조회"""
    res = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    sess = get_session()
    try:
        r1 = sess.get(f"{NAVER_M_BASE}/{stock_code}/basic", timeout=8).json()
        res["price"] = parse_num(r1.get("closePrice"))
        res["chg_pct"] = parse_num(r1.get("fluctuationsRatio"))
    except Exception:
        pass
    try:
        r2 = sess.get(f"{NAVER_M_BASE}/{stock_code}/integration", timeout=8).json()
        for item in (r2.get("totalInfos") or []):
            code = item.get("code")
            val = parse_num(item.get("value"))
            if code == "per" and val is not None:
                res["per"] = val
            elif code == "pbr" and val is not None:
                res["pbr"] = val
            elif code == "dividendYieldRatio" and val is not None:
                res["div_yield"] = val
    except Exception:
        pass
    return res


def fetch_yf_metrics(yf_ticker, is_etf=False):
    """yfinance 시세·추세(1D/1M/6M)·밸류에이션(PER/FwdPER/PBR/ROE/배당률/시총) 조회"""
    out = {
        "price": None, "chg_1d_pct": None, "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None,
        "div_yield_pct": None, "market_cap": None, "fcf": None,
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="6mo", auto_adjust=False)
        if hist is not None and not hist.empty and "Close" in hist.columns:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                cur = float(closes.iloc[-1])
                out["price"] = safe_round(cur, 2)
                if len(closes) >= 2 and closes.iloc[-2] > 0:
                    out["chg_1d_pct"] = safe_round((cur / float(closes.iloc[-2]) - 1.0) * 100.0, 2)
                if len(closes) >= 22 and closes.iloc[-22] > 0:
                    out["ret_1m_pct"] = safe_round((cur / float(closes.iloc[-22]) - 1.0) * 100.0, 2)
                if len(closes) >= 2 and closes.iloc[0] > 0:
                    out["ret_6m_pct"] = safe_round((cur / float(closes.iloc[0]) - 1.0) * 100.0, 2)

        info = tk.info or {}
        if out["price"] is None:
            out["price"] = safe_round(info.get("currentPrice") or info.get("regularMarketPrice") or info.get("previousClose"), 2)
        out["per"] = safe_round(info.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(info.get("forwardPE"), 2)
        out["pbr"] = safe_round(info.get("priceToBook"), 2)
        out["market_cap"] = info.get("marketCap")
        out["fcf"] = info.get("freeCashflow")

        roe = info.get("returnOnEquity")
        if roe is not None:
            out["roe_pct"] = safe_round(float(roe) * 100.0, 1)

        dy = info.get("dividendYield") or info.get("trailingAnnualDividendYield")
        if dy is not None:
            dy_val = float(dy)
            out["div_yield_pct"] = safe_round(dy_val * 100.0 if dy_val < 0.35 else dy_val, 2)
    except Exception:
        pass
    return out


def fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=15):
    """OpenDART 특정 기업 공시 목록 조회 및 긍정 트리거 / Red Flag 태깅"""
    if not corp_code or not DART_API_KEY:
        return []
    items = []
    sess = get_session()
    try:
        dl = sess.get(f"{DART_API_BASE}/list.json", params={
            "crtfc_key": DART_API_KEY,
            "corp_code": corp_code,
            "bgn_de": bgn_de,
            "end_de": TODAY_STR,
            "page_count": page_count,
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
                    "url": f"{DART_VIEW_BASE}{rno}" if rno else "",
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                })
    except Exception:
        pass
    return items


# ==============================================================================
# 6. 5대 분석 파이프라인 (코어·관찰 / 10권역 ETF / 8개국 30업종 / 배당 Top10 / 한·미 레이더)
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
    """8개국(KR, US, CN, JP, TW, HK, VN, IN) x 30개 업종 시가총액 대표 1종목(총 240종목) 수집 및 추세 요약"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _fetch_leader(task):
        country, sector, yf_tkr, name = task
        m = fetch_yf_metrics(yf_tkr)
        return {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "per": m["per"],
            "fwd_per": m["fwd_per"],
            "pbr": m["pbr"],
            "roe_pct": m["roe_pct"],
            "div_yield_pct": m["div_yield_pct"],
        }

    results = []
    with ThreadPoolExecutor(max_workers=12) as ex:
        for item in ex.map(_fetch_leader, tasks):
            results.append(item)

    by_country = {}
    by_sector = {}
    for r in results:
        by_country.setdefault(r["country"], []).append(r)
        by_sector.setdefault(r["sector"], []).append(r)

    country_summaries = {}
    for c, items in by_country.items():
        valid_1d = [x["chg_1d_pct"] for x in items if x["chg_1d_pct"] is not None]
        valid_1m = [x["ret_1m_pct"] for x in items if x["ret_1m_pct"] is not None]
        valid_6m = [x["ret_6m_pct"] for x in items if x["ret_6m_pct"] is not None]
        sorted_1m = sorted([x for x in items if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        country_summaries[c] = {
            "covered_count": len(valid_1m),
            "avg_1d_pct": safe_round(sum(valid_1d) / len(valid_1d), 2) if valid_1d else None,
            "avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "avg_6m_pct": safe_round(sum(valid_6m) / len(valid_6m), 2) if valid_6m else None,
            "top3_1m": [{"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m_pct": x["ret_1m_pct"], "pbr": x["pbr"]} for x in sorted_1m[:3]],
            "bottom3_1m": [{"sector": x["sector"], "name": x["name"], "ticker": x["ticker"], "ret_1m_pct": x["ret_1m_pct"], "pbr": x["pbr"]} for x in sorted_1m[-3:]],
        }

    sector_matrix_30 = []
    for sec, items in by_sector.items():
        valid_1m = [x["ret_1m_pct"] for x in items if x["ret_1m_pct"] is not None]
        valid_pbr = [x["pbr"] for x in items if x["pbr"] is not None and x["pbr"] > 0]
        sorted_sec = sorted([x for x in items if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        sector_matrix_30.append({
            "sector": sec,
            "global_avg_1m_pct": safe_round(sum(valid_1m) / len(valid_1m), 2) if valid_1m else None,
            "median_pbr": safe_round(sorted(valid_pbr)[len(valid_pbr) // 2], 2) if valid_pbr else None,
            "strongest": f"{sorted_sec[0]['country']}:{sorted_sec[0]['name']}({sorted_sec[0]['ret_1m_pct']:+.1f}%)" if sorted_sec else "N/A",
            "weakest": f"{sorted_sec[-1]['country']}:{sorted_sec[-1]['name']}({sorted_sec[-1]['ret_1m_pct']:+.1f}%)" if sorted_sec else "N/A",
            "leaders": {x["country"]: {"name": x["name"], "ticker": x["ticker"], "ret_1m_pct": x["ret_1m_pct"], "per": x["per"], "pbr": x["pbr"]} for x in items},
        })

    return {
        "meta": {"countries": list(COUNTRY_SECTOR_LEADERS.keys()), "sectors_per_country": 30, "total_tickers": len(tasks)},
        "country_summaries": country_summaries,
        "sector_matrix_30": sector_matrix_30,
        "full_leaders_by_country": by_country,
    }


def build_dividend_top10(watchlist, code_to_corp):
    """배당성장주 유니버스 정량 스코어링 (보통주 100점 + 우선주 스프레드 가산 10점) Top 10 추출"""
    kr_yf_map = {}
    for it in watchlist:
        if it["market"] == "KR":
            kr_yf_map[it["ticker"]] = it.get("yf_ticker") or f"{it['ticker']}.KS"
            p_tkr = it.get("parent_ticker", it["ticker"])
            if p_tkr not in kr_yf_map:
                kr_yf_map[p_tkr] = f"{p_tkr}.KS"

    all_kr_codes = set(kr_yf_map.keys())
    kr_cache = {}

    def _fetch_kr_div(sc):
        rt = fetch_kr_realtime(sc)
        yf_sym = kr_yf_map.get(sc, f"{sc}.KS")
        yf_m = fetch_yf_metrics(yf_sym)
        if yf_m["price"] is None:
            alt_sym = f"{sc}.KQ" if yf_sym.endswith(".KS") else f"{sc}.KS"
            yf_m = fetch_yf_metrics(alt_sym)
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
                    "ticker": tkr,
                    "name": it["name"],
                    "div_yield_pct": p_dy,
                    "discount_pct": disc_pct,
                    "dy_spread_pct": dy_sprd,
                    "bonus": bonus,
                })
        else:
            grp["common_metrics"] = global_cache.get(tkr, {})

    scored = []
    for _, g in grouped.items():
        cm = g["common_metrics"]
        pbr, per, dy, roe = cm.get("pbr"), cm.get("per"), cm.get("div_yield_pct"), cm.get("roe_pct")

        s_pbr = 20.0 if (pbr and pbr <= 0.35) else (17.0 if (pbr and pbr <= 0.50) else (14.0 if (pbr and pbr <= 0.80) else (10.0 if (pbr and pbr <= 1.20) else 5.0)))
        s_per = 15.0 if (per and per <= 6.0) else (12.0 if (per and per <= 10.0) else (9.0 if (per and per <= 15.0) else (6.0 if (per and per <= 22.0) else 3.0)))
        s_div = min(40.0, round(dy * 4.2, 1)) if (dy and dy > 0) else 5.0
        s_roe = min(25.0, round(roe * 1.2, 1)) if (roe and roe > 0) else 10.0

        base_score = round(s_pbr + s_per + s_div + s_roe, 1)
        pref_bonus = max([pv["bonus"] for pv in g["preferred_variants"]], default=0.0)

        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            elif d.get("is_red_flag"):
                g["flags"].append(f"RedFlag:{d['title']}")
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
    if "대량보유" in report_nm or "최대주주" in report_nm:
        return 3, "지분변동/행동주의/최대주주 (3점)"
    if "배당" in report_nm or "자기주식" in report_nm:
        return 3, "배당/자사주취득 (3점)"
    return 2, "대규모수주/단일판매 (2점)"


def scan_kr_new_radar(excluded_codes):
    """최근 30일 DART 공시 전수 스캔 (일간/주간/월간 분리 + Red Flag 제거 + 네이버·yfinance 교차검증)"""
    radar_map = {}
    sess = get_session()
    if not DART_API_KEY:
        return {"daily_today": [], "weekly_7d": [], "monthly_30d": []}

    for page in range(1, 16):
        try:
            res = sess.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY,
                "bgn_de": D30_STR,
                "end_de": TODAY_STR,
                "page_no": page,
                "page_count": 100,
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
                    "score": 0,
                    "has_red_flag": False,
                    "latest_date": rdt,
                    "triggers": [],
                    "references": [],
                })

                if any(w in rnm for w in RED_FLAG_WORDS):
                    entry["has_red_flag"] = True

                if any(w in rnm for w in POSITIVE_TRIGGERS):
                    pts, reason = _classify_trigger_weight(rnm)
                    if rdt == TODAY_STR:
                        pts += 2
                    elif rdt >= D7_STR:
                        pts += 1
                    entry["score"] += pts
                    if rdt > entry["latest_date"]:
                        entry["latest_date"] = rdt
                    entry["triggers"].append(f"[{rdt}] {rnm} ({reason})")
                    if rno:
                        entry["references"].append({
                            "date": rdt,
                            "title": rnm,
                            "doc_id": rno,
                            "url": f"{DART_VIEW_BASE}{rno}",
                        })
        except Exception:
            break

    clean_candidates = [v for v in radar_map.values() if not v["has_red_flag"] and v["score"] >= 3]
    clean_candidates.sort(key=lambda x: (x["score"], x["latest_date"]), reverse=True)
    top_pool = clean_candidates[:15]

    def _enrich_kr(item):
        rt = fetch_kr_realtime(item["ticker"])
        pbr, per, dy = rt["pbr"], rt["per"], rt["div_yield"]
        val_bonus = 0
        if pbr and 0 < pbr <= 0.6:
            val_bonus += 2
        if dy and dy >= 4.0:
            val_bonus += 2
        if per and 0 < per <= 10.0:
            val_bonus += 1
        item["score"] += val_bonus
        item["price"] = rt["price"]
        item["per"] = per
        item["pbr"] = pbr
        item["div_yield_pct"] = dy
        item["triggers"] = list(dict.fromkeys(item["triggers"]))[:3]
        item["references"] = item["references"][:3]
        return item

    with ThreadPoolExecutor(max_workers=6) as ex:
        enriched = list(ex.map(_enrich_kr, top_pool))
    enriched.sort(key=lambda x: (x["score"], x["latest_date"]), reverse=True)

    return {
        "daily_today": [x for x in enriched if x["latest_date"] == TODAY_STR][:5],
        "weekly_7d":   [x for x in enriched if x["latest_date"] >= D7_STR][:5],
        "monthly_30d": enriched[:5],
    }


# ==============================================================================
# 7. 미국 신규 특징주 레이더 (SEC 공식 Atom 피드 + 일일 마스터 인덱스 + 보도자료 RSS + yfinance 검증)
# ==============================================================================
def resolve_sec_issuer(cik_or_text, sec_cik_map):
    """CIK(10자리) 또는 기업명·본문에서 미국 상장사 티커와 공식 기업명 역매핑"""
    if not sec_cik_map:
        return None, None
    raw = str(cik_or_text or "").strip()

    # 1) 10자리 숫자 CIK 직접 조회
    digits = re.sub(r"\D", "", raw)
    if digits and len(digits) <= 10:
        cik_10 = digits.zfill(10)
        hit = sec_cik_map.get("by_cik", {}).get(cik_10)
        if hit:
            return hit["ticker"], hit["name"]

    # 2) 기업명 정규화 후 매칭
    norm = re.sub(r"[^A-Z0-9 ]", "", raw.upper()).strip()
    if norm and norm in sec_cik_map.get("by_name", {}):
        hit = sec_cik_map["by_name"][norm]
        return hit["ticker"], hit["name"]

    # 3) 법인 접미사 제거 후 부분/접두 일치 보조 탐색
    cleaned = re.sub(r"\b(INC|CORP|CORPORATION|CO|COMPANY|LTD|LIMITED|PLC|LP|LLC|HOLDINGS|GROUP)\b", "", norm).strip()
    if len(cleaned) >= 4:
        for k_name, hit in sec_cik_map.get("by_name", {}).items():
            if k_name.startswith(cleaned + " ") or k_name == cleaned:
                return hit["ticker"], hit["name"]

    return None, None


def _parse_sec_atom_entries(form_type, sec_cik_map, excluded_tickers, us_map):
    """SEC 공식 최신 공시 Atom 피드(browse-edgar?action=getcurrent&output=atom) 파싱"""
    sess = get_session()
    params = {
        "action": "getcurrent",
        "type": form_type,
        "owner": "include",
        "count": "100",
        "output": "atom",
    }
    try:
        r = sess.get(SEC_BROWSE_ATOM, params=params, headers=SEC_HEADERS, timeout=15)
        if r.status_code != 200 or not r.text.strip():
            return
        root = ET.fromstring(r.text)
        ns = {"atom": "http://www.w3.org/2005/Atom"}
        entries = root.findall("atom:entry", ns)

        for ent in entries:
            title = (ent.findtext("atom:title", default="", namespaces=ns) or "").strip()
            summary = (ent.findtext("atom:summary", default="", namespaces=ns) or "").strip()
            updated = (ent.findtext("atom:updated", default="", namespaces=ns) or "")[:10]
            link_el = ent.find("atom:link", ns)
            href = link_el.attrib.get("href", "") if link_el is not None else ""

            # SC 13D / SC TO-T는 Subject(피투자 대상 기업)가 핵심이므로 (Subject) 역할 우선 추출
            role_tag = ""
            m_role = re.search(r"\((Subject|Issuer|Reporting|Filer)\)", title, re.IGNORECASE)
            if m_role:
                role_tag = m_role.group(1).lower()

            if form_type in ("SC 13D", "SC TO-T") and role_tag in ("reporting", "filer"):
                continue

            m_cik = re.search(r"\((\d{10})\)", title)
            cik_str = m_cik.group(1) if m_cik else ""
            m_cname = re.search(r"-\s*(.+?)\s*\(\d{10}\)", title)
            raw_cname = m_cname.group(1).strip() if m_cname else ""

            tkr, official_name = resolve_sec_issuer(cik_str or raw_cname, sec_cik_map)
            if not tkr or tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                continue

            # 8-K의 경우 주주환원·M&A·자사주·공개매수 핵심 키워드 필터링
            combined_txt = f"{title} {summary}".lower()
            if form_type == "8-K":
                if not any(k in combined_txt for k in (
                    "repurchase", "buyback", "tender offer", "special dividend",
                    "strategic alternatives", "merger", "acquisition", "spin-off", "spinoff"
                )):
                    continue

            if form_type == "SC TO-T":
                pts, reason = 4, "SEC SC TO-T 공개매수 피대상 (4점)"
            elif form_type == "SC 13D":
                pts, reason = 3, "SEC SC 13D 행동주의/5%이상 지분취득 피대상 (3점)"
            else:
                pts, reason = 3, "SEC 8-K 자사주매입·특별배당·M&A 공시 (3점)"

            fdate = updated if re.match(r"\d{4}-\d{2}-\d{2}", updated) else TODAY_DASH
            if fdate == TODAY_DASH:
                pts += 2
            elif fdate >= D7_DASH:
                pts += 1

            item = us_map.setdefault(tkr, {
                "ticker": tkr,
                "name": official_name or raw_cname or tkr,
                "score": 0,
                "latest_date": fdate,
                "triggers": [],
                "references": [],
            })
            item["score"] += pts
            if fdate > item["latest_date"]:
                item["latest_date"] = fdate
            item["triggers"].append(f"[{fdate}] {form_type} - {reason}")
            if href:
                item["references"].append({
                    "date": fdate,
                    "form": form_type,
                    "title": title[:110],
                    "url": href,
                })
    except Exception:
        pass


def _scan_sec_daily_master_index(sec_cik_map, excluded_tickers, us_map):
    """최근 5영업일 SEC 공식 일일 마스터 인덱스(master.YYYYMMDD.idx, 일별 로컬 캐시)에서 SC 13D·SC TO-T 추출"""
    sess = get_session()
    for d_off in range(0, 6):
        dt_target = NOW_DT - timedelta(days=d_off)
        if dt_target.weekday() >= 5:
            continue
        ymd = dt_target.strftime("%Y%m%d")
        fdate = dt_target.strftime("%Y-%m-%d")
        qtr = (dt_target.month - 1) // 3 + 1
        cache_idx = os.path.join(CACHE_DIR, f"sec_master_{ymd}.idx")

        idx_text = ""
        if os.path.exists(cache_idx):
            try:
                with open(cache_idx, "r", encoding="utf-8", errors="ignore") as f:
                    idx_text = f.read()
            except Exception:
                idx_text = ""
        else:
            url = f"{SEC_DAILY_IDX_BASE}/{dt_target.year}/QTR{qtr}/master.{ymd}.idx"
            try:
                r = sess.get(url, headers=SEC_HEADERS, timeout=15)
                if r.status_code == 200 and "CIK|Company Name|Form Type" in r.text:
                    idx_text = r.text
                    with open(cache_idx, "w", encoding="utf-8") as f:
                        f.write(idx_text)
                time.sleep(0.15)
            except Exception:
                pass

        if not idx_text:
            continue

        for line in idx_text.splitlines():
            parts = line.split("|")
            if len(parts) != 5:
                continue
            cik_raw, comp_name, form_type, date_filed, filename = [p.strip() for p in parts]
            if form_type not in ("SC 13D", "SC 13D/A", "SC TO-T", "SC TO-T/A"):
                continue

            tkr, official_name = resolve_sec_issuer(cik_raw, sec_cik_map)
            if not tkr:
                tkr, official_name = resolve_sec_issuer(comp_name, sec_cik_map)
            if not tkr or tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                continue

            pts = 4 if "TO-T" in form_type else 3
            reason = "SEC 일일인덱스 공개매수(TO-T)" if "TO-T" in form_type else "SEC 일일인덱스 행동주의(13D)"
            if fdate == TODAY_DASH:
                pts += 2
            elif fdate >= D7_DASH:
                pts += 1

            item = us_map.setdefault(tkr, {
                "ticker": tkr,
                "name": official_name or comp_name,
                "score": 0,
                "latest_date": fdate,
                "triggers": [],
                "references": [],
            })
            item["score"] += pts
            if fdate > item["latest_date"]:
                item["latest_date"] = fdate
            item["triggers"].append(f"[{fdate}] {form_type} - {reason}")
            item["references"].append({
                "date": fdate,
                "form": form_type,
                "title": f"{comp_name} ({form_type})",
                "url": f"{SEC_ARCHIVES_BASE}/{filename}",
            })


def _scan_us_press_rss(sec_cik_map, excluded_tickers, us_map):
    """GlobeNewswire & PR Newswire 공식 RSS에서 자사주매입·특별배당·공개매수 보도자료 티커 추출"""
    sess = get_session()
    valid_tickers = set(sec_cik_map.get("by_ticker", {}).keys()) if sec_cik_map else set()

    for feed_name, feed_url in US_NEWS_RSS_FEEDS:
        try:
            r = sess.get(feed_url, timeout=12)
            if r.status_code != 200 or not r.text.strip():
                continue
            root = ET.fromstring(r.text)
            for it in root.findall(".//item")[:40]:
                title = (it.findtext("title") or "").strip()
                desc = (it.findtext("description") or "").strip()
                link = (it.findtext("link") or "").strip()
                combined = f"{title} {desc}".lower()

                if not any(kw in combined for kw in (
                    "share repurchase", "stock repurchase", "buyback",
                    "special dividend", "tender offer", "going private", "acquire"
                )):
                    continue

                found_tkrs = re.findall(r"\b(?:NYSE|NASDAQ|AMEX|NYSE American)\s*[:\-]\s*([A-Z]{1,5})\b", f"{title} {desc}")
                if not found_tkrs:
                    paren_tkrs = re.findall(r"\(([A-Z]{2,5})\)", title)
                    found_tkrs = [t for t in paren_tkrs if (not valid_tickers or t in valid_tickers)]

                for tkr in dict.fromkeys(found_tkrs):
                    if tkr in excluded_tickers:
                        continue
                    if valid_tickers and tkr not in valid_tickers:
                        continue
                    official_name = sec_cik_map.get("by_ticker", {}).get(tkr, {}).get("name", tkr)
                    item = us_map.setdefault(tkr, {
                        "ticker": tkr,
                        "name": official_name,
                        "score": 0,
                        "latest_date": TODAY_DASH,
                        "triggers": [],
                        "references": [],
                    })
                    item["score"] += 3
                    item["triggers"].append(f"[{TODAY_DASH}] {feed_name} 보도자료: {title[:70]}")
                    if link:
                        item["references"].append({
                            "date": TODAY_DASH,
                            "form": feed_name,
                            "title": title[:110],
                            "url": link,
                        })
        except Exception:
            continue


def scan_us_new_radar(excluded_tickers, sec_cik_map=None):
    """미국 신규 특징주 레이더: SEC 공식 Atom 피드 + 일일 인덱스 + 보도자료 RSS + yfinance 정량·뉴스 교차 검증"""
    if sec_cik_map is None:
        sec_cik_map = get_sec_cik_map()

    us_map = {}

    # 1-A. SEC 공식 실시간 Atom 피드 (SC TO-T, SC 13D, 8-K)
    for ftype in ("SC TO-T", "SC 13D", "8-K"):
        _parse_sec_atom_entries(ftype, sec_cik_map, excluded_tickers, us_map)
        time.sleep(0.15)

    # 1-B. SEC 공식 일일 마스터 인덱스 (최근 5영업일 SC 13D / SC TO-T)
    _scan_sec_daily_master_index(sec_cik_map, excluded_tickers, us_map)

    # 1-C. GlobeNewswire / PR Newswire 공식 RSS 보도자료 레이더
    _scan_us_press_rss(sec_cik_map, excluded_tickers, us_map)

    # 후보군 1차 정렬 (최대 16개 후보만 yfinance 정량 검증 수행)
    raw_pool = list(us_map.values())
    raw_pool.sort(key=lambda x: (x["score"], x["latest_date"]), reverse=True)
    top_pool = raw_pool[:16]

    def _enrich_us_yf(item):
        tkr = item["ticker"]
        m = fetch_yf_metrics(tkr)
        price = m.get("price")
        mcap = m.get("market_cap")
        pbr = m.get("pbr")
        per = m.get("per")
        dy = m.get("div_yield_pct")
        roe = m.get("roe_pct")
        fcf = m.get("fcf")

        # 2단계 품질 게이트: 상폐/초소형 동전주 배제 (주가 $3 미만 또는 시총 $200M 미만 제외)
        if price is None or price < 3.0:
            item["disqualified"] = True
            return item
        if mcap is not None and mcap < 200_000_000:
            item["disqualified"] = True
            return item

        # 최근 뉴스 헤드라인 Red Flag 검증
        try:
            news_list = yf.Ticker(tkr).news or []
            for nw in news_list[:5]:
                ntitle = str(nw.get("title") or nw.get("content", {}).get("title") or "").lower()
                if any(bad in ntitle for bad in ("bankruptcy", "chapter 11", "delisting", "going concern", "sec investigation")):
                    item["disqualified"] = True
                    return item
        except Exception:
            pass

        # 버크셔 스타일 펀더멘털 가산점
        val_bonus = 0
        if pbr and 0 < pbr <= 1.2:
            val_bonus += 2
        if per and 0 < per <= 14.0:
            val_bonus += 2
        if dy and dy >= 3.0:
            val_bonus += 1
        if roe and roe >= 12.0:
            val_bonus += 1
        if fcf and fcf > 0:
            val_bonus += 1

        item["disqualified"] = False
        item["score"] += val_bonus
        item["price"] = price
        item["market_cap_m"] = safe_round(mcap / 1_000_000, 1) if mcap else None
        item["per"] = per
        item["pbr"] = pbr
        item["roe_pct"] = roe
        item["div_yield_pct"] = dy
        item["triggers"] = list(dict.fromkeys(item["triggers"]))[:3]
        item["references"] = item["references"][:3]
        return item

    with ThreadPoolExecutor(max_workers=6) as ex:
        verified = [x for x in ex.map(_enrich_us_yf, top_pool) if not x.get("disqualified")]

    verified.sort(key=lambda x: (x["score"], x["latest_date"]), reverse=True)

    return {
        "daily_today": [x for x in verified if x["latest_date"] == TODAY_DASH][:5],
        "weekly_7d":   [x for x in verified if x["latest_date"] >= D7_DASH][:5],
        "monthly_30d": verified[:5],
    }


# ==============================================================================
# 8. AI 버크셔 4인 거장 + 깐깐한 김이사 통합 감사 브리핑 생성기 (모델 자동 라우터)
# ==============================================================================
def generate_ai_report(payload):
    client = genai.Client(api_key=GEMINI_API_KEY)

    system_prompt = """
당신은 [AI 버크셔 투자위원회(워렌 버핏, 찰리 멍거, 단융핑, 리루)]와 [수석 증거기반 감사관 '깐깐한 김이사']를 총괄하는 수석 애널리스트입니다.
제공된 JSON 원장(evidence ledger)의 실측 수치와 공시·레퍼런스만 근거로 아래 5개 섹션을 한국어로 정밀 작성하십시오.
추측이나 원장 외 숫자 생성은 절대 금지하며, 누락값(None)은 '원문 미확인'으로 표기하십시오.

[이중 트랙(Dual-Track) 판정 규율]
- Track A (정통 거버넌스 등급): COMPOUNDER_PASS / GOVERNANCE_DISCOUNT
- Track B (한국 특수상황 실전 액션): STRONG_BUY / HOLD_TRACK / WATCH_DIP / INVALIDATED_SELL
- 코어·관찰 8종목 중 최근 30일 Red Flag(유상증자·CB/EB발행·감자·횡령배임·상폐심사)가 1건이라도 있으면 즉시 INVALIDATED_SELL 경보를 최상단에 띄우십시오.

[출력 목차]
## 1. 코어 보유(4) · 지정 관찰(4) 8종목 실시간 감사 & 실행 액션
- 표 형식: 종목명(티커) | 구분/목표밴드 | 현재가(1D/1M) | PER/PBR/ROE/배당률 | Track A/B 판정 | 금일·최근 공시 및 핵심 실행 코멘트
- 비중 밴드 이탈 여부 및 리밸런싱·눌림목 대응 액션 명시.

## 2. 글로벌 10개 권역 대표 ETF 자금 흐름 & 자산배분 시사점
- 10개 권역 ETF의 1D/1M/6M 수익률 및 밸류에이션 요약 표와 상대 강도 해석.

## 3. 8개 핵심국(KR·US·CN·JP·TW·HK·VN·IN) × 30개 업종(240종목) 글로벌 리더 매트릭스
- 국가별 평균 수익률 및 1M 상위/하위 3개 업종 요약 표.
- 30개 업종 중 글로벌 모멘텀 최상위 5개 업종 vs 저PBR 밸류에이션 소외 5개 업종 비교 분석.

## 4. 배당성장주 유니버스 정량 스코어링 Top 10 (우선주 스프레드 반영)
- Top 10 순위표(순위, 종목명, 시장/섹터, 총점(기본+우선주가산), 현재가, PER/PBR/ROE, 배당률, 우선주 초과배당/할인율, 특이 플래그) 및 거장 코멘트.

## 5. 미편입 한·미 신규 특징주 레이더 (일간 · 주간 · 월간 Top 5)
- 한국(DART) 및 미국(SEC Atom/일일인덱스/보도자료 RSS) 레이더에서 포착된 미편입 특징주를 일간(당일)/주간(7일)/월간(30일) 단위로 정리하고, 반드시 공시 접수번호 또는 SEC/RSS 원문 링크를 함께 명시하십시오.
"""

    user_prompt = f"기준 시각: {NOW_KST} | 실행 회차: {SESSION_LABEL}\n\n[실측 데이터 원장 JSON]\n{json.dumps(payload, ensure_ascii=False)}"

    candidate_models = [
        "gemini-2.5-flash",
        "gemini-3.8-flash",
        "gemini-2.5-pro",
        "gemini-3.8-pro",
        "gemini-2.0-flash",
    ]

    last_err = None
    for model_name in candidate_models:
        try:
            resp = client.models.generate_content(
                model=model_name,
                contents=user_prompt,
                config=types.GenerateContentConfig(
                    system_instruction=system_prompt,
                    temperature=0.2,
                ),
            )
            if resp and resp.text:
                print(f"✅ [Gemini 브리핑 생성 완료] 사용 모델: {model_name}")
                return resp.text.strip()
        except Exception as e:
            last_err = e
            print(f"⚠️ [모델 폴백 전환] {model_name} 실패: {e}")

    # 가용 모델 동적 탐색 최후 폴백
    try:
        for m in client.models.list():
            mname = getattr(m, "name", "").replace("models/", "")
            if "gemini" in mname and "flash" in mname:
                resp = client.models.generate_content(
                    model=mname,
                    contents=user_prompt,
                    config=types.GenerateContentConfig(system_instruction=system_prompt, temperature=0.2),
                )
                if resp and resp.text:
                    print(f"✅ [Gemini 동적 탐색 폴백 완료] 사용 모델: {mname}")
                    return resp.text.strip()
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


# ==============================================================================
# 9. 로컬 아티팩트 저장 · Google Docs 동기화 · 네이버 메일 발송
# ==============================================================================
def save_local_artifacts(report_md, ledger_json):
    os.makedirs("artifacts", exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join("artifacts", f"berkshire_briefing_{ts}.md")
    json_path = os.path.join("artifacts", f"berkshire_ledger_{ts}.json")
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(ledger_json, f, ensure_ascii=False, indent=2)
    print(f"✅ [로컬 아티팩트 저장 완료] {md_path}, {json_path}")


def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON:
        return
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON),
            scopes=["https://" + "www.googleapis.com/auth/documents"],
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
    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


# ==============================================================================
# 10. 메인 실행 파이프라인 (하루 4회 자동 실행 엔트리포인트)
# ==============================================================================
def main():
    t0 = time.time()
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"🚀 [1/5] OpenDART 기업코드·SEC CIK 매핑(일일캐시) 및 코어·관찰 8종목·10권역 ETF 수집 ({NOW_KST} | {SESSION_LABEL})...")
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
        | {it["ticker"] for it in watchlist if it["market"] == "KR"}
        | {it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"}
    )
    excluded_us = (
        {it["ticker"].upper() for it in watchlist if it["market"] != "KR"}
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
        "session_info": {"timestamp_kst": NOW_KST, "session_label": SESSION_LABEL},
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
    report_body = generate_ai_report(payload_for_ai)
    final_report = (
        f"# 📊 [AI 버크셔 정기 감사 브리핑] {SESSION_LABEL}\n"
        f"- **갱신 시각:** {NOW_KST}\n"
        f"- **분석 범위:** 코어·관찰 8종목 · 10권역 ETF · 8개국 30업종(240종) · 배당성장 Top 10 · 한·미 신규 레이더\n\n"
        + report_body
    )

    save_local_artifacts(final_report, full_ledger_backup)
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(
        f"[AI 버크셔 감사 · {SESSION_LABEL.split(' ')[0]}] {NOW_DT.strftime('%m/%d %H:%M')} 포트폴리오·글로벌·공시 브리핑",
        final_report,
    )
    print("\n" + "=" * 70 + "\n" + final_report)
    print(f"\n✅ 전체 파이프라인 완료! (총 소요시간: {time.time() - t0:.1f}초)")


if __name__ == "__main__":
    main()
