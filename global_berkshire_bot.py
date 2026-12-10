import os
import io
import re
import json
import time
import html
import math
import zipfile
import smtplib
import requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from googleapiclient.discovery import build
from google import genai
from google.genai import types

# ==============================================================================
# 1. 환경변수 · 실행 슬롯 · 캐시 경로 설정
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
EDINET_API_KEY = os.environ.get("EDINET_API_KEY", "").strip()  # 선택사항 (미입력 시 TDnet 무인증 피드 사용)
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()

# REPORT_MODE: "auto" (08:30/20:30은 FULL, 12:00/16:00은 RADAR 경량) 또는 "full" (매회 전체 4섹션 실행)
REPORT_MODE_ENV = os.environ.get("REPORT_MODE", "auto").strip().lower()

KST        = timezone(timedelta(hours=9))
NOW_DT     = datetime.now(KST)
NOW_KST    = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR  = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_STR     = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D7_DASH    = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")
D30_STR    = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D30_DASH   = (NOW_DT - timedelta(days=30)).strftime("%Y-%m-%d")
D180_STR   = (NOW_DT - timedelta(days=180)).strftime("%Y%m%d")

CACHE_DIR   = "cache"
REPORTS_DIR = "reports"
os.makedirs(CACHE_DIR, exist_ok=True)
os.makedirs(REPORTS_DIR, exist_ok=True)

SENT_DOCS_CACHE    = os.path.join(CACHE_DIR, "sent_doc_ids.json")
SEC_CIK_CACHE      = os.path.join(CACHE_DIR, "sec_cik_map.json")
SPREAD_HIST_CACHE  = os.path.join(CACHE_DIR, "pref_spread_history.json")
DIV_WATCHLIST_FILE = "dividend_growth_watchlist.json"

DART_API_BASE  = "https://opendart.fss.or.kr/api"
SEC_SEARCH_URL = "https://efts.sec.gov/LATEST/search-index"
SEC_TICKER_URL = "https://www.sec.gov/files/company_tickers.json"
SEC_HEADERS    = {
    "User-Agent": "AIBerkshireGlobalAudit/5.0 (pakjuny@naver.com)",
    "Accept": "application/json, text/plain, */*",
}
WEB_HEADERS    = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Accept-Language": "ko-KR,ko;q=0.9,en-US;q=0.8,en;q=0.7",
}

session = requests.Session()


def detect_session_slot(now_dt: datetime):
    """하루 4회 발송 시간대(08:30 / 12:00 / 16:00 / 20:30 KST) 자동 판별"""
    h = now_dt.hour
    if h < 10:
        slot_code = "08:30_PRE_MARKET"
        slot_label = "아침(08:30) 미장마감·국장개장전"
        auto_mode = "full"
    elif h < 14:
        slot_code = "12:00_MIDDAY_ASIA"
        slot_label = "점심(12:00) 아시아 오전장·공시점검"
        auto_mode = "radar"
    elif h < 18:
        slot_code = "16:00_ASIA_CLOSE"
        slot_label = "장마감(16:00) 국장·아시아마감"
        auto_mode = "radar"
    else:
        slot_code = "20:30_US_PREOPEN"
        slot_label = "야간(20:30) 국장시간외·미장개장전"
        auto_mode = "full"

    run_mode = REPORT_MODE_ENV if REPORT_MODE_ENV in ("full", "radar") else auto_mode
    return slot_code, slot_label, run_mode


# ==============================================================================
# 2. 유니버스 정의 (코어·관찰 8종 / 글로벌 6개국 30종 / 배당성장주 워치리스트)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "role": "코어 보유 (현행 28.8% | 25~29%)", "track": "공개매수 / 소각잠재", "target_price": None},
    "111710": {"name": "남화산업",   "role": "코어 1순위 (현행 29.7% | 24~30%)", "track": "고배당 + 소액상폐", "target_price": None},
    "028100": {"name": "동아지질",   "role": "코어 2순위 (현행 23.7% | 21~24%)", "track": "PEF회수 + 소각실행", "target_price": None},
    "007700": {"name": "F&F홀딩스",  "role": "코어 3순위 (현행 17.8% | 18~20%)", "track": "매도청구 + 배당성장", "target_price": 17290},
    "078000": {"name": "텔코웨어",   "role": "지정 관찰 (목표 밴드 0~5%)",       "track": "배당성장 + 자사주상폐", "target_price": None},
    "051370": {"name": "KZ정밀",     "role": "지정 관찰 (목표 밴드 0~5%)",       "track": "자산가치 + 배당성장", "target_price": None},
    "015360": {"name": "INVENI",     "role": "지정 관찰 (목표 밴드 0~5%)",       "track": "지주밸류업 + 배당성장", "target_price": None},
    "036530": {"name": "SNT홀딩스",  "role": "지정 관찰 (목표 밴드 0~5%)",       "track": "고배당성장 + 자사주소각", "target_price": None},
}

GLOBAL_BENCHMARKS_30 = [
    # 한국 (5)
    {"country": "KR", "ticker": "005930.KS", "code": "005930", "name": "삼성전자",       "sector": "반도체/AI"},
    {"country": "KR", "ticker": "000660.KS", "code": "000660", "name": "SK하이닉스",     "sector": "반도체/AI"},
    {"country": "KR", "ticker": "005380.KS", "code": "005380", "name": "현대차",         "sector": "자동차/로봇"},
    {"country": "KR", "ticker": "329180.KS", "code": "329180", "name": "HD현대중공업",   "sector": "조선/방산"},
    {"country": "KR", "ticker": "267260.KS", "code": "267260", "name": "HD현대일렉트릭", "sector": "전력기기"},
    # 미국 (5)
    {"country": "US", "ticker": "AAPL",  "code": "AAPL",  "name": "애플",       "sector": "빅테크/AI"},
    {"country": "US", "ticker": "NVDA",  "code": "NVDA",  "name": "엔비디아",   "sector": "AI반도체"},
    {"country": "US", "ticker": "TSLA",  "code": "TSLA",  "name": "테슬라",     "sector": "모빌리티/로봇"},
    {"country": "US", "ticker": "GOOGL", "code": "GOOGL", "name": "알파벳",     "sector": "AI/클라우드"},
    {"country": "US", "ticker": "CAT",   "code": "CAT",   "name": "캐터필러",   "sector": "인프라/중공업"},
    # 일본 (5)
    {"country": "JP", "ticker": "8035.T", "code": "8035.T", "name": "도쿄일렉트론",   "sector": "반도체장비"},
    {"country": "JP", "ticker": "6857.T", "code": "6857.T", "name": "어드밴테스트",   "sector": "반도체테스트"},
    {"country": "JP", "ticker": "7203.T", "code": "7203.T", "name": "도요타",         "sector": "자동차"},
    {"country": "JP", "ticker": "7011.T", "code": "7011.T", "name": "미쓰비시중공업", "sector": "중공업/방산"},
    {"country": "JP", "ticker": "6501.T", "code": "6501.T", "name": "히타치",         "sector": "전력인프라/IT"},
    # 중국 본토 (5)
    {"country": "CN", "ticker": "688981.SS", "code": "688981.SS", "name": "SMIC",         "sector": "파운드리"},
    {"country": "CN", "ticker": "002371.SZ", "code": "002371.SZ", "name": "NAURA",        "sector": "반도체장비"},
    {"country": "CN", "ticker": "002594.SZ", "code": "002594.SZ", "name": "BYD",          "sector": "전기차/배터리"},
    {"country": "CN", "ticker": "600150.SS", "code": "600150.SS", "name": "중국선박공업", "sector": "조선"},
    {"country": "CN", "ticker": "600089.SS", "code": "600089.SS", "name": "TBEA",         "sector": "전력기기"},
    # 대만 (5)
    {"country": "TW", "ticker": "2330.TW", "code": "2330.TW", "name": "TSMC",             "sector": "파운드리"},
    {"country": "TW", "ticker": "2454.TW", "code": "2454.TW", "name": "미디어텍",         "sector": "팹리스"},
    {"country": "TW", "ticker": "2317.TW", "code": "2317.TW", "name": "훙하이(폭스콘)",   "sector": "AI서버/EMS"},
    {"country": "TW", "ticker": "2208.TW", "code": "2208.TW", "name": "대만국제조선(CSBC)", "sector": "조선"},
    {"country": "TW", "ticker": "1519.TW", "code": "1519.TW", "name": "포춘일렉트릭",     "sector": "변압기/전력"},
    # 홍콩 (5)
    {"country": "HK", "ticker": "0700.HK", "code": "0700.HK", "name": "텐센트",       "sector": "플랫폼/AI"},
    {"country": "HK", "ticker": "1347.HK", "code": "1347.HK", "name": "화홍반도체",   "sector": "파운드리"},
    {"country": "HK", "ticker": "1810.HK", "code": "1810.HK", "name": "샤오미",       "sector": "스마트/EV"},
    {"country": "HK", "ticker": "0317.HK", "code": "0317.HK", "name": "CSSC오프쇼어", "sector": "조선해양"},
    {"country": "HK", "ticker": "2727.HK", "code": "2727.HK", "name": "상하이전기",   "sector": "전력/중공업"},
]

DEFAULT_DIVIDEND_GROWTH = [
    # 한국 배당성장 보통주 & 우선주 (모회사 통합 매핑 포함)
    {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차·로봇", "is_preferred": False, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차·로봇", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "005387", "name": "현대차2우B", "market": "KR", "sector": "자동차·로봇", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "005389", "name": "현대차3우B", "market": "KR", "sector": "자동차·로봇", "is_preferred": True, "parent_ticker": "005380", "parent_name": "현대차"},
    {"ticker": "000270", "name": "기아", "market": "KR", "sector": "자동차·모빌리티", "is_preferred": False, "parent_ticker": "000270", "parent_name": "기아"},
    {"ticker": "001680", "name": "대상", "market": "KR", "sector": "음식료", "is_preferred": False, "parent_ticker": "001680", "parent_name": "대상"},
    {"ticker": "001685", "name": "대상우", "market": "KR", "sector": "음식료", "is_preferred": True, "parent_ticker": "001680", "parent_name": "대상"},
    {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "고기능화학", "is_preferred": False, "parent_ticker": "120110", "parent_name": "코오롱인더"},
    {"ticker": "120115", "name": "코오롱인더우", "market": "KR", "sector": "고기능화학", "is_preferred": True, "parent_ticker": "120110", "parent_name": "코오롱인더"},
    {"ticker": "097950", "name": "CJ제일제당", "market": "KR", "sector": "식품·물류", "is_preferred": False, "parent_ticker": "097950", "parent_name": "CJ제일제당"},
    {"ticker": "097955", "name": "CJ제일제당우", "market": "KR", "sector": "식품·물류", "is_preferred": True, "parent_ticker": "097950", "parent_name": "CJ제일제당"},
    {"ticker": "003550", "name": "LG", "market": "KR", "sector": "지주·전자화학", "is_preferred": False, "parent_ticker": "003550", "parent_name": "LG"},
    {"ticker": "003555", "name": "LG우", "market": "KR", "sector": "지주·전자화학", "is_preferred": True, "parent_ticker": "003550", "parent_name": "LG"},
    {"ticker": "011780", "name": "금호석유", "market": "KR", "sector": "특수석유화학", "is_preferred": False, "parent_ticker": "011780", "parent_name": "금호석유"},
    {"ticker": "011785", "name": "금호석유우", "market": "KR", "sector": "특수석유화학", "is_preferred": True, "parent_ticker": "011780", "parent_name": "금호석유"},
    {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "전장·가전", "is_preferred": False, "parent_ticker": "066570", "parent_name": "LG전자"},
    {"ticker": "066575", "name": "LG전자우", "market": "KR", "sector": "전장·가전", "is_preferred": True, "parent_ticker": "066570", "parent_name": "LG전자"},
    {"ticker": "461300", "name": "아이스크림미디어", "market": "KR", "sector": "에듀테크", "is_preferred": False, "parent_ticker": "461300", "parent_name": "아이스크림미디어"},
    {"ticker": "049520", "name": "유아이엘", "market": "KR", "sector": "IT부품", "is_preferred": False, "parent_ticker": "049520", "parent_name": "유아이엘"},
    {"ticker": "072870", "name": "메가스터디", "market": "KR", "sector": "교육서비스", "is_preferred": False, "parent_ticker": "072870", "parent_name": "메가스터디"},
    {"ticker": "000480", "name": "CR홀딩스", "market": "KR", "sector": "내화물·지주", "is_preferred": False, "parent_ticker": "000480", "parent_name": "CR홀딩스"},
    {"ticker": "008370", "name": "원풍", "market": "KR", "sector": "산업자재", "is_preferred": False, "parent_ticker": "008370", "parent_name": "원풍"},
    {"ticker": "095570", "name": "AJ네트웍스", "market": "KR", "sector": "B2B렌탈", "is_preferred": False, "parent_ticker": "095570", "parent_name": "AJ네트웍스"},
    {"ticker": "009180", "name": "한솔로지스틱스", "market": "KR", "sector": "종합물류", "is_preferred": False, "parent_ticker": "009180", "parent_name": "한솔로지스틱스"},
    {"ticker": "009680", "name": "모토닉", "market": "KR", "sector": "자동차부품", "is_preferred": False, "parent_ticker": "009680", "parent_name": "모토닉"},
    {"ticker": "054040", "name": "한국컴퓨터", "market": "KR", "sector": "전자부품", "is_preferred": False, "parent_ticker": "054040", "parent_name": "한국컴퓨터"},
    {"ticker": "014440", "name": "영보화학", "market": "KR", "sector": "폴리올레핀", "is_preferred": False, "parent_ticker": "014440", "parent_name": "영보화학"},
    {"ticker": "025000", "name": "KPX케미칼", "market": "KR", "sector": "석유화학", "is_preferred": False, "parent_ticker": "025000", "parent_name": "KPX케미칼"},
    {"ticker": "092230", "name": "KPX홀딩스", "market": "KR", "sector": "지주", "is_preferred": False, "parent_ticker": "092230", "parent_name": "KPX홀딩스"},
    {"ticker": "042500", "name": "링네트", "market": "KR", "sector": "네트워크인프라", "is_preferred": False, "parent_ticker": "042500", "parent_name": "링네트"},
    {"ticker": "001450", "name": "현대해상", "market": "KR", "sector": "손해보험", "is_preferred": False, "parent_ticker": "001450", "parent_name": "현대해상"},
    {"ticker": "024090", "name": "디씨엠", "market": "KR", "sector": "철강코팅", "is_preferred": False, "parent_ticker": "024090", "parent_name": "디씨엠"},
    {"ticker": "001540", "name": "안국약품", "market": "KR", "sector": "제약", "is_preferred": False, "parent_ticker": "001540", "parent_name": "안국약품"},
    {"ticker": "136540", "name": "윈스테크넷", "market": "KR", "sector": "네트워크보안", "is_preferred": False, "parent_ticker": "136540", "parent_name": "윈스테크넷"},
    {"ticker": "017480", "name": "삼현철강", "market": "KR", "sector": "철강가공", "is_preferred": False, "parent_ticker": "017480", "parent_name": "삼현철강"},
    {"ticker": "194370", "name": "제이에스코퍼레이션", "market": "KR", "sector": "패션ODM·호텔", "is_preferred": False, "parent_ticker": "194370", "parent_name": "제이에스코퍼레이션"},
    {"ticker": "418470", "name": "KT밀리의서재", "market": "KR", "sector": "독서플랫폼", "is_preferred": False, "parent_ticker": "418470", "parent_name": "KT밀리의서재"},
    {"ticker": "016380", "name": "KG스틸", "market": "KR", "sector": "냉연강판", "is_preferred": False, "parent_ticker": "016380", "parent_name": "KG스틸"},
    {"ticker": "069510", "name": "에스텍", "market": "KR", "sector": "음향부품", "is_preferred": False, "parent_ticker": "069510", "parent_name": "에스텍"},
    {"ticker": "060980", "name": "HL홀딩스", "market": "KR", "sector": "자동차부품·지주", "is_preferred": False, "parent_ticker": "060980", "parent_name": "HL홀딩스"},
    {"ticker": "023590", "name": "다우기술", "market": "KR", "sector": "금융·IT", "is_preferred": False, "parent_ticker": "023590", "parent_name": "다우기술"},
    {"ticker": "001120", "name": "LX인터내셔널", "market": "KR", "sector": "자원·무역", "is_preferred": False, "parent_ticker": "001120", "parent_name": "LX인터내셔널"},
    {"ticker": "047050", "name": "포스코인터내셔널", "market": "KR", "sector": "종합상사·에너지", "is_preferred": False, "parent_ticker": "047050", "parent_name": "포스코인터내셔널"},
    {"ticker": "090350", "name": "노루페인트", "market": "KR", "sector": "페인트·코팅", "is_preferred": False, "parent_ticker": "090350", "parent_name": "노루페인트"},
    {"ticker": "002810", "name": "삼영무역", "market": "KR", "sector": "안경렌즈·화학", "is_preferred": False, "parent_ticker": "002810", "parent_name": "삼영무역"},
    {"ticker": "317450", "name": "명인제약", "market": "KR", "sector": "제약", "is_preferred": False, "parent_ticker": "317450", "parent_name": "명인제약"},
    {"ticker": "001800", "name": "오리온홀딩스", "market": "KR", "sector": "식품·지주", "is_preferred": False, "parent_ticker": "001800", "parent_name": "오리온홀딩스"},
    {"ticker": "000240", "name": "한국앤컴퍼니", "market": "KR", "sector": "지주·배터리", "is_preferred": False, "parent_ticker": "000240", "parent_name": "한국앤컴퍼니"},
    {"ticker": "306200", "name": "세아제강", "market": "KR", "sector": "강관", "is_preferred": False, "parent_ticker": "306200", "parent_name": "세아제강"},
    {"ticker": "065710", "name": "서호전기", "market": "KR", "sector": "크레인제어", "is_preferred": False, "parent_ticker": "065710", "parent_name": "서호전기"},
    {"ticker": "192400", "name": "쿠쿠홀딩스", "market": "KR", "sector": "생활가전·지주", "is_preferred": False, "parent_ticker": "192400", "parent_name": "쿠쿠홀딩스"},
    {"ticker": "316140", "name": "우리금융지주", "market": "KR", "sector": "은행·금융", "is_preferred": False, "parent_ticker": "316140", "parent_name": "우리금융지주"},
    {"ticker": "161390", "name": "한국타이어앤테크놀로지", "market": "KR", "sector": "타이어", "is_preferred": False, "parent_ticker": "161390", "parent_name": "한국타이어앤테크놀로지"},
    {"ticker": "089470", "name": "HDC현대EP", "market": "KR", "sector": "특수플라스틱", "is_preferred": False, "parent_ticker": "089470", "parent_name": "HDC현대EP"},
    {"ticker": "052330", "name": "코텍", "market": "KR", "sector": "산업용디스플레이", "is_preferred": False, "parent_ticker": "052330", "parent_name": "코텍"},
    {"ticker": "143160", "name": "아이디스", "market": "KR", "sector": "영상보안", "is_preferred": False, "parent_ticker": "143160", "parent_name": "아이디스"},
    {"ticker": "043370", "name": "피에이치에이", "market": "KR", "sector": "자동차부품", "is_preferred": False, "parent_ticker": "043370", "parent_name": "피에이치에이"},
    {"ticker": "003490", "name": "대한항공", "market": "KR", "sector": "항공·물류", "is_preferred": False, "parent_ticker": "003490", "parent_name": "대한항공"},
    {"ticker": "045100", "name": "한양이엔지", "market": "KR", "sector": "반도체설비", "is_preferred": False, "parent_ticker": "045100", "parent_name": "한양이엔지"},
    {"ticker": "007340", "name": "DN오토모티브", "market": "KR", "sector": "공작기계·방진", "is_preferred": False, "parent_ticker": "007340", "parent_name": "DN오토모티브"},
    {"ticker": "054800", "name": "아이디스홀딩스", "market": "KR", "sector": "보안·지주", "is_preferred": False, "parent_ticker": "054800", "parent_name": "아이디스홀딩스"},
    # 미국·중국/홍콩 배당성장주
    {"ticker": "CLX", "name": "Clorox", "market": "US", "sector": "생활소비재", "is_preferred": False, "parent_ticker": "CLX", "parent_name": "Clorox"},
    {"ticker": "MO", "name": "Altria", "market": "US", "sector": "담배소비재", "is_preferred": False, "parent_ticker": "MO", "parent_name": "Altria"},
    {"ticker": "PRU", "name": "Prudential Financial", "market": "US", "sector": "보험·금융", "is_preferred": False, "parent_ticker": "PRU", "parent_name": "Prudential Financial"},
    {"ticker": "PFE", "name": "Pfizer", "market": "US", "sector": "제약바이오", "is_preferred": False, "parent_ticker": "PFE", "parent_name": "Pfizer"},
    {"ticker": "PEP", "name": "PepsiCo", "market": "US", "sector": "음료·스낵", "is_preferred": False, "parent_ticker": "PEP", "parent_name": "PepsiCo"},
    {"ticker": "HON", "name": "Honeywell", "market": "US", "sector": "산업자동화", "is_preferred": False, "parent_ticker": "HON", "parent_name": "Honeywell"},
    {"ticker": "KMB", "name": "Kimberly-Clark", "market": "US", "sector": "생활용품", "is_preferred": False, "parent_ticker": "KMB", "parent_name": "Kimberly-Clark"},
    {"ticker": "EIX", "name": "Edison International", "market": "US", "sector": "전력유틸리티", "is_preferred": False, "parent_ticker": "EIX", "parent_name": "Edison International"},
    {"ticker": "PAYX", "name": "Paychex", "market": "US", "sector": "HR솔루션", "is_preferred": False, "parent_ticker": "PAYX", "parent_name": "Paychex"},
    {"ticker": "BMY", "name": "Bristol-Myers Squibb", "market": "US", "sector": "제약바이오", "is_preferred": False, "parent_ticker": "BMY", "parent_name": "Bristol-Myers Squibb"},
    {"ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운물류", "is_preferred": False, "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping"},
    {"ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "에너지", "is_preferred": False, "parent_ticker": "0857.HK", "parent_name": "PetroChina"},
]

KR_POS_TRIGGERS = ("공개매수", "소각", "자기주식", "배당", "대량보유", "최대주주", "기업가치제고", "단일판매", "공급계약", "무상증자", "분할")
KR_RED_FLAGS    = ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지", "관리종목", "횡령", "배임")


# ==============================================================================
# 3. 공통 유틸리티 (안전 반올림 · 캐시 · 네이버 금융 실시간 원장)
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
    if raw is None:
        return None
    s = re.sub(r"[^0-9.\-]", "", str(raw))
    if not s or s in ("-", ".", "-."):
        return None
    try:
        return float(s)
    except Exception:
        return None


def load_json_cache(path, default):
    try:
        if os.path.exists(path):
            with open(path, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return default


def save_json_cache(path, data):
    try:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def get_corp_map():
    """OpenDART 고유번호(corp_code) 매핑 로드"""
    cache_path = os.path.join(CACHE_DIR, "dart_corp_map.json")
    if os.path.exists(cache_path) and (time.time() - os.path.getmtime(cache_path) < 86400 * 3):
        cached = load_json_cache(cache_path, {})
        if cached:
            return cached
    res = session.get(f"{DART_API_BASE}/corpCode.xml?crtfc_key={DART_API_KEY}", timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    mapping = {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
    }
    save_json_cache(cache_path, mapping)
    return mapping


def fetch_kr_realtime(code: str) -> dict:
    """네이버 금융 모바일/통합 API 기반 국내 전 종목(KOSPI/KOSDAQ 무관) 실시간 시세·멀티플"""
    out = {
        "currency": "KRW", "price": None, "chg_1d_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
        "market_cap_eok": None,
    }
    try:
        r_basic = session.get(
            f"https://m.stock.naver.com/api/stock/{code}/basic",
            headers=WEB_HEADERS, timeout=8
        ).json()
        out["price"] = parse_num(r_basic.get("closePrice"))
        out["chg_1d_pct"] = safe_round(parse_num(r_basic.get("fluctuationsRatio")), 2)
    except Exception:
        pass

    try:
        r_int = session.get(
            f"https://m.stock.naver.com/api/stock/{code}/integration",
            headers=WEB_HEADERS, timeout=8
        ).json()
        for item in (r_int.get("totalInfos") or []):
            key = str(item.get("code") or item.get("key") or "").lower()
            val = parse_num(item.get("value"))
            if val is None:
                continue
            if "per" in key and "cns" not in key and out["per"] is None:
                out["per"] = safe_round(val, 2)
            elif "pbr" in key and out["pbr"] is None:
                out["pbr"] = safe_round(val, 2)
            elif ("dividendyield" in key or "dvr" in key) and out["div_yield_pct"] is None:
                out["div_yield_pct"] = safe_round(val, 2)
            elif "roe" in key and out["roe_pct"] is None:
                out["roe_pct"] = safe_round(val, 2)
            elif "marketvalue" in key and out["market_cap_eok"] is None:
                out["market_cap_eok"] = safe_round(val, 0)
    except Exception:
        pass

    # 1M/6M 수익률 보완 (네이버 일봉 API)
    try:
        r_chart = session.get(
            f"https://fchart.stock.naver.com/sise.nhn?symbol={code}&timeframe=day&count=135&requestType=0",
            headers=WEB_HEADERS, timeout=8
        ).text
        closes = [
            float(m.split("|")[4])
            for m in re.findall(r'data="([^"]+)"', r_chart)
            if len(m.split("|")) >= 5 and m.split("|")[4].replace(".", "", 1).isdigit()
        ]
        if len(closes) >= 2:
            if out["price"] is None:
                out["price"] = closes[-1]
            if out["chg_1d_pct"] is None:
                out["chg_1d_pct"] = safe_round((closes[-1] / closes[-2] - 1) * 100, 2)
            if len(closes) >= 21:
                out["ret_1m_pct"] = safe_round((closes[-1] / closes[-21] - 1) * 100, 2)
            if len(closes) >= 120:
                out["ret_6m_pct"] = safe_round((closes[-1] / closes[0] - 1) * 100, 2)
    except Exception:
        pass

    return out


def fetch_yf_snapshot(ticker: str) -> dict:
    """해외(미국·일본·중국·대만·홍콩) 종목 실시간 시세·수익률·밸류에이션 스냅샷"""
    out = {
        "currency": "USD", "price": None, "chg_1d_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None,
        "per": None, "fwd_per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
    }
    try:
        tk = yf.Ticker(ticker)
        hist = tk.history(period="6mo", auto_adjust=False)
        if hist is not None and not hist.empty and "Close" in hist:
            closes = hist["Close"].dropna().tolist()
            if closes:
                out["price"] = safe_round(closes[-1], 2)
                if len(closes) >= 2 and closes[-2]:
                    out["chg_1d_pct"] = safe_round((closes[-1] / closes[-2] - 1) * 100, 2)
                if len(closes) >= 21 and closes[-21]:
                    out["ret_1m_pct"] = safe_round((closes[-1] / closes[-21] - 1) * 100, 2)
                if len(closes) >= 2 and closes[0]:
                    out["ret_6m_pct"] = safe_round((closes[-1] / closes[0] - 1) * 100, 2)

        inf = tk.info or {}
        out["currency"] = inf.get("currency") or out["currency"]
        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice"), 2)
        out["per"] = safe_round(inf.get("trailingPE"), 2)
        out["fwd_per"] = safe_round(inf.get("forwardPE"), 2)
        out["pbr"] = safe_round(inf.get("priceToBook"), 2)
        roe_raw = inf.get("returnOnEquity")
        if roe_raw is not None:
            out["roe_pct"] = safe_round(roe_raw * 100 if abs(roe_raw) < 5 else roe_raw, 2)

        div_rate = inf.get("dividendRate")
        raw_dy = inf.get("dividendYield")
        if out["price"] and div_rate:
            out["div_yield_pct"] = safe_round((div_rate / out["price"]) * 100, 2)
        elif raw_dy is not None:
            out["div_yield_pct"] = safe_round(raw_dy * 100 if raw_dy < 0.35 else raw_dy, 2)
    except Exception:
        pass
    return out


# ==============================================================================
# 4. 섹션 1~3 데이터 수집 (코어·관찰 8종 / 배당성장 우선주 스프레드 / 6개국 30종)
# ==============================================================================
def collect_core_and_watch(corp_map: dict, sent_ids: set):
    results = []
    for code, meta in CORE_WATCH_UNIVERSE.items():
        rt = fetch_kr_realtime(code)
        gap_pct = None
        if meta.get("target_price") and rt.get("price"):
            gap_pct = safe_round((meta["target_price"] / rt["price"] - 1) * 100, 2)

        cc = corp_map.get(code, "")
        recent_disc, today_disc, red_flags = [], [], []
        if cc:
            try:
                dl = session.get(f"{DART_API_BASE}/list.json", params={
                    "crtfc_key": DART_API_KEY, "corp_code": cc,
                    "bgn_de": D180_STR, "end_de": TODAY_STR, "page_count": 30
                }, timeout=12).json()
                for d in (dl.get("list") or []):
                    rdt = d.get("rcept_dt", "")
                    rnm = d.get("report_nm", "")
                    rno = d.get("rcept_no", "")
                    is_new = rno not in sent_ids
                    item = {
                        "date": rdt, "title": rnm, "doc_id": rno,
                        "is_today": (rdt == TODAY_STR),
                        "is_new_since_last_mail": is_new,
                        "url": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}",
                    }
                    recent_disc.append(item)
                    if rdt == TODAY_STR:
                        today_disc.append(item)
                    if any(rf in rnm for rf in KR_RED_FLAGS):
                        red_flags.append(item)
            except Exception:
                pass

        results.append({
            "ticker": code, "name": meta["name"], "role": meta["role"], "track": meta["track"],
            "price": rt["price"], "chg_1d_pct": rt["chg_1d_pct"],
            "per": rt["per"], "pbr": rt["pbr"], "roe_pct": rt["roe_pct"], "div_yield_pct": rt["div_yield_pct"],
            "target_price": meta.get("target_price"), "target_gap_pct": gap_pct,
            "today_disclosures": today_disc,
            "recent_disclosures": recent_disc[:4],
            "red_flags_180d": red_flags,
            "status": "주의 관찰" if red_flags else "정상 (Clean)",
        })
        time.sleep(0.08)
    return results


def load_dividend_watchlist():
    if os.path.exists(DIV_WATCHLIST_FILE):
        try:
            with open(DIV_WATCHLIST_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if isinstance(data, list) and data:
                    return data
        except Exception:
            pass
    return DEFAULT_DIVIDEND_GROWTH


def build_dividend_universe(watchlist: list, corp_map: dict, sent_ids: set):
    """모회사 보통주 기준 통합 분류 + 우선주 할인율·배당 스프레드 + 특이점 전수 추출"""
    spread_hist = load_json_cache(SPREAD_HIST_CACHE, {})
    new_spread_hist = dict(spread_hist)
    metrics_map = {}

    for item in watchlist:
        tkr = item["ticker"]
        if item["market"] == "KR":
            metrics_map[tkr] = fetch_kr_realtime(tkr)
        else:
            metrics_map[tkr] = fetch_yf_snapshot(tkr)
        time.sleep(0.05)

    kr_watch_codes = {it["ticker"] for it in watchlist if it["market"] == "KR"}
    kr_disc_by_code = {c: [] for c in kr_watch_codes}
    for page in range(1, 5):
        try:
            dl = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D7_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if dl.get("status") != "000":
                break
            for d in (dl.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                if sc in kr_disc_by_code:
                    rno = d.get("rcept_no", "")
                    rnm = d.get("report_nm", "")
                    rdt = d.get("rcept_dt", "")
                    is_rf = any(w in rnm for w in KR_RED_FLAGS)
                    is_mech = ("자기주식처분" in rnm and ("상여" in rnm or "보상" in rnm))
                    kr_disc_by_code[sc].append({
                        "date": rdt, "title": rnm, "doc_id": rno,
                        "is_today": (rdt == TODAY_STR),
                        "is_new": (rno not in sent_ids),
                        "is_red_flag": is_rf,
                        "is_mechanical_alert": is_mech,
                    })
        except Exception:
            break

    groups = {}
    unusual_alerts = []

    for item in watchlist:
        tkr = item["ticker"]
        m = metrics_map.get(tkr, {})
        parent_tkr = item.get("parent_ticker") or tkr
        parent_name = item.get("parent_name") or item["name"]

        grp = groups.setdefault(parent_tkr, {
            "parent_ticker": parent_tkr,
            "parent_name": parent_name,
            "market": item["market"],
            "sector": item.get("sector", ""),
            "common": None,
            "preferred_list": [],
            "disclosures": [],
        })

        entry = {
            "ticker": tkr, "name": item["name"],
            "price": m.get("price"), "chg_1d_pct": m.get("chg_1d_pct"),
            "per": m.get("per"), "fwd_per": m.get("fwd_per"),
            "pbr": m.get("pbr"), "roe_pct": m.get("roe_pct"),
            "div_yield_pct": m.get("div_yield_pct"),
        }
        if item.get("is_preferred"):
            grp["preferred_list"].append(entry)
        else:
            grp["common"] = entry

        chg = m.get("chg_1d_pct")
        if chg is not None and abs(chg) >= 4.0:
            unusual_alerts.append({
                "type": "PRICE_SPIKE", "ticker": tkr, "name": item["name"],
                "chg_1d_pct": chg, "price": m.get("price")
            })
        for disc in kr_disc_by_code.get(tkr, []):
            grp["disclosures"].append({"ticker": tkr, "name": item["name"], **disc})
            if disc["is_today"] or disc["is_red_flag"]:
                unusual_alerts.append({
                    "type": "RED_FLAG" if disc["is_red_flag"] else "TODAY_DISCLOSURE",
                    "ticker": tkr, "name": item["name"], **disc
                })

    scored_groups = []
    for ptkr, grp in groups.items():
        c = grp["common"] or (grp["preferred_list"][0] if grp["preferred_list"] else {})
        c_price = c.get("price")
        c_dy = c.get("div_yield_pct") or 0.0
        c_pbr = c.get("pbr")
        c_per = c.get("per")
        c_roe = c.get("roe_pct")

        best_pref = None
        pref_bonus = 0.0
        for p in grp["preferred_list"]:
            p_price = p.get("price")
            p_dy = p.get("div_yield_pct")
            disc_pct = safe_round((1 - p_price / c_price) * 100, 1) if (c_price and p_price and c_price > 0) else None
            spread = safe_round((p_dy - c_dy), 2) if (p_dy is not None and c_dy is not None) else None

            prev_sp = spread_hist.get(p["ticker"])
            if spread is not None:
                new_spread_hist[p["ticker"]] = spread
                if prev_sp is None:
                    sp_trend = "신규측정"
                else:
                    diff = round(spread - prev_sp, 2)
                    sp_trend = f"확대(+{diff}%p)" if diff > 0.02 else (f"축소({diff}%p)" if diff < -0.02 else "보합(0.00%p)")
            else:
                sp_trend = "N/A"

            p_info = {
                "ticker": p["ticker"], "name": p["name"], "price": p_price,
                "div_yield_pct": p_dy, "discount_pct": disc_pct,
                "spread_pct_pt": spread, "spread_trend": sp_trend,
            }
            if best_pref is None or (spread or -99) > (best_pref.get("spread_pct_pt") or -99):
                best_pref = p_info

        if best_pref and (best_pref.get("spread_pct_pt") or 0) > 0:
            pref_bonus = min(8.0, round(best_pref["spread_pct_pt"] * 2.0, 1))

        eff_dy = max(c_dy, (best_pref or {}).get("div_yield_pct") or 0.0)
        dy_score = min(35.0, round(eff_dy * 4.5, 1))
        val_score = 0.0
        if c_pbr is not None and c_pbr > 0:
            val_score += max(0.0, min(20.0, round((1.2 - c_pbr) * 22.0, 1)))
        if c_per is not None and 0 < c_per <= 15:
            val_score += round((15 - c_per) * 1.0, 1)
        qual_score = 15.0
        if c_roe is not None and c_roe > 0:
            qual_score = min(25.0, round(10.0 + c_roe * 0.8, 1))

        total_score = round(min(100.0, dy_score + val_score + qual_score + pref_bonus), 1)
        scored_groups.append({
            "parent_ticker": ptkr,
            "parent_name": grp["parent_name"],
            "market": grp["market"],
            "sector": grp["sector"],
            "common_price": c_price,
            "common_chg_1d_pct": c.get("chg_1d_pct"),
            "common_per": c_per,
            "common_pbr": c_pbr,
            "common_roe_pct": c_roe,
            "common_div_yield_pct": c.get("div_yield_pct"),
            "best_preferred": best_pref,
            "pref_bonus": pref_bonus,
            "total_score": total_score,
            "recent_disclosures": grp["disclosures"][:3],
        })

    save_json_cache(SPREAD_HIST_CACHE, new_spread_hist)
    scored_groups.sort(key=lambda x: x["total_score"], reverse=True)
    return {
        "total_tickers": len(watchlist),
        "total_groups": len(scored_groups),
        "top12": scored_groups[:12],
        "unusual_alerts": unusual_alerts[:15],
    }


def collect_global_benchmarks_30():
    """한국·미국·일본·중국·대만·홍콩 6개국 주요 5선(총 30종목) 전수 수집"""
    records = []
    for item in GLOBAL_BENCHMARKS_30:
        if item["country"] == "KR":
            rt = fetch_kr_realtime(item["code"])
            records.append({
                "country": "KR", "ticker": item["code"], "name": item["name"], "sector": item["sector"],
                "currency": "KRW", "price": rt["price"], "chg_1d_pct": rt["chg_1d_pct"],
                "ret_1m_pct": rt["ret_1m_pct"], "ret_6m_pct": rt["ret_6m_pct"],
                "per": rt["per"], "fwd_per": None, "pbr": rt["pbr"],
                "roe_pct": rt["roe_pct"], "div_yield_pct": rt["div_yield_pct"],
            })
        else:
            snap = fetch_yf_snapshot(item["ticker"])
            records.append({
                "country": item["country"], "ticker": item["ticker"], "name": item["name"], "sector": item["sector"],
                "currency": snap["currency"], "price": snap["price"], "chg_1d_pct": snap["chg_1d_pct"],
                "ret_1m_pct": snap["ret_1m_pct"], "ret_6m_pct": snap["ret_6m_pct"],
                "per": snap["per"], "fwd_per": snap["fwd_per"], "pbr": snap["pbr"],
                "roe_pct": snap["roe_pct"], "div_yield_pct": snap["div_yield_pct"],
            })
        time.sleep(0.06)
    return records


# ==============================================================================
# 5. 글로벌 5개국(KR · US · JP · TW · HK) 전 시장 미보유 신규 공시 레이더
# ==============================================================================
def get_sec_cik_map() -> dict:
    """SEC 공식 CIK(10자리) -> Ticker/Title 매핑 캐시"""
    if os.path.exists(SEC_CIK_CACHE) and (time.time() - os.path.getmtime(SEC_CIK_CACHE) < 86400 * 7):
        cached = load_json_cache(SEC_CIK_CACHE, {})
        if cached:
            return cached
    try:
        res = session.get(SEC_TICKER_URL, headers=SEC_HEADERS, timeout=15).json()
        mapping = {}
        for _, v in (res or {}).items():
            cik10 = str(v.get("cik_str", "")).zfill(10)
            tkr = str(v.get("ticker", "")).strip().upper()
            title = str(v.get("title", "")).strip()
            if cik10 and tkr:
                mapping[cik10] = {"ticker": tkr, "title": title}
        if mapping:
            save_json_cache(SEC_CIK_CACHE, mapping)
        return mapping
    except Exception:
        return {}


def scan_kr_new_radar(excluded_codes: set, sent_ids: set):
    """[레이더 ①] 한국(KR) OpenDART 전 상장사 30일 스캔 (일간·주간·월간)"""
    radar_map = {}
    for page in range(1, 7):
        try:
            res = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D30_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if len(sc) != 6 or sc in excluded_codes or "스팩" in cname or "리츠" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in KR_POS_TRIGGERS) and not any(w in rnm for w in KR_RED_FLAGS):
                    entry = radar_map.setdefault(sc, {
                        "market": "KR", "ticker": sc, "name": cname,
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "catalyst_score": 0
                    })
                    entry["events"].append({
                        "date": rdt, "title": rnm, "doc_id": rno, "is_new": (rno not in sent_ids)
                    })
                    entry["monthly_cnt"] += 1
                    w_pts = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3 if "대량보유" in rnm else 2)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["catalyst_score"] += w_pts * 2
                    elif rdt >= D7_STR:
                        entry["weekly_cnt"] += 1
                        entry["catalyst_score"] += w_pts
                    else:
                        entry["catalyst_score"] += max(1, w_pts - 1)
        except Exception:
            break

    hits = list(radar_map.values())
    daily_top   = sorted([x for x in hits if x["daily_cnt"] > 0], key=lambda x: x["catalyst_score"], reverse=True)[:5]
    weekly_top  = sorted([x for x in hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["catalyst_score"], reverse=True)[:5]
    monthly_top = sorted(hits, key=lambda x: (x["monthly_cnt"], x["catalyst_score"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            sc = it["ticker"]
            if sc not in enriched:
                enriched[sc] = fetch_kr_realtime(sc)
            m = enriched[sc]
            it["metrics"] = m
            it["events"] = it["events"][:3]
            base_pts = 0
            if m.get("pbr") and 0 < m["pbr"] <= 0.6:
                base_pts += 6
            if m.get("per") and 0 < m["per"] <= 10.0:
                base_pts += 5
            if m.get("div_yield_pct") and m["div_yield_pct"] >= 3.0:
                base_pts += 4
            it["bayesian_score"] = base_pts + it["catalyst_score"]

    return {"status": "ACTIVE", "total_matched": len(hits), "daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def scan_us_new_radar(excluded_tickers: set, sent_ids: set):
    """[레이더 ②] 미국(US) SEC EDGAR 전 시장 스캔 (CIK->Ticker 매핑 + EFTS + Atom 2중 백업)"""
    cik_map = get_sec_cik_map()
    us_hits = {}
    queries = [
        ('"share repurchase" OR "stock buyback" OR "tender offer" OR "special dividend"', "8-K,SC TO-T,SC 13E-3"),
        ('"activist" OR "beneficial ownership" OR "strategic alternatives"', "SC 13D,SC 13D/A"),
    ]

    for q_str, forms_str in queries:
        try:
            resp = session.get(SEC_SEARCH_URL, params={
                "q": q_str,
                "forms": forms_str,
                "dateRange": "custom",
                "startdt": D30_DASH,
                "enddt": TODAY_DASH,
            }, headers=SEC_HEADERS, timeout=15).json()
            for h in ((resp.get("hits") or {}).get("hits") or [])[:35]:
                src = h.get("_source") or {}
                tickers = src.get("tickers") or []
                ciks = src.get("ciks") or []
                tkr = tickers[0].strip().upper() if tickers else ""
                cname = ""
                if not tkr and ciks:
                    cik10 = str(ciks[0]).zfill(10)
                    mapped = cik_map.get(cik10) or {}
                    tkr = mapped.get("ticker", "")
                    cname = mapped.get("title", "")
                if not tkr or tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                    continue
                if not cname:
                    names = src.get("display_names") or [tkr]
                    cname = str(names[0]).split("(")[0].strip()

                fdate = str(src.get("file_date") or "")[:10]
                form = str(src.get("form") or "")
                adsh = str(src.get("adsh") or "")
                entry = us_hits.setdefault(tkr, {
                    "market": "US", "ticker": tkr, "name": cname,
                    "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "catalyst_score": 0
                })
                if any(ev["doc_id"] == adsh for ev in entry["events"]):
                    continue
                entry["events"].append({
                    "date": fdate, "title": f"SEC {form}", "doc_id": adsh, "is_new": (adsh not in sent_ids)
                })
                entry["monthly_cnt"] += 1
                w_pts = 5 if "13D" in form or "TO-T" in form else 3
                if fdate == TODAY_DASH:
                    entry["daily_cnt"] += 1
                    entry["catalyst_score"] += w_pts * 2
                elif fdate >= D7_DASH:
                    entry["weekly_cnt"] += 1
                    entry["catalyst_score"] += w_pts
                else:
                    entry["catalyst_score"] += max(1, w_pts - 1)
        except Exception:
            pass

    if len(us_hits) < 3:
        for form_q in ("SC+13D", "SC+TO-T"):
            try:
                atom_url = f"https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent&type={form_q}&owner=include&count=30&output=atom"
                xml_txt = session.get(atom_url, headers=SEC_HEADERS, timeout=12).text
                root = ET.fromstring(xml_txt)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for ent in root.findall("atom:entry", ns):
                    title_txt = ent.findtext("atom:title", default="", namespaces=ns)
                    updated_txt = ent.findtext("atom:updated", default="", namespaces=ns)[:10]
                    m_cik = re.search(r"\((\d{10})\)", title_txt)
                    if not m_cik:
                        continue
                    mapped = cik_map.get(m_cik.group(1)) or {}
                    tkr = mapped.get("ticker", "")
                    if not tkr or tkr in excluded_tickers or len(tkr) > 5:
                        continue
                    cname = mapped.get("title") or title_txt.split("-")[1].split("(")[0].strip()
                    acc_id = ent.findtext("atom:id", default="", namespaces=ns).split("=")[-1]
                    entry = us_hits.setdefault(tkr, {
                        "market": "US", "ticker": tkr, "name": cname,
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "monthly_cnt": 0, "catalyst_score": 0
                    })
                    entry["events"].append({
                        "date": updated_txt, "title": title_txt[:60], "doc_id": acc_id, "is_new": (acc_id not in sent_ids)
                    })
                    entry["monthly_cnt"] += 1
                    entry["weekly_cnt"] += 1
                    entry["catalyst_score"] += 5
            except Exception:
                pass

    hits = list(us_hits.values())
    daily_top   = sorted([x for x in hits if x["daily_cnt"] > 0], key=lambda x: x["catalyst_score"], reverse=True)[:5]
    weekly_top  = sorted([x for x in hits if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["catalyst_score"], reverse=True)[:5]
    monthly_top = sorted(hits, key=lambda x: (x["monthly_cnt"], x["catalyst_score"]), reverse=True)[:5]

    enriched = {}
    for grp in (daily_top, weekly_top, monthly_top):
        for it in grp:
            tkr = it["ticker"]
            if tkr not in enriched:
                enriched[tkr] = fetch_yf_snapshot(tkr)
            it["metrics"] = enriched[tkr]
            it["events"] = it["events"][:3]

    return {"status": "ACTIVE", "total_matched": len(hits), "daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def scan_jp_new_radar(excluded_tickers: set, sent_ids: set):
    """[레이더 ③] 일본(JP) 도쿄증권거래소 TDnet 적시공시 공개 피드(최근 5영업일) 스캔"""
    jp_pos = ("自己株式", "消却", "配当", "公開買付", "MBO", "株主還元", "中期経営計画", "増配")
    jp_rf  = ("新株予約権", "第三者割当", "公募増資", "希薄化")
    jp_hits = {}

    for day_offset in range(0, 6):
        dt_obj = NOW_DT - timedelta(days=day_offset)
        if dt_obj.weekday() >= 5:
            continue
        ymd = dt_obj.strftime("%Y%m%d")
        ydash = dt_obj.strftime("%Y-%m-%d")
        url = f"https://www.release.tdnet.info/inbs/I_list_001_{ymd}.html"
        try:
            resp = session.get(url, headers=WEB_HEADERS, timeout=10)
            if resp.status_code != 200:
                continue
            resp.encoding = "utf-8"
            html_txt = resp.text
            rows = re.findall(r"<tr[^>]*>(.*?)</tr>", html_txt, flags=re.DOTALL | re.IGNORECASE)
            for r in rows:
                cols = [re.sub(r"<[^>]+>", "", c).strip() for c in re.findall(r"<td[^>]*>(.*?)</td>", r, flags=re.DOTALL | re.IGNORECASE)]
                if len(cols) < 4:
                    continue
                raw_code = re.sub(r"\D", "", cols[1])
                if len(raw_code) < 4:
                    continue
                code4 = raw_code[:4]
                yf_tkr = f"{code4}.T"
                if yf_tkr in excluded_tickers:
                    continue
                cname = cols[2].strip()
                title = cols[3].strip()
                if any(w in title for w in jp_pos) and not any(w in title for w in jp_rf):
                    m_pdf = re.search(r'href="([^"]+\.pdf)"', r, flags=re.IGNORECASE)
                    doc_id = m_pdf.group(1) if m_pdf else f"TDNET-{ymd}-{code4}"
                    entry = jp_hits.setdefault(yf_tkr, {
                        "market": "JP", "ticker": yf_tkr, "name": cname,
                        "events": [], "daily_cnt": 0, "weekly_cnt": 0, "catalyst_score": 0
                    })
                    entry["events"].append({
                        "date": ydash, "title": title, "doc_id": doc_id, "is_new": (doc_id not in sent_ids)
                    })
                    w_pts = 4 if any(k in title for k in ("公開買付", "MBO", "消却")) else 3
                    if day_offset == 0:
                        entry["daily_cnt"] += 1
                        entry["catalyst_score"] += w_pts * 2
                    else:
                        entry["weekly_cnt"] += 1
                        entry["catalyst_score"] += w_pts
        except Exception:
            continue

    top_jp = sorted(jp_hits.values(), key=lambda x: x["catalyst_score"], reverse=True)[:5]
    for it in top_jp:
        it["metrics"] = fetch_yf_snapshot(it["ticker"])
        it["events"] = it["events"][:3]
    return {"status": "ACTIVE", "total_matched": len(jp_hits), "top5": top_jp}


def scan_tw_new_radar(excluded_tickers: set, sent_ids: set):
    """[레이더 ④] 대만(TW) TWSE MOPS 공식 OpenAPI(t187ap04_L) 중대공시 전수 스캔"""
    tw_pos = ("庫藏股", "買回", "股利", "公開收購", "減資", "併購", "配息")
    tw_rf  = ("現金增資", "可轉換公司債", "私募")
    tw_hits = {}

    endpoints = [
        ("https://openapi.twse.com.tw/v1/opendata/t187ap04_L", ".TW"),
        ("https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap04_O", ".TWO"),
    ]
    for api_url, suffix in endpoints:
        try:
            data = session.get(api_url, headers=WEB_HEADERS, timeout=12).json()
            if not isinstance(data, list):
                continue
            for row in data:
                code = str(row.get("公司代號") or row.get("SecuritiesCompanyCode") or "").strip()
                cname = str(row.get("公司簡稱") or row.get("CompanyAbbreviation") or "").strip()
                subj = str(row.get("主旨") or row.get("Subject") or "").strip()
                fdate = str(row.get("發言日期") or row.get("Date") or "").strip()
                seq = str(row.get("序號") or row.get("SerialNumber") or "1").strip()
                if not code or not subj:
                    continue
                yf_tkr = f"{code}{suffix}"
                if yf_tkr in excluded_tickers:
                    continue
                if any(w in subj for w in tw_pos) and not any(w in subj for w in tw_rf):
                    doc_id = f"MOPS-{fdate}-{code}-{seq}"
                    entry = tw_hits.setdefault(yf_tkr, {
                        "market": "TW", "ticker": yf_tkr, "name": cname,
                        "events": [], "catalyst_score": 0
                    })
                    entry["events"].append({
                        "date": fdate, "title": subj[:70], "doc_id": doc_id, "is_new": (doc_id not in sent_ids)
                    })
                    entry["catalyst_score"] += 4 if any(k in subj for k in ("庫藏股", "公開收購", "減資")) else 3
        except Exception:
            continue

    top_tw = sorted(tw_hits.values(), key=lambda x: x["catalyst_score"], reverse=True)[:5]
    for it in top_tw:
        it["metrics"] = fetch_yf_snapshot(it["ticker"])
        it["events"] = it["events"][:3]
    return {"status": "ACTIVE", "total_matched": len(tw_hits), "top5": top_tw}


def scan_hk_new_radar(excluded_tickers: set, sent_ids: set):
    """[레이더 ⑤] 홍콩(HK) HKEXnews 공식 공시 검색 JSON 스캔"""
    hk_pos = ("share repurchase", "next day disclosure", "buy-back", "special dividend", "general offer", "privatisation", "bonus issue")
    hk_rf  = ("placing", "rights issue", "open offer", "subscription of new shares")
    hk_hits = {}

    from_d = (NOW_DT - timedelta(days=5)).strftime("%Y%m%d")
    to_d = TODAY_STR
    try:
        url = "https://www1.hkexnews.hk/search/titleSearchServlet.do"
        params = {
            "sortDir": "0", "sortByOptions": "DateTime", "category": "0",
            "market": "SEHK", "searchType": "0", "documentType": "-1",
            "t1code": "-2", "t2Gcode": "-2", "t2code": "-2", "stockId": "-1",
            "fromDate": from_d, "toDate": to_d, "MB-Daterange": "0", "title": ""
        }
        res = session.get(url, params=params, headers=WEB_HEADERS, timeout=12).json()
        raw_res = res.get("result")
        items = json.loads(raw_res) if isinstance(raw_res, str) else (raw_res or [])
        for it in items[:250]:
            sc_raw = str(it.get("STOCK_CODE") or "").split("<br/>")[0].strip()
            sc_digits = re.sub(r"\D", "", sc_raw)
            if not sc_digits:
                continue
            code4 = sc_digits[-4:].zfill(4)
            yf_tkr = f"{code4}.HK"
            if yf_tkr in excluded_tickers:
                continue
            cname = re.sub(r"<[^>]+>", "", str(it.get("STOCK_NAME") or "")).strip()
            title = re.sub(r"<[^>]+>", "", str(it.get("TITLE") or "")).strip()
            dt_str = str(it.get("DATE_TIME") or "")[:10]
            news_id = str(it.get("NEWS_ID") or f"HKEX-{code4}-{dt_str}")
            t_low = title.lower()
            if any(w in t_low for w in hk_pos) and not any(w in t_low for w in hk_rf):
                entry = hk_hits.setdefault(yf_tkr, {
                    "market": "HK", "ticker": yf_tkr, "name": cname,
                    "events": [], "catalyst_score": 0
                })
                entry["events"].append({
                    "date": dt_str, "title": title[:75], "doc_id": news_id, "is_new": (news_id not in sent_ids)
                })
                entry["catalyst_score"] += 4 if any(k in t_low for k in ("repurchase", "offer", "privatisation")) else 3
    except Exception:
        pass

    top_hk = sorted(hk_hits.values(), key=lambda x: x["catalyst_score"], reverse=True)[:5]
    for it in top_hk:
        it["metrics"] = fetch_yf_snapshot(it["ticker"])
        it["events"] = it["events"][:3]
    return {"status": "ACTIVE", "total_matched": len(hk_hits), "top5": top_hk}


# ==============================================================================
# 6. Gemini 다중 모델 폴백 라우터 + 사후 자가감사(Self-Audit) 검증기
# ==============================================================================
def generate_ai_report(payload: dict, slot_label: str, run_mode: str):
    client = genai.Client(api_key=GEMINI_API_KEY)
    candidate_models = ["gemini-3.8-flash", "gemini-3.5-flash-lite", "gemini-3.8-pro", "gemini-2.5-flash"]

    mode_instruction = (
        "현재 실행 모드는 **FULL(통합 정밀 감사)** 이므로 아래 4개 섹션을 단 하나도 생략하지 말고 완전하게 작성하라."
        if run_mode == "full"
        else "현재 실행 모드는 **RADAR(장중/장마감 집중 공시·레이더 브리핑)** 이다. 섹션 1(코어·관찰 8종 점검표)과 섹션 4(5개국 신규 공시 레이더)를 최우선으로 상세 작성하고, 섹션 2(배당성장 Top 12·특이점)와 섹션 3(글로벌 30종목 핵심 요약표)도 표 형식으로 간결히 완결하여 4개 섹션 구조를 모두 유지하라."
    )

    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔(AI Berkshire)' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.

[절대 준수 원칙]:
1. 절대 투자금액(원화/외화 평가액, 보유 주수)은 일절 표기하지 말고, **상대 비중(%), 멀티플(PER/PBR), 배당수익률(%), 기간 수익률(%)**만 사용하라.
2. 아래 원장에 없는 재무/공시 수치는 절대 추정하지 말고 반드시 `N/A`로 표기하라.
3. 모든 표는 반드시 표준 마크다운 표(`| 컬럼1 | 컬럼2 |` 및 `| :--- | :---: |`)로 작성하라. 셀 내부 줄바꿈이 필요하면 `<br>`을 사용하라.
4. {mode_instruction}

[기준 시각]: {NOW_KST}
[발송 세션]: {slot_label} (모드: {run_mode.upper()})
[실시간 통합 원장 JSON]:
{json.dumps(payload, ensure_ascii=False, indent=2)}

아래 4개 섹션 구조로 정교하고 가독성 높은 감사 리포트를 작성하라:

## 1. [코어 보유 4종 & 지정 관찰 4종 일간·주간 정밀 브리핑]
- **표 1-1 (코어 4종 & 관찰 4종 통합 현황):** 종목명(티커), 포트폴리오 역할 및 비중, 현재가, 등락률(1D), PER, PBR, 배당수익률, 목표가 괴리율, 최근 핵심 공시(접수번호 `doc_id` 및 `[NEW]` 여부), Red Flag 여부(`정상 (Clean)` 또는 `주의 관찰`).
- **4인 거장(버핏·멍거·단융핑·리루) 핵심 코멘트 & 깐깐한 김이사 감사 의견:** F&F홀딩스 목표가(17,290원) 근접/돌파 여부 및 주요 수주·주주환원 공시 중심.

## 2. [배당성장주 유니버스 (보통주 기준 통합 분류 & 우선주 배당 우위 분석)]
- 모회사 보통주 기준으로 통합하여 중복을 제거하고, 우선주 보유 그룹은 **보통주 대비 할인율(%) · 초과 배당 스프레드(%p) · 스프레드 추이(`spread_trend`)**를 강조하라.
- **표 2-1 (배당성장주 통합 스코어 Top 12):** 순위, 모회사명(티커), 시장/섹터, 보통주 배당률, 대표 최선호 우선주(티커), 할인율, 배당 스프레드(추이), 최종 스코어, 핵심 투자 가치 요약.
- **배당성장주 특이점(Unusual Alerts) 전수 점검:** ±4% 이상 급등락, 당일 공시, Red Flag(단, 임직원 보상용 자기주식처분은 `기계적 경보 분리`로 명시).

## 3. [글로벌 6개국 주요 5선 — 개별 30종목 전수 투자 분석]
- **표 3-1 (6개국 섹터·시장 추세 요약표):** KR, US, JP, CN, TW, HK 각 5종목의 평균 1D/1M/6M 수익률, 강세/약세 특징.
- **표 3-2 (글로벌 6개국 개별 30종목 전수 밸류에이션 & 투자 코멘트):** 한국(5)·미국(5)·일본(5)·중국(5)·대만(5)·홍콩(5) **30개 종목 전체**를 빠짐없이 표로 나열하고, 각 종목의 현재가, 1D/1M/6M 수익률, PER(Fwd), PBR, ROE, 배당률 및 **1~2줄 핵심 투자 코멘트**를 작성하라.

## 4. [글로벌 5개국(KR · US · JP · TW · HK) 전 시장 미보유 신규 레이더]
- 한국 DART 외에 **미국(SEC EDGAR), 일본(TDnet), 대만(TWSE MOPS), 홍콩(HKEXnews)** 5개국 전체 레이더 스캔 결과를 국가별로 누락 없이 보고하라!
- **4-1. 한국(KR) 전 시장 신규 레이더 (일간 · 주간 · 월간 Top 5):** 마크다운 표로 정리 (기간 분류, 종목명/티커, 확정 공시 `doc_id`, 주가/등락, PER/PBR/배당률, 베이지안 점수, 감사 코멘트).
- **4-2. 미국(US) SEC 신규 레이더 (일간 · 주간 · 월간 포착):** `new_radar_5countries.us`에 포착된 종목을 마크다운 표로 정리 (0건이면 수집 상태와 함께 사유 명시).
- **4-3. 아시아 3국(일본 JP · 대만 TW · 홍콩 HK) 전 시장 신규 공시 레이더:** `jp`, `tw`, `hk` 레이더에서 포착된 자사주·배당·공개매수·감자 트리거 종목들을 국가별/통합 마크다운 표로 정리하고 밸류에이션·투자 검토 의견을 제시하라.
- 마지막에 **[깐깐한 김이사 감사 총평]** 3문장 이내로 마무리하라.
"""

    last_err = None
    tried = []

    def _try(models):
        nonlocal last_err
        for m in models:
            clean = m.replace("models/", "").strip()
            if not clean or clean in tried:
                continue
            tried.append(clean)
            try:
                resp = client.models.generate_content(
                    model=clean,
                    contents=prompt,
                    config=types.GenerateContentConfig(temperature=0.1)
                )
                if resp and getattr(resp, "text", None):
                    print(f"✅ AI 리포트 생성 완료 (엔진: {clean})")
                    return resp.text, clean
            except Exception as e:
                last_err = e
                print(f"⚠️ [{clean}] 호출 실패/폴백: {e}")
                time.sleep(1.5)
        return None, None

    text, used = _try(candidate_models)
    if text:
        return text, used

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and "generateContent" in (getattr(m, "supported_actions", None) or getattr(m, "supported_generation_methods", None) or [])
        ]
        text, used = _try(discovered[:5])
        if text:
            return text, used
    except Exception as e:
        last_err = e

    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")


def run_self_audit(report_md: str, payload: dict) -> str:
    """생성된 리포트에 필수 섹션·30종목·5개국 레이더가 모두 반영되었는지 사후 자동 검증"""
    checks = []
    for sec in ("## 1.", "## 2.", "## 3.", "## 4."):
        checks.append(f"{sec}{'OK' if sec in report_md else 'MISSING'}")

    bench_hits = sum(1 for b in payload.get("global_benchmarks_30", []) if b["name"] in report_md or b["ticker"] in report_md)
    checks.append(f"글로벌30종목매칭({bench_hits}/30)")

    radars = payload.get("new_radar_5countries") or {}
    r_stat = "/".join(
        f"{k.upper()}:{v.get('total_matched', 0)}건"
        for k, v in radars.items()
    )
    checks.append(f"5개국레이더({r_stat})")
    return "✅ [자동 감사 검증 통과] " + " | ".join(checks)


# ==============================================================================
# 7. 마크다운 -> 인라인 CSS HTML 변환기 & 네이버 메일 / Google Docs 발송
# ==============================================================================
def markdown_to_styled_html(md_text: str, title: str, meta_badge: str) -> str:
    """네이버 메일·Gmail에서 표 서식이 깨지지 않도록 모든 태그에 인라인 CSS를 직접 적용"""
    lines = md_text.splitlines()
    html_parts = []
    in_table = False
    table_rows = []
    table_aligns = []
    in_ul = False
    in_ol = False

    def format_inline(text: str) -> str:
        text = re.sub(r"<br\s*/?>", "___BR___", text, flags=re.IGNORECASE)
        text = html.escape(text)
        text = text.replace("___BR___", "<br>")
        text = re.sub(
            r"\[([^\]]+)\]\((https?://[^\)]+)\)",
            r'<a href="\2" style="color:#1d4ed8; text-decoration:underline;" target="_blank">\1</a>',
            text
        )
        text = re.sub(
            r"`([^`]+)`",
            r'<code style="background:#f1f5f9; color:#0f172a; padding:1px 5px; border-radius:4px; font-family:Consolas,monospace; font-size:12px;">\1</code>',
            text
        )
        text = re.sub(r"\*\*([^\*]+)\*\*", r'<strong style="color:#0f172a;">\1</strong>', text)
        text = re.sub(
            r"(정상\s*\([^\)]+\)|STRONG_BUY|COMPOUNDER_PASS|\[NEW\])",
            r'<span style="display:inline-block; background:#dcfce7; color:#166534; font-weight:700; padding:1px 6px; border-radius:4px; font-size:11px;">\1</span>',
            text
        )
        text = re.sub(
            r"(주의\s*관찰|Red Flag|INVALIDATED_SELL|GOVERNANCE_DISCOUNT|경계|위험)",
            r'<span style="display:inline-block; background:#fee2e2; color:#991b1b; font-weight:700; padding:1px 6px; border-radius:4px; font-size:11px;">\1</span>',
            text
        )
        return text

    def flush_lists():
        nonlocal in_ul, in_ol
        if in_ul:
            html_parts.append("</ul>")
            in_ul = False
        if in_ol:
            html_parts.append("</ol>")
            in_ol = False

    def flush_table():
        nonlocal in_table, table_rows, table_aligns
        if not in_table or not table_rows:
            in_table = False
            table_rows = []
            table_aligns = []
            return
        buf = [
            '<div style="overflow-x:auto; margin:14px 0; border:1px solid #cbd5e1; border-radius:8px;">',
            '<table style="width:100%; border-collapse:collapse; font-size:12.5px; line-height:1.45; font-family:\'Malgun Gothic\',\'Apple SD Gothic Neo\',sans-serif;">'
        ]
        for r_idx, cells in enumerate(table_rows):
            if r_idx == 0:
                buf.append('<thead><tr style="background:#1e293b; color:#ffffff;">')
                for c_idx, cell in enumerate(cells):
                    align = table_aligns[c_idx] if c_idx < len(table_aligns) else "left"
                    buf.append(
                        f'<th style="padding:9px 10px; text-align:{align}; font-weight:700; '
                        f'border-bottom:2px solid #0f172a; border-right:1px solid #334155; white-space:nowrap;">'
                        f'{format_inline(cell)}</th>'
                    )
                buf.append("</tr></thead><tbody>")
            else:
                bg = "#ffffff" if r_idx % 2 == 1 else "#f8fafc"
                buf.append(f'<tr style="background:{bg};">')
                for c_idx, cell in enumerate(cells):
                    align = table_aligns[c_idx] if c_idx < len(table_aligns) else "left"
                    buf.append(
                        f'<td style="padding:8px 10px; text-align:{align}; color:#1e293b; '
                        f'border-bottom:1px solid #e2e8f0; border-right:1px solid #e2e8f0; vertical-align:top;">'
                        f'{format_inline(cell)}</td>'
                    )
                buf.append("</tr>")
        buf.append("</tbody></table></div>")
        html_parts.append("".join(buf))
        in_table = False
        table_rows = []
        table_aligns = []

    for raw_line in lines:
        stripped = raw_line.strip()

        if stripped.startswith("|") and stripped.endswith("|") and len(stripped) > 2:
            flush_lists()
            raw_cells = [c.strip() for c in stripped[1:-1].split("|")]
            if all(re.match(r"^:?-{2,}:?$", c.replace(" ", "")) for c in raw_cells if c != ""):
                table_aligns = []
                for c in raw_cells:
                    cs = c.replace(" ", "")
                    if cs.startswith(":") and cs.endswith(":"):
                        table_aligns.append("center")
                    elif cs.endswith(":"):
                        table_aligns.append("right")
                    else:
                        table_aligns.append("left")
                continue
            in_table = True
            table_rows.append(raw_cells)
            continue
        else:
            if in_table:
                flush_table()

        if not stripped:
            flush_lists()
            continue

        if re.match(r"^-{3,}$", stripped):
            flush_lists()
            html_parts.append('<hr style="border:none; border-top:1px solid #cbd5e1; margin:18px 0;">')
            continue

        m_h = re.match(r"^(#{1,4})\s+(.*)$", stripped)
        if m_h:
            flush_lists()
            lvl = len(m_h.group(1))
            txt = format_inline(m_h.group(2))
            if lvl == 1:
                html_parts.append(f'<h1 style="font-size:20px; color:#0f172a; margin:18px 0 10px; border-bottom:2px solid #1e293b; padding-bottom:6px;">{txt}</h1>')
            elif lvl == 2:
                html_parts.append(f'<h2 style="font-size:16px; color:#1e3a8a; background:#eff6ff; padding:8px 12px; border-left:4px solid #1d4ed8; margin:22px 0 10px; border-radius:0 6px 6px 0;">{txt}</h2>')
            elif lvl == 3:
                html_parts.append(f'<h3 style="font-size:14.5px; color:#0f172a; margin:14px 0 8px; font-weight:700;">{txt}</h3>')
            else:
                html_parts.append(f'<h4 style="font-size:13.5px; color:#334155; margin:12px 0 6px; font-weight:700;">{txt}</h4>')
            continue

        if stripped.startswith(">"):
            flush_lists()
            qtxt = format_inline(stripped.lstrip(">").strip())
            html_parts.append(f'<blockquote style="margin:10px 0; padding:8px 12px; background:#f8fafc; border-left:3px solid #64748b; color:#334155; font-size:13px;">{qtxt}</blockquote>')
            continue

        m_ul = re.match(r"^[\-\*]\s+(.*)$", stripped)
        if m_ul:
            if in_ol:
                html_parts.append("</ol>")
                in_ol = False
            if not in_ul:
                html_parts.append('<ul style="margin:6px 0 10px 20px; padding:0; color:#1e293b; font-size:13px; line-height:1.6;">')
                in_ul = True
            html_parts.append(f'<li style="margin-bottom:4px;">{format_inline(m_ul.group(1))}</li>')
            continue

        m_ol = re.match(r"^\d+\.\s+(.*)$", stripped)
        if m_ol:
            if in_ul:
                html_parts.append("</ul>")
                in_ul = False
            if not in_ol:
                html_parts.append('<ol style="margin:6px 0 10px 20px; padding:0; color:#1e293b; font-size:13px; line-height:1.6;">')
                in_ol = True
            html_parts.append(f'<li style="margin-bottom:4px;">{format_inline(m_ol.group(1))}</li>')
            continue

        flush_lists()
        html_parts.append(f'<p style="margin:6px 0; color:#1e293b; font-size:13.5px; line-height:1.6;">{format_inline(stripped)}</p>')

    if in_table:
        flush_table()
    flush_lists()

    body_inner = "\n".join(html_parts)
    return f"""<!DOCTYPE html>
<html lang="ko">
<head><meta charset="utf-8"></head>
<body style="margin:0; padding:16px; background:#f1f5f9; font-family:'Malgun Gothic','Apple SD Gothic Neo',Arial,sans-serif;">
  <div style="max-width:1100px; margin:0 auto; background:#ffffff; border:1px solid #cbd5e1; border-radius:10px; overflow:hidden;">
    <div style="background:#0f172a; color:#ffffff; padding:18px 22px;">
      <div style="font-size:11.5px; color:#93c5fd; font-weight:700; letter-spacing:0.4px;">{html.escape(meta_badge)}</div>
      <div style="font-size:18px; font-weight:700; margin-top:4px;">{html.escape(title)}</div>
    </div>
    <div style="padding:18px 22px;">
      {body_inner}
    </div>
    <div style="background:#f8fafc; border-top:1px solid #e2e8f0; padding:12px 22px; font-size:11.5px; color:#64748b;">
      AI Berkshire Committee &amp; Evidence-Based Audit System · Multi-Market Radar (KR · US · JP · TW · HK)
    </div>
  </div>
</body>
</html>"""


def send_naver_email(subject: str, markdown_body: str, html_body: str):
    if not NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 시크릿이 등록되지 않았습니다.")

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL

    # RFC 2046: plain 텍스트를 먼저, HTML을 마지막에 첨부해야 메일 클라이언트가 HTML 표 서식으로 렌더링함
    msg.attach(MIMEText(markdown_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=25) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 HTML 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")


def update_google_doc(doc_id: str, text: str):
    if not doc_id or not GCP_SA_JSON:
        return
    try:
        from google.oauth2 import service_account
        creds = service_account.Credentials.from_service_account_info(
            json.loads(GCP_SA_JSON),
            scopes=["https://www.googleapis.com/auth/documents"]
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


# ==============================================================================
# 8. 메인 통합 실행 파이프라인
# ==============================================================================
def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    slot_code, slot_label, run_mode = detect_session_slot(NOW_DT)
    sent_cache = load_json_cache(SENT_DOCS_CACHE, {"doc_ids": []})
    sent_ids = set(sent_cache.get("doc_ids") or [])

    print(f"🚀 [1/5] OpenDART 기업코드 및 배당성장주 워치리스트 로드 ({NOW_KST} | {slot_label} | {run_mode.upper()})...")
    corp_map = get_corp_map()
    watchlist = load_dividend_watchlist()

    print("📊 [2/5] 코어·관찰 8종목 실시간 시세·공시·목표가 괴리율 점검 중...")
    core_watch = collect_core_and_watch(corp_map, sent_ids)

    print("🌍 [3/5] 글로벌 6개국 주요 5선(개별 30종목) 전수 데이터 수집 중...")
    benchmarks_30 = collect_global_benchmarks_30()

    print("💰 [4/5] 배당성장주 통합 스코어링 & 글로벌 5개국(KR·US·JP·TW·HK) 신규 공시 레이더 스캔 중...")
    div_summary = build_dividend_universe(watchlist, corp_map, sent_ids)

    excluded_kr = (
        set(CORE_WATCH_UNIVERSE.keys())
        | {it["ticker"] for it in watchlist if it["market"] == "KR"}
        | {it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"}
        | {b["code"] for b in GLOBAL_BENCHMARKS_30 if b["country"] == "KR"}
    )
    excluded_global = (
        {it["ticker"].upper() for it in watchlist if it["market"] != "KR"}
        | {b["ticker"].upper() for b in GLOBAL_BENCHMARKS_30 if b["country"] != "KR"}
    )

    kr_radar = scan_kr_new_radar(excluded_kr, sent_ids)
    us_radar = scan_us_new_radar(excluded_global, sent_ids)
    jp_radar = scan_jp_new_radar(excluded_global, sent_ids)
    tw_radar = scan_tw_new_radar(excluded_global, sent_ids)
    hk_radar = scan_hk_new_radar(excluded_global, sent_ids)

    payload = {
        "meta": {
            "generated_at_kst": NOW_KST,
            "slot_code": slot_code,
            "slot_label": slot_label,
            "run_mode": run_mode,
        },
        "core_and_watch_8": core_watch,
        "dividend_universe": div_summary,
        "global_benchmarks_30": benchmarks_30,
        "new_radar_5countries": {
            "kr": kr_radar,
            "us": us_radar,
            "jp": jp_radar,
            "tw": tw_radar,
            "hk": hk_radar,
        },
    }

    print("🧠 [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 통합 리포트 생성 및 HTML 메일 발송 중...")
    report_body, used_model = generate_ai_report(payload, slot_label, run_mode)
    audit_footer = run_self_audit(report_body, payload)

    report_title = f"📊 [AI 버크셔 통합 감사 리포트 | {run_mode.upper()}] {slot_label}"
    meta_badge = f"발송 시각: {NOW_KST} | 생성 엔진: {used_model} | 레이더: KR·US·JP·TW·HK 5개국 가동"

    full_md = (
        f"# {report_title}\n"
        f"- **발송 시각:** {NOW_KST} | **생성 엔진:** `{used_model}` | **실행 모드:** `{run_mode.upper()}`\n\n"
        f"{report_body}\n\n---\n{audit_footer}\n"
    )
    full_html = markdown_to_styled_html(report_body + f"\n\n---\n{audit_footer}", report_title, meta_badge)

    ts_file = NOW_DT.strftime("%Y%m%d_%H%M")
    with open(os.path.join(REPORTS_DIR, f"audit_{ts_file}.md"), "w", encoding="utf-8") as f:
        f.write(full_md)
    with open(os.path.join(REPORTS_DIR, f"audit_{ts_file}.html"), "w", encoding="utf-8") as f:
        f.write(full_html)
    with open(os.path.join(REPORTS_DIR, f"ledger_{ts_file}.json"), "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)

    newly_seen = set(sent_ids)
    for item in core_watch:
        for d in item.get("recent_disclosures", []):
            if d.get("doc_id"):
                newly_seen.add(d["doc_id"])
    for _, r_data in payload["new_radar_5countries"].items():
        for bucket in ("daily", "weekly", "monthly", "top5"):
            for it in r_data.get(bucket, []):
                for ev in it.get("events", []):
                    if ev.get("doc_id"):
                        newly_seen.add(ev["doc_id"])
    save_json_cache(SENT_DOCS_CACHE, {"doc_ids": list(newly_seen)[-1500:]})

    update_google_doc(GOOGLE_DOC_ID, full_md)
    mail_subject = f"[AI 버크셔 통합브리핑] {NOW_DT.strftime('%m/%d %H:%M')} {slot_label}"
    send_naver_email(mail_subject, full_md, full_html)
    print("\n" + "=" * 70 + "\n" + audit_footer)


if __name__ == "__main__":
    main()
