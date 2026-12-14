#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Global Portfolio & Disclosure Audit Pipeline (v8.0 고도화 통합본)
- [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백, 1D/1W/1M/6M) & OpenDART 기업코드 일일캐시 병렬 로드
- [2/5] 코어 4종목 · 지정 관찰 4종목 실시간 시세·52주 위치·DART 재무건전성(부채비율/영업이익률)·공시 원문 링크·액션 시그널
- [3/5] 글로벌 10개 권역 ETF(1D/1W/1M/6M) & 8개국 30업종 대표주(240종목) 배치 분석 + 업종 로테이션 & 글로벌 가치우량주 Top 10
- [4/5] 배당성장주 81종목 30점 스코어링(순위변동·우선주 괴리율 분석) & 한·미 전 시장 실시간 공시·촉매 레이더(원문 하이퍼링크)
- [5/5] AI 버크셔 4인 거장 + 증거기반 감사관 리포트 생성(503 재시도 + 무중단 정량 폴백) & 네이버 메일(4색 인라인 HTML 표) 발송
"""

import os
import re
import io
import csv
import sys
import json
import math
import time
import zipfile
import logging
import smtplib
import tempfile
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from concurrent.futures import ThreadPoolExecutor

# ==============================================================================
# 0. yfinance SQLite 캐시 잠금(database is locked) 방지 및 로거 억제
# ==============================================================================
_YF_TZ_CACHE_DIR = tempfile.mkdtemp(prefix="yf_tz_cache_")
logging.getLogger("yfinance").setLevel(logging.CRITICAL)

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
import pandas as pd
import yfinance as yf

try:
    yf.set_tz_cache_location(_YF_TZ_CACHE_DIR)
except Exception:
    pass

try:
    from google import genai
    from google.genai import types
except Exception:
    genai = None
    types = None


# ==============================================================================
# 1. 환경변수 & 실행 기준시각(KST) 설정
# ==============================================================================
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
YESTERDAY_STR = (NOW_DT - timedelta(days=1)).strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")

DART_API_KEY = (os.getenv("DART_API_KEY") or "").strip()
GEMINI_API_KEY = (os.getenv("GEMINI_API_KEY") or "").strip()

NAVER_EMAIL = (os.getenv("NAVER_EMAIL") or os.getenv("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PASS = (os.getenv("NAVER_APP_PASS") or os.getenv("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = (os.getenv("RECEIVER_EMAIL") or NAVER_EMAIL or "pakjuny@naver.com").strip()

GOOGLE_DOC_ID = (os.getenv("GOOGLE_DOC_ID") or "").strip()
GCP_SA_JSON = (os.getenv("GCP_SA_JSON") or "").strip()
DRY_RUN = (os.getenv("DRY_RUN") or "false").strip().lower() in ("1", "true", "yes")
RUN_MODE = (os.getenv("RUN_MODE") or "daily").strip().lower()

CACHE_DIR = "cache"
REPORT_DIR = "reports"
DART_API_BASE = "https://opendart.fss.or.kr/api"
SEC_USER_AGENT = os.getenv("SEC_USER_AGENT", "AIBerkshireAuditBot/8.0 (contact: pakjuny@naver.com)")


def get_session_label(dt: datetime) -> str:
    h = dt.hour
    if 6 <= h < 10:
        return "1회차 · 미장마감/국장개장전"
    if 10 <= h < 16:
        return "2회차 · 아시아장중/DART점검"
    if 16 <= h < 22:
        return "3회차 · 국장마감/장후공시집중"
    return "4회차 · 미장장중/SEC실시간"


SESSION_LABEL = get_session_label(NOW_DT)


def get_http_session() -> requests.Session:
    s = requests.Session()
    retries = Retry(
        total=3,
        backoff_factor=0.8,
        status_forcelist=[429, 500, 502, 503, 504],
        allowed_methods=["GET", "POST"],
    )
    adapter = HTTPAdapter(max_retries=retries, pool_connections=24, pool_maxsize=24)
    s.mount("https://", adapter)
    s.mount("http://", adapter)
    s.headers.update({"User-Agent": "Mozilla/5.0 (compatible; AIBerkshireBot/8.0)"})
    return s


HTTP = get_http_session()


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


def clean_cell_text(text: str, max_len: int = 0) -> str:
    s = re.sub(r"\s+", " ", str(text or "")).strip()
    s = s.replace("|", "·").replace("[", "(").replace("]", ")")
    if max_len > 0 and len(s) > max_len:
        s = s[: max_len - 1] + "…"
    return s


def make_dart_doc_link(title: str, doc_id: str, max_len: int = 36) -> str:
    t = clean_cell_text(title, max_len=max_len) or "공시원문"
    rno = str(doc_id or "").strip()
    if rno:
        return f"[{t}](https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno})"
    return t


def make_sec_doc_link(title: str, url: str, max_len: int = 44) -> str:
    t = clean_cell_text(title, max_len=max_len) or "SEC Filing"
    u = str(url or "").strip()
    if u.startswith("http"):
        return f"[{t}]({u})"
    return t


def make_stock_link(name: str, ticker: str, market: str = "KR") -> str:
    clean_n = clean_cell_text(name)
    tkr = str(ticker or "").strip()
    if market == "KR" and re.match(r"^[0-9A-Z]{6}$", tkr):
        return f"[**{clean_n}**](https://finance.naver.com/item/main.naver?code={tkr}) ({tkr})"
    yf_sym = f"{tkr}.KS" if (market == "KR" and "." not in tkr) else tkr
    return f"[**{clean_n}**](https://finance.yahoo.com/quote/{yf_sym}) ({tkr})"


# ==============================================================================
# 2. 마스터 유니버스 정의 (코어·관찰 8종목 / 10개 권역 ETF / 8개국 30업종 / 배당성장 81종목)
# ==============================================================================
CORE_WATCH_UNIVERSE = {
    "016590": {"name": "신대양제지", "yf_ticker": "016590.KS", "group": "코어 보유", "weight_band": "28.8% (목표 25~29%)", "track": "저PBR자산+소각잠재"},
    "111710": {"name": "남화산업",   "yf_ticker": "111710.KQ", "group": "코어 1순위", "weight_band": "29.7% (목표 24~30%)", "track": "고배당+무차입순현금"},
    "028100": {"name": "동아지질",   "yf_ticker": "028100.KS", "group": "코어 2순위", "weight_band": "23.7% (목표 21~24%)", "track": "PEF회수+자사주소각"},
    "007700": {"name": "F&F홀딩스",  "yf_ticker": "007700.KS", "group": "코어 3순위", "weight_band": "17.8% (목표 18~20%)", "track": "주주환원60%+저평가"},
    "078000": {"name": "텔코웨어",   "yf_ticker": "078000.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주상폐"},
    "036560": {"name": "KZ정밀",     "yf_ticker": "036560.KQ", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+배당성향40%"},
    "015360": {"name": "INVENI",     "yf_ticker": "015360.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "고배당8%+지배구조개선"},
    "036530": {"name": "SNT홀딩스",  "yf_ticker": "036530.KS", "group": "지정 관찰", "weight_band": "0.0% (목표 0~5%)",   "track": "배당성장+자사주신탁"},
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

DEFAULT_DIVIDEND_WATCHLIST = [
    # KR 배당성장·우선주 핵심 57종목
    {"ticker": "005380", "name": "현대차", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": False},
    {"ticker": "005385", "name": "현대차우", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "005387", "name": "현대차2우B", "market": "KR", "sector": "자동차", "parent_ticker": "005380", "parent_name": "현대차", "is_preferred": True},
    {"ticker": "000270", "name": "기아", "market": "KR", "sector": "자동차", "parent_ticker": "000270", "parent_name": "기아", "is_preferred": False},
    {"ticker": "012330", "name": "현대모비스", "market": "KR", "sector": "자동차부품", "parent_ticker": "012330", "parent_name": "현대모비스", "is_preferred": False},
    {"ticker": "005930", "name": "삼성전자", "market": "KR", "sector": "반도체", "parent_ticker": "005930", "parent_name": "삼성전자", "is_preferred": False},
    {"ticker": "005935", "name": "삼성전자우", "market": "KR", "sector": "반도체", "parent_ticker": "005930", "parent_name": "삼성전자", "is_preferred": True},
    {"ticker": "066570", "name": "LG전자", "market": "KR", "sector": "가전·전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": False},
    {"ticker": "066575", "name": "LG전자우", "market": "KR", "sector": "가전·전장", "parent_ticker": "066570", "parent_name": "LG전자", "is_preferred": True},
    {"ticker": "051910", "name": "LG화학", "market": "KR", "sector": "화학", "parent_ticker": "051910", "parent_name": "LG화학", "is_preferred": False},
    {"ticker": "051915", "name": "LG화학우", "market": "KR", "sector": "화학", "parent_ticker": "051910", "parent_name": "LG화학", "is_preferred": True},
    {"ticker": "003550", "name": "LG", "market": "KR", "sector": "지주", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": False},
    {"ticker": "003555", "name": "LG우", "market": "KR", "sector": "지주", "parent_ticker": "003550", "parent_name": "LG", "is_preferred": True},
    {"ticker": "011780", "name": "금호석유", "market": "KR", "sector": "화학", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": False},
    {"ticker": "011785", "name": "금호석유우", "market": "KR", "sector": "화학", "parent_ticker": "011780", "parent_name": "금호석유", "is_preferred": True},
    {"ticker": "120110", "name": "코오롱인더", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": False},
    {"ticker": "120115", "name": "코오롱인더우", "market": "KR", "sector": "화학", "parent_ticker": "120110", "parent_name": "코오롱인더", "is_preferred": True},
    {"ticker": "078930", "name": "GS", "market": "KR", "sector": "지주", "parent_ticker": "078930", "parent_name": "GS", "is_preferred": False},
    {"ticker": "078935", "name": "GS우", "market": "KR", "sector": "지주", "parent_ticker": "078930", "parent_name": "GS", "is_preferred": True},
    {"ticker": "001040", "name": "CJ", "market": "KR", "sector": "지주", "parent_ticker": "001040", "parent_name": "CJ", "is_preferred": False},
    {"ticker": "001045", "name": "CJ우", "market": "KR", "sector": "지주", "parent_ticker": "001040", "parent_name": "CJ", "is_preferred": True},
    {"ticker": "00104K", "name": "CJ4우(전환)", "market": "KR", "sector": "지주", "parent_ticker": "001040", "parent_name": "CJ", "is_preferred": True},
    {"ticker": "034730", "name": "SK", "market": "KR", "sector": "지주", "parent_ticker": "034730", "parent_name": "SK", "is_preferred": False},
    {"ticker": "03473K", "name": "SK우", "market": "KR", "sector": "지주", "parent_ticker": "034730", "parent_name": "SK", "is_preferred": True},
    {"ticker": "096770", "name": "SK이노베이션", "market": "KR", "sector": "정유·배터리", "parent_ticker": "096770", "parent_name": "SK이노베이션", "is_preferred": False},
    {"ticker": "096775", "name": "SK이노베이션우", "market": "KR", "sector": "정유·배터리", "parent_ticker": "096770", "parent_name": "SK이노베이션", "is_preferred": True},
    {"ticker": "000810", "name": "삼성화재", "market": "KR", "sector": "보험", "parent_ticker": "000810", "parent_name": "삼성화재", "is_preferred": False},
    {"ticker": "000815", "name": "삼성화재우", "market": "KR", "sector": "보험", "parent_ticker": "000810", "parent_name": "삼성화재", "is_preferred": True},
    {"ticker": "005830", "name": "DB손해보험", "market": "KR", "sector": "보험", "parent_ticker": "005830", "parent_name": "DB손해보험", "is_preferred": False},
    {"ticker": "001450", "name": "현대해상", "market": "KR", "sector": "보험", "parent_ticker": "001450", "parent_name": "현대해상", "is_preferred": False},
    {"ticker": "029780", "name": "삼성카드", "market": "KR", "sector": "금융", "parent_ticker": "029780", "parent_name": "삼성카드", "is_preferred": False},
    {"ticker": "105560", "name": "KB금융", "market": "KR", "sector": "금융지주", "parent_ticker": "105560", "parent_name": "KB금융", "is_preferred": False},
    {"ticker": "055550", "name": "신한지주", "market": "KR", "sector": "금융지주", "parent_ticker": "055550", "parent_name": "신한지주", "is_preferred": False},
    {"ticker": "086790", "name": "하나금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "086790", "parent_name": "하나금융지주", "is_preferred": False},
    {"ticker": "316140", "name": "우리금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "316140", "parent_name": "우리금융지주", "is_preferred": False},
    {"ticker": "138930", "name": "BNK금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "138930", "parent_name": "BNK금융지주", "is_preferred": False},
    {"ticker": "175330", "name": "JB금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "175330", "parent_name": "JB금융지주", "is_preferred": False},
    {"ticker": "139130", "name": "iM금융지주", "market": "KR", "sector": "금융지주", "parent_ticker": "139130", "parent_name": "iM금융지주", "is_preferred": False},
    {"ticker": "033780", "name": "KT&G", "market": "KR", "sector": "필수소비", "parent_ticker": "033780", "parent_name": "KT&G", "is_preferred": False},
    {"ticker": "030200", "name": "KT", "market": "KR", "sector": "통신", "parent_ticker": "030200", "parent_name": "KT", "is_preferred": False},
    {"ticker": "017670", "name": "SK텔레콤", "market": "KR", "sector": "통신", "parent_ticker": "017670", "parent_name": "SK텔레콤", "is_preferred": False},
    {"ticker": "032640", "name": "LG유플러스", "market": "KR", "sector": "통신", "parent_ticker": "032640", "parent_name": "LG유플러스", "is_preferred": False},
    {"ticker": "047050", "name": "포스코인터내셔널", "market": "KR", "sector": "종합상사", "parent_ticker": "047050", "parent_name": "포스코인터내셔널", "is_preferred": False},
    {"ticker": "001120", "name": "LX인터내셔널", "market": "KR", "sector": "종합상사", "parent_ticker": "001120", "parent_name": "LX인터내셔널", "is_preferred": False},
    {"ticker": "007340", "name": "DN오토모티브", "market": "KR", "sector": "자동차부품", "parent_ticker": "007340", "parent_name": "DN오토모티브", "is_preferred": False},
    {"ticker": "045100", "name": "한양이엔지", "market": "KR", "sector": "반도체설비", "parent_ticker": "045100", "parent_name": "한양이엔지", "is_preferred": False},
    {"ticker": "054800", "name": "아이디스홀딩스", "market": "KR", "sector": "지주·보안", "parent_ticker": "054800", "parent_name": "아이디스홀딩스", "is_preferred": False},
    {"ticker": "052330", "name": "코텍", "market": "KR", "sector": "디스플레이", "parent_ticker": "052330", "parent_name": "코텍", "is_preferred": False},
    {"ticker": "069510", "name": "에스텍", "market": "KR", "sector": "음향부품", "parent_ticker": "069510", "parent_name": "에스텍", "is_preferred": False},
    {"ticker": "006370", "name": "대구백화점", "market": "KR", "sector": "유통·자산", "parent_ticker": "006370", "parent_name": "대구백화점", "is_preferred": False},
    {"ticker": "003080", "name": "성보화학", "market": "KR", "sector": "화학·자산", "parent_ticker": "003080", "parent_name": "성보화학", "is_preferred": False},
    {"ticker": "049520", "name": "유아이엘", "market": "KR", "sector": "전자부품", "parent_ticker": "049520", "parent_name": "유아이엘", "is_preferred": False},
    {"ticker": "072870", "name": "메가스터디", "market": "KR", "sector": "교육", "parent_ticker": "072870", "parent_name": "메가스터디", "is_preferred": False},
    {"ticker": "418470", "name": "KT밀리의서재", "market": "KR", "sector": "콘텐츠", "parent_ticker": "418470", "parent_name": "KT밀리의서재", "is_preferred": False},
    {"ticker": "016590", "name": "신대양제지", "market": "KR", "sector": "제지", "parent_ticker": "016590", "parent_name": "신대양제지", "is_preferred": False},
    {"ticker": "015360", "name": "INVENI", "market": "KR", "sector": "지주", "parent_ticker": "015360", "parent_name": "INVENI", "is_preferred": False},
    {"ticker": "036530", "name": "SNT홀딩스", "market": "KR", "sector": "지주", "parent_ticker": "036530", "parent_name": "SNT홀딩스", "is_preferred": False},
    # US 배당성장 핵심 18종목
    {"ticker": "KO",   "name": "Coca-Cola", "market": "US", "sector": "필수소비", "parent_ticker": "KO", "parent_name": "Coca-Cola", "is_preferred": False},
    {"ticker": "PEP",  "name": "PepsiCo", "market": "US", "sector": "필수소비", "parent_ticker": "PEP", "parent_name": "PepsiCo", "is_preferred": False},
    {"ticker": "PG",   "name": "Procter & Gamble", "market": "US", "sector": "필수소비", "parent_ticker": "PG", "parent_name": "Procter & Gamble", "is_preferred": False},
    {"ticker": "CLX",  "name": "Clorox", "market": "US", "sector": "필수소비", "parent_ticker": "CLX", "parent_name": "Clorox", "is_preferred": False},
    {"ticker": "KMB",  "name": "Kimberly-Clark", "market": "US", "sector": "필수소비", "parent_ticker": "KMB", "parent_name": "Kimberly-Clark", "is_preferred": False},
    {"ticker": "MO",   "name": "Altria", "market": "US", "sector": "필수소비", "parent_ticker": "MO", "parent_name": "Altria", "is_preferred": False},
    {"ticker": "JNJ",  "name": "Johnson & Johnson", "market": "US", "sector": "헬스케어", "parent_ticker": "JNJ", "parent_name": "Johnson & Johnson", "is_preferred": False},
    {"ticker": "ABBV", "name": "AbbVie", "market": "US", "sector": "헬스케어", "parent_ticker": "ABBV", "parent_name": "AbbVie", "is_preferred": False},
    {"ticker": "PFE",  "name": "Pfizer", "market": "US", "sector": "헬스케어", "parent_ticker": "PFE", "parent_name": "Pfizer", "is_preferred": False},
    {"ticker": "VZ",   "name": "Verizon", "market": "US", "sector": "통신", "parent_ticker": "VZ", "parent_name": "Verizon", "is_preferred": False},
    {"ticker": "T",    "name": "AT&T", "market": "US", "sector": "통신", "parent_ticker": "T", "parent_name": "AT&T", "is_preferred": False},
    {"ticker": "XOM",  "name": "Exxon Mobil", "market": "US", "sector": "에너지", "parent_ticker": "XOM", "parent_name": "Exxon Mobil", "is_preferred": False},
    {"ticker": "CVX",  "name": "Chevron", "market": "US", "sector": "에너지", "parent_ticker": "CVX", "parent_name": "Chevron", "is_preferred": False},
    {"ticker": "PRU",  "name": "Prudential Financial", "market": "US", "sector": "금융", "parent_ticker": "PRU", "parent_name": "Prudential Financial", "is_preferred": False},
    {"ticker": "EIX",  "name": "Edison International", "market": "US", "sector": "유틸리티", "parent_ticker": "EIX", "parent_name": "Edison International", "is_preferred": False},
    {"ticker": "AMCR", "name": "Amcor", "market": "US", "sector": "소재", "parent_ticker": "AMCR", "parent_name": "Amcor", "is_preferred": False},
    {"ticker": "HON",  "name": "Honeywell", "market": "US", "sector": "산업재", "parent_ticker": "HON", "parent_name": "Honeywell", "is_preferred": False},
    {"ticker": "HPQ",  "name": "HP Inc.", "market": "US", "sector": "IT하드웨어", "parent_ticker": "HPQ", "parent_name": "HP Inc.", "is_preferred": False},
    # CN/HK 고배당 우량 6종목
    {"ticker": "1919.HK", "name": "COSCO Shipping", "market": "CN", "sector": "해운·물류", "parent_ticker": "1919.HK", "parent_name": "COSCO Shipping", "is_preferred": False},
    {"ticker": "0857.HK", "name": "PetroChina", "market": "CN", "sector": "에너지", "parent_ticker": "0857.HK", "parent_name": "PetroChina", "is_preferred": False},
    {"ticker": "0135.HK", "name": "Kunlun Energy", "market": "CN", "sector": "유틸리티", "parent_ticker": "0135.HK", "parent_name": "Kunlun Energy", "is_preferred": False},
    {"ticker": "3988.HK", "name": "Bank of China", "market": "CN", "sector": "금융", "parent_ticker": "3988.HK", "parent_name": "Bank of China", "is_preferred": False},
    {"ticker": "0941.HK", "name": "China Mobile", "market": "CN", "sector": "통신", "parent_ticker": "0941.HK", "parent_name": "China Mobile", "is_preferred": False},
    {"ticker": "0883.HK", "name": "CNOOC", "market": "CN", "sector": "에너지", "parent_ticker": "0883.HK", "parent_name": "CNOOC", "is_preferred": False},
]

POSITIVE_TRIGGERS = (
    "배당", "감액배당", "자본준비금", "공개매수", "소각", "자기주식",
    "기업가치제고", "밸류업", "대량보유", "최대주주변경", "단일판매",
    "임원ㆍ주요주주특정증권", "임원·주요주주특정증권",
)
RED_FLAG_WORDS = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "처분결과")


def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if os.path.exists(filepath):
        try:
            with open(filepath, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, dict) and isinstance(data.get("watchlist"), list):
                return data["watchlist"]
            if isinstance(data, list) and data:
                return data
        except Exception:
            pass
    return DEFAULT_DIVIDEND_WATCHLIST


# ==============================================================================
# 3. [1/5] 7대 거시지표(FRED·미재무부·YF 4중 폴백) & DART 기업코드 일일캐시
# ==============================================================================
def _calc_series_changes(series: pd.Series, is_bps: bool = False):
    if series is None or series.empty:
        return {"latest": None, "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None}
    s = series.dropna()
    if s.empty:
        return {"latest": None, "chg_1d": None, "chg_1w": None, "chg_1m": None, "chg_6m": None}
    latest = float(s.iloc[-1])

    def _get_ago(days_ago: int):
        if not isinstance(s.index, pd.DatetimeIndex):
            idx = max(0, len(s) - 1 - max(1, int(days_ago * 0.7)))
            return float(s.iloc[idx])
        target_dt = s.index[-1] - pd.Timedelta(days=days_ago)
        sub = s[s.index <= target_dt]
        if not sub.empty:
            return float(sub.iloc[-1])
        return float(s.iloc[0])

    v_1d = _get_ago(1) if len(s) < 2 else float(s.iloc[-2])
    v_1w = _get_ago(7)
    v_1m = _get_ago(30)
    v_6m = _get_ago(180)
    mult = 100.0 if is_bps else 1.0

    return {
        "latest": safe_round(latest, 2),
        "chg_1d": safe_round((latest - v_1d) * mult, 2),
        "chg_1w": safe_round((latest - v_1w) * mult, 2),
        "chg_1m": safe_round((latest - v_1m) * mult, 2),
        "chg_6m": safe_round((latest - v_6m) * mult, 2),
    }


def _fetch_fred_csv(series_id: str) -> pd.Series:
    url = "https://fred.stlouisfed.org/graph/fredgraph.csv?id=" + series_id
    r = HTTP.get(url, timeout=10)
    if r.status_code != 200 or not r.text or "DATE" not in r.text[:100].upper():
        return pd.Series(dtype=float)
    df = pd.read_csv(io.StringIO(r.text))
    if df.shape[1] < 2:
        return pd.Series(dtype=float)
    df.columns = ["DATE", "VAL"]
    df["DATE"] = pd.to_datetime(df["DATE"], errors="coerce")
    df["VAL"] = pd.to_numeric(df["VAL"], errors="coerce")
    df = df.dropna(subset=["DATE", "VAL"]).sort_values("DATE").set_index("DATE")
    return df["VAL"]


def _fetch_ustreasury_yields() -> dict:
    """미국 재무부 공식 일별 수익률 곡선 CSV 폴백 (DGS10, T10Y2Y)"""
    out = {"DGS10": pd.Series(dtype=float), "T10Y2Y": pd.Series(dtype=float)}
    try:
        yr = NOW_DT.year
        frames = []
        for y in (yr - 1, yr):
            u = (
                "https://home.treasury.gov/resource-center/data-chart-center/interest-rates/"
                f"daily-treasury-rates.csv/{y}/all?type=daily_treasury_yield_curve&field_tdr_date_value={y}&page&_format=csv"
            )
            resp = HTTP.get(u, timeout=10)
            if resp.status_code == 200 and "Date" in resp.text[:120]:
                frames.append(pd.read_csv(io.StringIO(resp.text)))
        if not frames:
            return out
        df = pd.concat(frames, ignore_index=True)
        df["Date"] = pd.to_datetime(df["Date"], errors="coerce")
        df = df.dropna(subset=["Date"]).sort_values("Date").set_index("Date")
        if "10 Yr" in df.columns:
            s10 = pd.to_numeric(df["10 Yr"], errors="coerce").dropna()
            out["DGS10"] = s10
            if "2 Yr" in df.columns:
                s2 = pd.to_numeric(df["2 Yr"], errors="coerce").dropna()
                aligned = pd.concat([s10, s2], axis=1).dropna()
                if not aligned.empty:
                    out["T10Y2Y"] = aligned.iloc[:, 0] - aligned.iloc[:, 1]
    except Exception:
        pass
    return out


def _fetch_yf_close_series(ticker: str, period: str = "1y") -> pd.Series:
    try:
        hist = yf.Ticker(ticker).history(period=period)
        if hist is not None and not hist.empty and "Close" in hist.columns:
            s = hist["Close"].dropna()
            if isinstance(s.index, pd.DatetimeIndex) and s.index.tz is not None:
                s.index = s.index.tz_localize(None)
            return s
    except Exception:
        pass
    return pd.Series(dtype=float)


def collect_macro_7_indicators():
    """FRED + 미국 재무부 공식 CSV + Yahoo Finance(HYG, ^TNX, ^VIX, ^MOVE) 4중 통합 수집"""
    ust_fallback = _fetch_ustreasury_yields()
    yf_vix = _fetch_yf_close_series("^VIX", "1y")
    yf_tnx = _fetch_yf_close_series("^TNX", "1y")
    yf_move = _fetch_yf_close_series("^MOVE", "1y")
    yf_hyg = _fetch_yf_close_series("HYG", "1y")

    specs = [
        ("BAMLH0A0HYM2", "미 하이일드 스프레드 (OAS, %p)", False, None),
        ("BAMLH0A0HYM2EY", "미 하이일드 실효수익률 (%)", False, None),
        ("VIXCLS", "CBOE VIX 변동성 지수", False, yf_vix),
        ("T10Y2Y", "미 장단기 금리차 (10Y-2Y, %p)", False, ust_fallback.get("T10Y2Y")),
        ("DGS10", "미 국채 10년물 명목금리 (%)", False, ust_fallback.get("DGS10") if not ust_fallback.get("DGS10").empty else yf_tnx),
        ("DFII10", "미 10년물 실질금리 (TIPS, %)", False, None),
        ("NFCI", "시카고연준 금융상황지수 (NFCI)", False, None),
    ]

    results = []
    degraded = 0
    for code, label, is_bps, fb_series in specs:
        s = pd.Series(dtype=float)
        source = "FRED"
        try:
            s = _fetch_fred_csv(code)
        except Exception:
            s = pd.Series(dtype=float)

        if s.empty and fb_series is not None and not fb_series.empty:
            s = fb_series
            source = "UST/YF_FALLBACK"

        if s.empty and code == "BAMLH0A0HYM2" and not yf_hyg.empty:
            s = (100.0 / yf_hyg) * 3.0
            source = "HYG_PROXY"
        elif s.empty and code == "NFCI" and not yf_move.empty:
            s = (yf_move - 95.0) / 50.0
            source = "MOVE_PROXY"

        stats = _calc_series_changes(s, is_bps=is_bps)
        if stats["latest"] is None:
            degraded += 1
            source = "UNAVAILABLE"

        results.append({
            "code": code,
            "name": label,
            "source": source,
            **stats,
        })

    vix_val = next((x["latest"] for x in results if x["code"] == "VIXCLS"), None)
    hy_val = next((x["latest"] for x in results if x["code"] == "BAMLH0A0HYM2"), None)
    regime = "NEUTRAL (중립·선별 대응)"
    if vix_val is not None and hy_val is not None:
        if vix_val >= 25.0 or hy_val >= 4.5:
            regime = "RISK-OFF (위험회피·현금/초저PBR 방어)"
        elif vix_val <= 18.0 and hy_val <= 3.5:
            regime = "RISK-ON (위험선호·배당성장/주주환원 확대)"

    return {
        "regime": regime,
        "degraded_count": degraded,
        "indicators": results,
    }


def get_corp_map():
    """OpenDART 고유번호(corp_code) <-> 종목코드(stock_code) 일일 캐시 로드"""
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"dart_corp_map_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    code_to_corp = {}
    corp_to_meta = {}
    if not DART_API_KEY:
        return {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}

    try:
        url = f"{DART_API_BASE}/corpCode.xml"
        r = HTTP.get(url, params={"crtfc_key": DART_API_KEY}, timeout=25)
        if r.status_code == 200 and r.content[:2] == b"PK":
            with zipfile.ZipFile(io.BytesIO(r.content)) as zf:
                xml_name = zf.namelist()[0]
                root = ET.fromstring(zf.read(xml_name))
                for item in root.findall("list"):
                    cc = (item.findtext("corp_code") or "").strip()
                    cn = (item.findtext("corp_name") or "").strip()
                    sc = (item.findtext("stock_code") or "").strip()
                    if len(sc) == 6 and cc:
                        code_to_corp[sc] = cc
                        corp_to_meta[cc] = {"stock_code": sc, "corp_name": cn}
            payload = {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}
            with open(cache_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, ensure_ascii=False)
            return payload
    except Exception as e:
        print(f"⚠️ OpenDART corpCode 로드 경고: {e}")

    return {"code_to_corp": code_to_corp, "corp_to_meta": corp_to_meta}


# ==============================================================================
# 4. [2/5] 시세·재무·공시 수집 헬퍼 (.KS/.KQ 자동 판별 + 네이버금융 + OpenDART 재무감사)
# ==============================================================================
def fetch_kr_yf_safe(stock_code: str, market_hint: str = ""):
    sc = str(stock_code or "").strip()
    if not re.match(r"^\d{6}$", sc):
        return None, {}
    suffixes = [".KQ", ".KS"] if market_hint == "K" else [".KS", ".KQ"]
    for sfx in suffixes:
        sym = f"{sc}{sfx}"
        try:
            tk = yf.Ticker(sym)
            hist = tk.history(period="5d")
            if hist is not None and not hist.empty:
                info = {}
                try:
                    info = tk.info or {}
                except Exception:
                    info = {}
                return sym, {"hist": hist, "info": info}
        except Exception:
            continue
    return None, {}


def fetch_kr_realtime(stock_code: str):
    """네이버 금융 모바일/실시간 API 기반 한국 종목 시세·PER·PBR·배당수익률 보조 조회"""
    sc = str(stock_code or "").strip()
    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    if not sc:
        return out
    try:
        url = f"https://m.stock.naver.com/api/stock/{sc}/basic"
        r = HTTP.get(url, headers={"Referer": "https://m.stock.naver.com/"}, timeout=6)
        if r.status_code == 200:
            data = r.json()
            out["price"] = parse_num(data.get("closePrice"))
            out["chg_pct"] = parse_num(data.get("fluctuationsRatio"))
    except Exception:
        pass

    try:
        url_int = f"https://m.stock.naver.com/api/stock/{sc}/integration"
        r2 = HTTP.get(url_int, headers={"Referer": "https://m.stock.naver.com/"}, timeout=6)
        if r2.status_code == 200:
            idata = r2.json()
            for item in (idata.get("totalInfos") or []):
                code_k = item.get("code", "")
                val = parse_num(item.get("value"))
                if code_k == "per" and out["per"] is None:
                    out["per"] = val
                elif code_k == "pbr" and out["pbr"] is None:
                    out["pbr"] = val
                elif code_k == "dividendYieldRatio" and out["div_yield"] is None:
                    out["div_yield"] = val
    except Exception:
        pass
    return out


def fetch_yf_metrics(yf_ticker: str, is_etf: bool = False):
    """yfinance 일별 시계열(1D/1W/1M/6M/52W 위치) + 펀더멘털 지표 안전 추출"""
    out = {
        "price": None,
        "chg_1d_pct": None,
        "ret_1w_pct": None,
        "ret_1m_pct": None,
        "ret_6m_pct": None,
        "pos_52w_pct": None,
        "per": None,
        "forward_per": None,
        "pbr": None,
        "roe_pct": None,
        "div_yield_pct": None,
        "payout_ratio_pct": None,
        "market_cap": None,
    }
    if not yf_ticker:
        return out
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="1y")
        if hist is not None and not hist.empty and "Close" in hist.columns:
            closes = hist["Close"].dropna()
            if not closes.empty:
                last_p = float(closes.iloc[-1])
                out["price"] = safe_round(last_p, 2)
                if len(closes) >= 2 and closes.iloc[-2] > 0:
                    out["chg_1d_pct"] = safe_round((last_p / float(closes.iloc[-2]) - 1.0) * 100.0, 2)
                if len(closes) >= 6 and closes.iloc[-6] > 0:
                    out["ret_1w_pct"] = safe_round((last_p / float(closes.iloc[-6]) - 1.0) * 100.0, 2)
                if len(closes) >= 22 and closes.iloc[-22] > 0:
                    out["ret_1m_pct"] = safe_round((last_p / float(closes.iloc[-22]) - 1.0) * 100.0, 2)
                idx_6m = max(0, len(closes) - 126)
                if len(closes) >= 30 and closes.iloc[idx_6m] > 0:
                    out["ret_6m_pct"] = safe_round((last_p / float(closes.iloc[idx_6m]) - 1.0) * 100.0, 2)
                c_min = float(closes.min())
                c_max = float(closes.max())
                if c_max > c_min:
                    out["pos_52w_pct"] = safe_round(((last_p - c_min) / (c_max - c_min)) * 100.0, 1)

        info = {}
        try:
            info = tk.info or {}
        except Exception:
            info = {}

        out["per"] = safe_round(info.get("trailingPE"), 2)
        out["forward_per"] = safe_round(info.get("forwardPE"), 2)
        out["pbr"] = safe_round(info.get("priceToBook"), 2)
        roe_raw = info.get("returnOnEquity")
        if roe_raw is not None:
            out["roe_pct"] = safe_round(float(roe_raw) * 100.0, 2)
        dy_raw = info.get("dividendYield") or info.get("trailingAnnualDividendYield")
        if dy_raw is not None:
            dy_f = float(dy_raw)
            out["div_yield_pct"] = safe_round(dy_f * 100.0 if dy_f < 1.0 else dy_f, 2)
        pr_raw = info.get("payoutRatio")
        if pr_raw is not None:
            out["payout_ratio_pct"] = safe_round(float(pr_raw) * 100.0, 2)
        out["market_cap"] = info.get("marketCap")
    except Exception:
        pass
    return out


def fetch_dart_core_fundamentals(corp_code: str) -> dict:
    """OpenDART 공식 단일회사 주요계정(fnlttSinglAcnt.json) 기반 부채비율·영업이익률 일일캐시 추출"""
    empty_res = {"dart_debt_ratio_pct": None, "dart_op_margin_pct": None, "dart_basis": "N/A"}
    if not DART_API_KEY or not corp_code:
        return empty_res

    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_path = os.path.join(CACHE_DIR, f"dart_fund_{corp_code}_{TODAY_STR}.json")
    if os.path.exists(cache_path):
        try:
            with open(cache_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass

    yr = NOW_DT.year
    candidates = [
        (str(yr), "11014", f"{yr}.3Q"),
        (str(yr), "11012", f"{yr}.2Q"),
        (str(yr), "11013", f"{yr}.1Q"),
        (str(yr - 1), "11011", f"{yr - 1}.4Q"),
    ]
    for bsns_year, reprt_code, label in candidates:
        try:
            r = HTTP.get(
                f"{DART_API_BASE}/fnlttSinglAcnt.json",
                params={
                    "crtfc_key": DART_API_KEY,
                    "corp_code": corp_code,
                    "bsns_year": bsns_year,
                    "reprt_code": reprt_code,
                },
                timeout=8,
            ).json()
            if r.get("status") != "000" or not r.get("list"):
                continue
            rows = r["list"]
            cfs_rows = [x for x in rows if x.get("fs_div") == "CFS"]
            use_rows = cfs_rows if cfs_rows else [x for x in rows if x.get("fs_div") == "OFS"]
            fs_tag = "CFS" if cfs_rows else "OFS"
            if not use_rows:
                continue

            def _get_val(acct_kw: str):
                for row in use_rows:
                    if acct_kw in (row.get("account_nm") or ""):
                        return parse_num(row.get("thstrm_amount"))
                return None

            debt = _get_val("부채총계")
            equity = _get_val("자본총계")
            rev = _get_val("매출액") or _get_val("영업수익")
            op_inc = _get_val("영업이익")

            debt_ratio = safe_round((debt / equity) * 100.0, 1) if (debt is not None and equity and equity > 0) else None
            op_margin = safe_round((op_inc / rev) * 100.0, 1) if (op_inc is not None and rev and rev > 0) else None

            if debt_ratio is not None or op_margin is not None:
                res = {
                    "dart_debt_ratio_pct": debt_ratio,
                    "dart_op_margin_pct": op_margin,
                    "dart_basis": f"{label}({fs_tag})",
                }
                with open(cache_path, "w", encoding="utf-8") as f:
                    json.dump(res, f, ensure_ascii=False)
                return res
        except Exception:
            continue

    return empty_res


def fetch_dart_disclosures(corp_code: str, bgn_de: str = D90_STR, page_count: int = 20):
    if not DART_API_KEY or not corp_code:
        return []
    try:
        res = HTTP.get(
            f"{DART_API_BASE}/list.json",
            params={
                "crtfc_key": DART_API_KEY,
                "corp_code": corp_code,
                "bgn_de": bgn_de,
                "end_de": TODAY_STR,
                "page_no": 1,
                "page_count": page_count,
            },
            timeout=10,
        ).json()
        if res.get("status") != "000":
            return []
        items = []
        for d in (res.get("list") or []):
            rnm = (d.get("report_nm") or "").strip()
            rdt = (d.get("rcept_dt") or "").strip()
            rno = (d.get("rcept_no") or "").strip()
            url = f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}" if rno else ""
            items.append({
                "date": rdt,
                "report_nm": rnm,
                "doc_id": rno,
                "url": url,
                "md_link": make_dart_doc_link(rnm, rno, max_len=36),
                "is_today": rdt == TODAY_STR,
                "is_positive": any(w in rnm for w in POSITIVE_TRIGGERS),
                "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
            })
        return items
    except Exception:
        return []


def _determine_core_action_signal(group: str, has_red_flag: bool, pos_52w: float, pbr: float, today_disc: list) -> str:
    if has_red_flag:
        return "RED_FLAG_HALT (희석·악재공시점검)"
    if "코어" in group:
        if pos_52w is not None and pos_52w <= 35.0 and (pbr is None or pbr <= 0.75):
            return "ACCUMULATE (하단분할매수적기)"
        if pos_52w is not None and pos_52w >= 88.0:
            return "TRIM_CHECK (상단밴드리밸런싱)"
        return "STRONG_HOLD (핵심보유유지)"
    # 지정 관찰 종목
    if any(d.get("is_positive") for d in today_disc) or (pos_52w is not None and pos_52w <= 30.0):
        return "WATCH_ENTRY (신규편입검토)"
    return "WATCH (촉매·눌림목관망)"


def collect_core_and_watch(code_to_corp: dict):
    def _fetch_core_watch(item):
        sc, meta = item
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            alt_sym, _ = fetch_kr_yf_safe(sc)
            if alt_sym:
                yf_m = fetch_yf_metrics(alt_sym)

        dart_fund = fetch_dart_core_fundamentals(corp_code)
        disc = fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=20)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]

        price = rt["price"] or yf_m["price"]
        pbr = rt["pbr"] or yf_m["pbr"]
        pos_52w = yf_m["pos_52w_pct"]
        has_rf = len(red_flags) > 0
        action_sig = _determine_core_action_signal(meta["group"], has_rf, pos_52w, pbr, today_disc)

        return {
            "ticker": sc,
            "name": meta["name"],
            "stock_link": make_stock_link(meta["name"], sc, "KR"),
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "price": price,
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "ret_1w_pct": yf_m["ret_1w_pct"],
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "pos_52w_pct": pos_52w,
            "per": rt["per"] or yf_m["per"],
            "pbr": pbr,
            "roe_pct": yf_m["roe_pct"],
            "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"],
            "dart_debt_ratio_pct": dart_fund["dart_debt_ratio_pct"],
            "dart_op_margin_pct": dart_fund["dart_op_margin_pct"],
            "dart_basis": dart_fund["dart_basis"],
            "action_signal": action_sig,
            "has_red_flag": has_rf,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc[:3],
            "recent_disclosures": disc[:3],
            "latest_disclosure": disc[0] if disc else None,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))


# ==============================================================================
# 5. [3/5] 글로벌 10개 권역 ETF (1D/1W/1M/6M) & 8개국 30업종 대표주 (240종목)
# ==============================================================================
def collect_region_etfs():
    def _fetch_region_etf(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "stock_link": make_stock_link(etf["region"], etf["ticker"], "US"),
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "per": m["per"],
            "div_yield_pct": m["div_yield_pct"],
        }

    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))


def collect_country_sector_leaders():
    """8개국 x 30업종 시총 대표주(240종목) 배치 수집 + 업종 로테이션 + 글로벌 가치우량주 Top 10 추출"""
    tasks = []
    for country, rows in COUNTRY_SECTOR_LEADERS.items():
        for sector, yf_tkr, name in rows:
            tasks.append((country, sector, yf_tkr, name))

    def _fetch_leader(t):
        country, sector, yf_tkr, name = t
        m = fetch_yf_metrics(yf_tkr)
        return {
            "country": country,
            "sector": sector,
            "ticker": yf_tkr,
            "name": name,
            "stock_link": make_stock_link(name, yf_tkr, country),
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1m_pct": m["ret_1m_pct"],
            "ret_6m_pct": m["ret_6m_pct"],
            "per": m["per"],
            "pbr": m["pbr"],
            "roe_pct": m["roe_pct"],
            "div_yield_pct": m["div_yield_pct"],
        }

    with ThreadPoolExecutor(max_workers=14) as ex:
        all_rows = list(ex.map(_fetch_leader, tasks))

    by_country = {}
    by_sector = {}
    for row in all_rows:
        by_country.setdefault(row["country"], []).append(row)
        by_sector.setdefault(row["sector"], []).append(row)

    summary = []
    for country, rows in by_country.items():
        r1m = [x["ret_1m_pct"] for x in rows if x["ret_1m_pct"] is not None]
        r6m = [x["ret_6m_pct"] for x in rows if x["ret_6m_pct"] is not None]
        up_cnt = sum(1 for v in r1m if v > 0)
        sorted_1m = sorted([x for x in rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"], reverse=True)
        top3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[:3]]
        bot3 = [f"{x['name']}({x['ret_1m_pct']:+.1f}%)" for x in sorted_1m[-3:]]
        summary.append({
            "country": country,
            "total_sectors": len(rows),
            "up_1m_count": up_cnt,
            "avg_ret_1m_pct": safe_round(sum(r1m) / len(r1m), 2) if r1m else None,
            "avg_ret_6m_pct": safe_round(sum(r6m) / len(r6m), 2) if r6m else None,
            "top3_1m": top3,
            "bottom3_1m": bot3,
        })

    # 글로벌 30개 업종 로테이션 (8개국 평균 1M 수익률 순위)
    sector_rot = []
    for sec, rows in by_sector.items():
        vals = [x["ret_1m_pct"] for x in rows if x["ret_1m_pct"] is not None]
        if vals:
            best_ex = max([x for x in rows if x["ret_1m_pct"] is not None], key=lambda x: x["ret_1m_pct"])
            sector_rot.append({
                "sector": sec,
                "avg_1m_pct": safe_round(sum(vals) / len(vals), 2),
                "leader": f"{best_ex['country']}:{best_ex['name']}({best_ex['ret_1m_pct']:+.1f}%)",
            })
    sector_rot.sort(key=lambda x: x["avg_1m_pct"], reverse=True)

    # 글로벌 240종목 중 저PER·고ROE·고배당 가치 우량주 Top 10 자동 스크리닝
    value_gems = []
    for x in all_rows:
        per = x.get("per")
        roe = x.get("roe_pct")
        dy = x.get("div_yield_pct") or 0.0
        if per is not None and 0 < per <= 14.0 and roe is not None and roe >= 12.0 and dy >= 2.5:
            alpha_score = safe_round((15.0 - per) * 0.8 + min(30.0, roe) * 0.4 + min(10.0, dy) * 1.2, 1)
            value_gems.append({**x, "alpha_score": alpha_score})
    value_gems.sort(key=lambda x: x["alpha_score"], reverse=True)

    return {
        "summary": summary,
        "sector_rotation_top5": sector_rot[:5],
        "sector_rotation_bottom3": sector_rot[-3:],
        "global_value_gems_top10": value_gems[:10],
    }


# ==============================================================================
# 6. [4/5] 배당성장주 81종목 30점 스코어링 (우선주 괴리율 분석 포함) & 한·미 신규 레이더
# ==============================================================================
def _score_dividend_item(item: dict) -> dict:
    dy = item.get("div_yield_pct") or 0.0
    pbr = item.get("pbr")
    per = item.get("per")
    roe = item.get("roe_pct") or 0.0
    r6m = item.get("ret_6m_pct")

    # 1) 배당 매력도 (12점)
    s_div = min(12.0, max(0.0, dy * 2.0))
    # 2) 밸류에이션 안전마진 (10점)
    s_val = 0.0
    if pbr is not None and pbr > 0:
        if pbr <= 0.4:
            s_val += 6.0
        elif pbr <= 0.8:
            s_val += 4.5
        elif pbr <= 1.3:
            s_val += 2.5
    if per is not None and per > 0:
        if per <= 8.0:
            s_val += 4.0
        elif per <= 13.0:
            s_val += 2.5
        elif per <= 18.0:
            s_val += 1.0
    # 3) 수익성 & 눌림목 여력 (8점)
    s_prof = min(5.0, max(0.0, roe * 0.35))
    s_mom = 3.0 if (r6m is not None and -25.0 <= r6m <= 5.0) else (1.5 if r6m is not None else 1.0)

    # 4) 우선주 초과 할인 괴리 보너스 (최대 +1.5점, 총점 30.0 캡)
    pref_bonus = 0.0
    if item.get("is_preferred") and (item.get("pref_discount_pct") or 0.0) >= 38.0 and (item.get("div_spread_pct") or 0.0) >= 1.2:
        pref_bonus = 1.5

    total_30 = safe_round(min(30.0, s_div + s_val + s_prof + s_mom + pref_bonus), 1)
    item["score_30"] = total_30
    return item


def build_dividend_universe_scored(watchlist: list, core_cache: dict):
    def _eval_div(w):
        tkr = w["ticker"]
        mkt = w.get("market", "KR")
        base_meta = {
            "ticker": tkr,
            "name": w["name"],
            "stock_link": make_stock_link(w["name"], tkr, mkt),
            "market": mkt,
            "sector": w.get("sector", ""),
            "parent_ticker": w.get("parent_ticker", tkr),
            "parent_name": w.get("parent_name", w["name"]),
            "is_preferred": w.get("is_preferred", False),
        }
        if mkt == "KR" and tkr in core_cache:
            c = core_cache[tkr]
            return {
                **base_meta,
                "price": c["price"],
                "per": c["per"],
                "pbr": c["pbr"],
                "roe_pct": c.get("roe_pct"),
                "div_yield_pct": c["div_yield_pct"],
                "ret_1m_pct": c["ret_1m_pct"],
                "ret_6m_pct": c.get("ret_6m_pct"),
            }

        if mkt == "KR":
            rt = fetch_kr_realtime(tkr)
            m = fetch_yf_metrics(f"{tkr}.KS")
            if m["price"] is None:
                m = fetch_yf_metrics(f"{tkr}.KQ")
            return {
                **base_meta,
                "price": rt["price"] or m["price"],
                "per": rt["per"] or m["per"],
                "pbr": rt["pbr"] or m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": rt["div_yield"] if rt["div_yield"] is not None else m["div_yield_pct"],
                "ret_1m_pct": m["ret_1m_pct"],
                "ret_6m_pct": m["ret_6m_pct"],
            }
        else:
            m = fetch_yf_metrics(tkr)
            return {
                **base_meta,
                "price": m["price"],
                "per": m["per"],
                "pbr": m["pbr"],
                "roe_pct": m["roe_pct"],
                "div_yield_pct": m["div_yield_pct"],
                "ret_1m_pct": m["ret_1m_pct"],
                "ret_6m_pct": m["ret_6m_pct"],
            }

    with ThreadPoolExecutor(max_workers=12) as ex:
        raw_list = list(ex.map(_eval_div, watchlist))

    # 보통주-우선주 괴리율(Discount %) 및 배당수익률 스프레드(%p) 산출
    common_map = {
        x["ticker"]: x for x in raw_list
        if not x.get("is_preferred") and x.get("price") and x["price"] > 0
    }
    pref_spread_list = []
    for item in raw_list:
        if item.get("is_preferred"):
            parent = common_map.get(item.get("parent_ticker", ""))
            if parent and item.get("price") and parent.get("price"):
                disc_pct = safe_round((1.0 - (item["price"] / parent["price"])) * 100.0, 1)
                c_dy = parent.get("div_yield_pct") or 0.0
                p_dy = item.get("div_yield_pct") or 0.0
                dy_spread = safe_round(p_dy - c_dy, 2)
                item["pref_discount_pct"] = disc_pct
                item["div_spread_pct"] = dy_spread
                item["common_price"] = parent["price"]
                pref_spread_list.append({
                    "ticker": item["ticker"],
                    "name": item["name"],
                    "stock_link": item["stock_link"],
                    "parent_name": parent["name"],
                    "common_price": parent["price"],
                    "pref_price": item["price"],
                    "pref_discount_pct": disc_pct,
                    "pref_div_yield_pct": item.get("div_yield_pct"),
                    "div_spread_pct": dy_spread,
                    "signal": "초과할인매력" if (disc_pct is not None and disc_pct >= 38.0) else "적정괴리",
                })

    pref_spread_list.sort(key=lambda x: (x["pref_discount_pct"] or 0.0), reverse=True)

    scored = [_score_dividend_item(x) for x in raw_list]
    scored.sort(key=lambda x: (x["score_30"] or 0.0, x["div_yield_pct"] or 0.0), reverse=True)

    os.makedirs(CACHE_DIR, exist_ok=True)
    hist_path = os.path.join(CACHE_DIR, "dividend_rank_history.json")
    prev_ranks = {}
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                prev_ranks = json.load(f)
        except Exception:
            prev_ranks = {}

    curr_ranks = {}
    for idx, item in enumerate(scored, 1):
        tkr = item["ticker"]
        curr_ranks[tkr] = idx
        if tkr not in prev_ranks:
            item["rank_display"] = f"{idx} (NEW)"
        else:
            diff = prev_ranks[tkr] - idx
            if diff > 0:
                item["rank_display"] = f"{idx} (+{diff})"
            elif diff < 0:
                item["rank_display"] = f"{idx} ({diff})"
            else:
                item["rank_display"] = f"{idx} (0)"

    if not DRY_RUN and curr_ranks:
        try:
            with open(hist_path, "w", encoding="utf-8") as f:
                json.dump(curr_ranks, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    return {"scored": scored, "pref_spread_top8": pref_spread_list[:8]}


def _classify_trigger_weight(report_nm: str):
    if any(k in report_nm for k in ("공개매수", "소각", "기업가치제고", "밸류업")):
        return 5, "자사주소각/밸류업/공개매수 (5점)"
    if any(k in report_nm for k in ("감액배당", "자본준비금", "대량보유", "최대주주변경")):
        return 4, "감액배당/지분변동/행동주의 (4점)"
    if any(k in report_nm for k in ("배당", "자기주식", "임원ㆍ주요주주", "임원·주요주주")):
        return 3, "배당/자사주/임원장내매수 (3점)"
    return 2, "대규모수주/단일판매 (2점)"


def scan_kr_new_radar(excluded_codes: set):
    """한국 OpenDART 유가증권(Y)·코스닥(K) 분리 스캔 + 밸류에이션 가산점 결합 신규 촉매 레이더"""
    radar_map = {}
    if not DART_API_KEY:
        return {"daily": [], "weekly": [], "monthly": []}

    # 비상장법인 노이즈를 원천 배제하기 위해 corp_cls='Y'(코스피), 'K'(코스닥) 분리 조회
    for corp_cls in ("Y", "K"):
        for page in range(1, 7):
            try:
                res = HTTP.get(
                    f"{DART_API_BASE}/list.json",
                    params={
                        "crtfc_key": DART_API_KEY,
                        "corp_cls": corp_cls,
                        "bgn_de": D30_STR,
                        "end_de": TODAY_STR,
                        "page_no": page,
                        "page_count": 100,
                    },
                    timeout=12,
                ).json()
                if res.get("status") != "000":
                    break
                rows = res.get("list") or []
                if not rows:
                    break
                for d in rows:
                    sc = (d.get("stock_code") or "").strip()
                    cname = (d.get("corp_name") or "").strip()
                    if not re.match(r"^\d{6}$", sc) or sc in excluded_codes:
                        continue
                    if any(noise in cname for noise in ("스팩", "리츠", "맥쿼리", "펀드")):
                        continue
                    rnm = (d.get("report_nm") or "").strip()
                    rdt = (d.get("rcept_dt") or "").strip()
                    rno = (d.get("rcept_no") or "").strip()
                    if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                        w_score, reason = _classify_trigger_weight(rnm)
                        entry = radar_map.setdefault(sc, {
                            "ticker": sc,
                            "name": cname,
                            "stock_link": make_stock_link(cname, sc, "KR"),
                            "market": "KOSPI" if corp_cls == "Y" else "KOSDAQ",
                            "events": [],
                            "daily_cnt": 0,
                            "weekly_cnt": 0,
                            "monthly_cnt": 0,
                            "score": 0,
                            "catalyst_type": reason,
                        })
                        # 동일 접수번호 중복 방지
                        if not any(ev.get("doc_id") == rno for ev in entry["events"]):
                            entry["events"].append({
                                "date": rdt,
                                "title": rnm,
                                "doc_id": rno,
                                "url": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}",
                                "md_link": make_dart_doc_link(rnm, rno, max_len=36),
                            })
                            entry["monthly_cnt"] += 1
                            if rdt >= YESTERDAY_STR:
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
    # 상위 후보군 25개에 대해 실시간 시세/PER/PBR/배당률 병렬 보강 및 저평가 가산점 부여
    pre_sorted = sorted(all_hits, key=lambda x: x["score"], reverse=True)[:25]

    def _enrich_kr_radar(item):
        rt = fetch_kr_realtime(item["ticker"])
        pbr = rt.get("pbr")
        dy = rt.get("div_yield")
        val_bonus = 0
        if pbr is not None and 0 < pbr <= 0.7:
            val_bonus += 3
        if dy is not None and dy >= 4.0:
            val_bonus += 2
        item["score"] += val_bonus
        item["metrics"] = rt
        item["events"].sort(key=lambda e: e["date"], reverse=True)
        item["events"] = item["events"][:3]
        return item

    with ThreadPoolExecutor(max_workers=8) as ex:
        enriched = list(ex.map(_enrich_kr_radar, pre_sorted))

    daily_top = sorted([x for x in enriched if x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    weekly_top = sorted([x for x in enriched if x["weekly_cnt"] > 0 or x["daily_cnt"] > 0], key=lambda x: x["score"], reverse=True)[:5]
    monthly_top = sorted(enriched, key=lambda x: (x["score"], x["monthly_cnt"]), reverse=True)[:5]

    return {"daily": daily_top, "weekly": weekly_top, "monthly": monthly_top}


def _load_sec_cik_to_ticker() -> dict:
    """SEC 공식 company_tickers.json 일일 캐시 로드 (CIK 10자리 -> Ticker)"""
    os.makedirs(CACHE_DIR, exist_ok=True)
    cache_file = os.path.join(CACHE_DIR, f"sec_cik_map_{TODAY_STR}.json")
    if os.path.exists(cache_file):
        try:
            with open(cache_file, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    cik_map = {}
    try:
        r = HTTP.get(
            "https://www.sec.gov/files/company_tickers.json",
            headers={"User-Agent": SEC_USER_AGENT, "Accept": "application/json"},
            timeout=12,
        )
        if r.status_code == 200:
            raw = r.json()
            for _, v in raw.items():
                cik_str = str(v.get("cik_str", "")).zfill(10)
                tkr = str(v.get("ticker", "")).strip().upper()
                if cik_str and tkr:
                    cik_map[cik_str] = {"ticker": tkr, "title": v.get("title", tkr)}
            with open(cache_file, "w", encoding="utf-8") as f:
                json.dump(cik_map, f, ensure_ascii=False)
    except Exception:
        pass
    return cik_map


def scan_us_new_radar(excluded_tickers: set):
    """
    미국 공시·촉매 정밀 레이더:
    1) SEC EDGAR 고신뢰 이벤트 서식 실시간 Atom 피드 (SC 13D, SC 13D/A, SC TO-T, SC 13E-3) + CIK 매핑
    2) YF-CATALYST-SCAN (우량 미국 저PER·고배당 가치 후보 병렬 스캔)
    """
    cik_map = _load_sec_cik_to_ticker()
    sec_candidates = {}

    sec_forms = [
        ("SC 13D", 5, "행동주의·5%신규지분"),
        ("SC 13D/A", 4, "행동주의·지분추가/변경"),
        ("SC TO-T", 6, "공개매수(Tender Offer)"),
        ("SC 13E-3", 6, "자진상폐(Going Private)"),
    ]
    for form_type, base_w, cat_desc in sec_forms:
        try:
            url = (
                "https://www.sec.gov/cgi-bin/browse-edgar?action=getcurrent"
                f"&type={requests.utils.quote(form_type)}&company=&dateb=&owner=include&start=0&count=40&output=atom"
            )
            r = HTTP.get(url, headers={"User-Agent": SEC_USER_AGENT}, timeout=10)
            if r.status_code == 200 and "<entry>" in r.text:
                root = ET.fromstring(r.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for entry in root.findall("atom:entry", ns):
                    title_txt = entry.findtext("atom:title", default="", namespaces=ns)
                    updated_txt = entry.findtext("atom:updated", default="", namespaces=ns)[:10]
                    link_el = entry.find("atom:link", ns)
                    href = link_el.attrib.get("href", "") if link_el is not None else ""
                    ciks = re.findall(r"\((\d{10})\)", title_txt)
                    if not ciks:
                        continue
                    target_cik = ciks[-1]
                    meta = cik_map.get(target_cik)
                    if not meta:
                        continue
                    tkr = meta["ticker"]
                    if tkr in excluded_tickers or len(tkr) > 5 or "." in tkr:
                        continue
                    rec = sec_candidates.setdefault(tkr, {
                        "ticker": tkr,
                        "name": meta["title"],
                        "stock_link": make_stock_link(meta["title"], tkr, "US"),
                        "market": "US",
                        "source": "SEC_EDGAR",
                        "catalyst_type": cat_desc,
                        "score": 0,
                        "events": [],
                    })
                    if not any(e.get("url") == href for e in rec["events"]):
                        rec["score"] += base_w
                        short_title = f"[{form_type}] {clean_cell_text(title_txt, max_len=50)}"
                        rec["events"].append({
                            "date": updated_txt or TODAY_DASH,
                            "title": short_title,
                            "url": href,
                            "md_link": make_sec_doc_link(short_title, href, max_len=46),
                        })
        except Exception:
            continue

    # YF-CATALYST-SCAN: 우량 미국 저PER·고배당 가치 후보 병렬 스캔
    yf_catalyst_pool = [
        ("TGT", "Target Corp"), ("CMCSA", "Comcast"), ("CVS", "CVS Health"),
        ("BMY", "Bristol-Myers Squibb"), ("MDT", "Medtronic"), ("UPS", "United Parcel Service"),
        ("DE", "Deere & Co"), ("LOW", "Lowe's"), ("HD", "Home Depot"),
        ("USB", "U.S. Bancorp"), ("TFC", "Truist Financial"), ("PNC", "PNC Financial"),
        ("MET", "MetLife"), ("AFL", "Aflac"), ("ALL", "Allstate"),
        ("GIS", "General Mills"), ("KHC", "Kraft Heinz"), ("HSY", "Hershey"),
        ("O", "Realty Income"), ("VICI", "VICI Properties"),
    ]
    pool_to_scan = [(t, n) for t, n in yf_catalyst_pool if t not in excluded_tickers and t not in sec_candidates]

    def _scan_yf_pool_item(pair):
        tkr, cname = pair
        m = fetch_yf_metrics(tkr)
        if m["price"] is None:
            return None
        dy = m["div_yield_pct"] or 0.0
        per = m["per"] or 99.0
        if dy >= 3.0 or (0 < per <= 14.0):
            score = int(round(dy * 1.5 + (15.0 - min(15.0, per)) * 0.5))
            yf_url = f"https://finance.yahoo.com/quote/{tkr}"
            ev_title = f"가치·배당 촉매 (PER {m['per']}배 · 배당 {m['div_yield_pct']}%)"
            return {
                "ticker": tkr,
                "name": cname,
                "stock_link": make_stock_link(cname, tkr, "US"),
                "market": "US",
                "source": "YF-CATALYST",
                "catalyst_type": "저PER·고배당 가치매력",
                "score": max(3, score),
                "events": [{
                    "date": TODAY_DASH,
                    "title": ev_title,
                    "url": yf_url,
                    "md_link": make_sec_doc_link(ev_title, yf_url, max_len=44),
                }],
                "metrics": m,
            }
        return None

    with ThreadPoolExecutor(max_workers=8) as ex:
        yf_hits = [x for x in ex.map(_scan_yf_pool_item, pool_to_scan) if x is not None]

    sec_ranked = sorted(sec_candidates.values(), key=lambda x: x["score"], reverse=True)[:8]
    with ThreadPoolExecutor(max_workers=6) as ex:
        sec_metrics = list(ex.map(lambda x: fetch_yf_metrics(x["ticker"]), sec_ranked))
    for item, m in zip(sec_ranked, sec_metrics):
        item["metrics"] = m
        item["events"] = item["events"][:3]

    yf_ranked = sorted(yf_hits, key=lambda x: x["score"], reverse=True)[:5]
    combined_monthly = sorted(sec_ranked + yf_ranked, key=lambda x: x["score"], reverse=True)[:5]

    return {
        "daily": sec_ranked[:5],
        "weekly": sec_ranked[:5],
        "monthly": combined_monthly,
    }


# ==============================================================================
# 7. [5/5] AI 버크셔 4인 거장 + 감사관 리포트 생성 (503 재시도 + 무중단 정량 폴백)
# ==============================================================================
def _build_executive_kpi_block(payload: dict) -> list:
    macro = payload.get("macro_7", {})
    core_list = payload.get("core_and_watch_8", [])
    rf_names = [x["name"] for x in core_list if x.get("has_red_flag")]
    rf_summary = f"🚨 경보 ({', '.join(rf_names)})" if rf_names else "CLEAN (전 종목 특이 악재 없음)"

    today_cnt = sum(len(x.get("today_disclosures") or []) for x in core_list)
    div_top1 = (payload.get("dividend_top30") or [{}])[0]
    div_top1_str = f"{div_top1.get('name', 'N/A')} ({div_top1.get('score_30', 'N/A')}점 · 배당 {div_top1.get('div_yield_pct', 'N/A')}%)"

    kr_d = (payload.get("kr_new_radar") or {}).get("daily") or (payload.get("kr_new_radar") or {}).get("weekly") or []
    kr_top1 = f"{kr_d[0]['name']}({kr_d[0]['ticker']})" if kr_d else "특이 신규 포착 없음"

    us_d = (payload.get("us_new_radar") or {}).get("daily") or []
    us_top1 = f"{us_d[0]['name']}({us_d[0]['ticker']})" if us_d else "SEC 특이공시 없음"

    return [
        "### 📌 [5초 요약] AI Berkshire 핵심 감사 대시보드",
        "| 점검 항목 | 실시간 판정 및 핵심 요약 |",
        "| --- | --- |",
        f"| **거시·신용 국면** | **{macro.get('regime', 'N/A')}** |",
        f"| **코어·관찰 Red Flag** | **{rf_summary}** (금일 코어·관찰 신규 공시: {today_cnt}건) |",
        f"| **배당성장 유니버스 1위** | **{div_top1_str}** |",
        f"| **신규 공시 레이더 최우선** | 🇰🇷 **{kr_top1}** · 🇺🇸 **{us_top1}** |",
        "",
    ]


def _build_quantitative_fallback_report(payload: dict, last_err: Exception) -> str:
    """Gemini API 일시 장애(503/429) 시에도 메일과 아티팩트 발송이 중단되지 않는 무중단 정량 폴백 리포트"""
    macro = payload.get("macro_7", {})
    lines = [
        "> **[시스템 자동 폴백 안내]** 현재 Gemini API 서버 일시 과부하로 인해, "
        "수집된 실시간 정량 원장(JSON) 기반의 **무중단 감사 브리핑**으로 자동 대체 발송되었습니다.",
        f"> - 기준 시각: `{NOW_KST}` ({SESSION_LABEL}) / 사유: `{str(last_err)[:160]}`",
        "",
    ]
    lines.extend(_build_executive_kpi_block(payload))

    lines.extend([
        f"## 1. [거시환경 & 7대 매크로 지표 (1D · 1W · 1M · 6M) 기관 국면 진단] — `{macro.get('regime', 'N/A')}`",
        "| 지표명 | 출처 | 최신값 | 1D 변화 | 1W 변화 | 1M 변화 | 6M 변화 |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ])
    for ind in macro.get("indicators", []):
        lines.append(
            f"| {ind.get('name')} | {ind.get('source')} | {ind.get('latest')} | "
            f"{ind.get('chg_1d')} | {ind.get('chg_1w')} | {ind.get('chg_1m')} | {ind.get('chg_6m')} |"
        )

    lines.extend([
        "",
        "## 2. [코어 보유 4종목 & 지정 관찰 4종목 정밀 점검표 및 실행 의견]",
        "| 구분 | 종목명(링크) | 목표밴드 | 현재가(1D) | 52주위치 | PER/PBR | 배당률 | DART재무(부채/영익률) | 실행 시그널 | 최신 공시 원문(링크) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for item in payload.get("core_and_watch_8", []):
        latest_obj = item.get("latest_disclosure") or {}
        latest_link = latest_obj.get("md_link") or "특이공시 없음"
        if latest_obj.get("date"):
            latest_link = f"[{latest_obj['date'][4:]}] {latest_link}"
        rf_tag = " **RED FLAG**" if item.get("has_red_flag") else ""
        dart_str = f"{item.get('dart_debt_ratio_pct')}% / {item.get('dart_op_margin_pct')}% ({item.get('dart_basis')})"
        lines.append(
            f"| {item.get('group')} | {item.get('stock_link')} | {item.get('weight_band')} | "
            f"{item.get('price')} ({item.get('chg_1d_pct')}%) | {item.get('pos_52w_pct')}% | "
            f"{item.get('per')} / {item.get('pbr')} | {item.get('div_yield_pct')}% | "
            f"{dart_str} | {item.get('action_signal')} | {latest_link}{rf_tag} |"
        )

    lines.extend([
        "",
        "## 3. [글로벌 10개 권역 ETF (1D · 1W · 1M · 6M) & 8개국 30업종 로테이션 요약]",
        "| 권역(링크) | 현재가($) | 1D(%) | 1W(%) | 1M(%) | 6M(%) | PER | 배당률(%) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for etf in payload.get("region_etfs_10", []):
        lines.append(
            f"| {etf.get('stock_link')} | {etf.get('price')} | "
            f"{etf.get('chg_1d_pct')} | {etf.get('ret_1w_pct')} | {etf.get('ret_1m_pct')} | "
            f"{etf.get('ret_6m_pct')} | {etf.get('per')} | {etf.get('div_yield_pct')} |"
        )

    lines.extend([
        "",
        "### (3-2) 글로벌 240개 대표주 내 저PER·고ROE·고배당 가치 우량주 Top 10",
        "| 국가 | 업종 | 종목명(링크) | 현재가 | 1M(%) | PER | PBR | ROE(%) | 배당률(%) | 알파점수 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for g in payload.get("global_value_gems_top10", [])[:10]:
        lines.append(
            f"| {g.get('country')} | {g.get('sector')} | {g.get('stock_link')} | {g.get('price')} | "
            f"{g.get('ret_1m_pct')} | {g.get('per')} | {g.get('pbr')} | {g.get('roe_pct')} | "
            f"{g.get('div_yield_pct')} | **{g.get('alpha_score')}** |"
        )

    lines.extend([
        "",
        "## 4. [배당성장주 유니버스 Top 15 (30점 만점 · 순위변동) & 우선주 괴리율 분석]",
        "| 순위(변동) | 종목명(링크) | 시장 | 섹터 | 현재가 | PER | PBR | 배당률(%) | 종합점수 |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    for d in payload.get("dividend_top30", [])[:15]:
        lines.append(
            f"| {d.get('rank_display')} | {d.get('stock_link')} | {d.get('market')} | "
            f"{d.get('sector')} | {d.get('price')} | {d.get('per')} | {d.get('pbr')} | "
            f"{d.get('div_yield_pct')} | **{d.get('score_30')}** |"
        )

    lines.extend([
        "",
        "### (4-2) 국내 핵심 우선주 괴리율 및 초과 배당수익률 Top 8",
        "| 우선주(링크) | 보통주가 | 우선주가 | 할인 괴리율(%) | 우선주 배당률(%) | 초과배당(%p) | 판정 |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ])
    for p in payload.get("preferred_spread_top8", []):
        lines.append(
            f"| {p.get('stock_link')} | {p.get('common_price')} | {p.get('pref_price')} | "
            f"**{p.get('pref_discount_pct')}%** | {p.get('pref_div_yield_pct')}% | +{p.get('div_spread_pct')}%p | {p.get('signal')} |"
        )

    lines.extend([
        "",
        "## 5. [한·미 전 시장 미편입 신규 공시·촉매 레이더 (일간 · 주간 · 월간)]",
        "### (5-1) 한국 OpenDART 신규 촉매 포착 (코스피·코스닥 전수 스캔)",
        "| 구분 | 종목명(링크) | 시장 | 현재가(1D) | PER/PBR | 배당률 | 촉매유형 | 공시 원문(링크) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    seen_kr_links = set()
    for period_label, key in [("일간(긴급)", "daily"), ("주간(7일)", "weekly"), ("월간(30일)", "monthly")]:
        for k in payload.get("kr_new_radar", {}).get(key, [])[:4]:
            tkr = k.get("ticker")
            if tkr in seen_kr_links and key != "daily":
                continue
            seen_kr_links.add(tkr)
            m = k.get("metrics") or {}
            ev = (k.get("events") or [{}])[0]
            ev_md = f"[{ev.get('date', '')[4:]}] {ev.get('md_link', 'N/A')}"
            lines.append(
                f"| {period_label} | {k.get('stock_link')} | {k.get('market')} | "
                f"{m.get('price')} ({m.get('chg_pct')}%) | {m.get('per')} / {m.get('pbr')} | "
                f"{m.get('div_yield')}% | {k.get('catalyst_type')} | {ev_md} |"
            )

    lines.extend([
        "",
        "### (5-2) 미국 SEC EDGAR (13D · 공개매수 · 상폐) & 가치촉매 포착",
        "| 구분 | 종목명(링크) | 탐지출처 | 현재가(1D) | PER/PBR | 배당률 | 촉매유형 | 공시·촉매 원문(링크) |",
        "| --- | --- | --- | --- | --- | --- | --- | --- |",
    ])
    seen_us_links = set()
    for period_label, key in [("SEC실시간", "daily"), ("가치·종합", "monthly")]:
        for u in payload.get("us_new_radar", {}).get(key, [])[:5]:
            tkr = u.get("ticker")
            if tkr in seen_us_links:
                continue
            seen_us_links.add(tkr)
            m = u.get("metrics") or {}
            ev = (u.get("events") or [{}])[0]
            ev_md = f"[{ev.get('date', '')}] {ev.get('md_link', 'N/A')}"
            lines.append(
                f"| {period_label} | {u.get('stock_link')} | {u.get('source')} | "
                f"{m.get('price')} ({m.get('chg_1d_pct')}%) | {m.get('per')} / {m.get('pbr')} | "
                f"{m.get('div_yield_pct')}% | {u.get('catalyst_type')} | {ev_md} |"
            )

    return "\n".join(lines)


def generate_ai_report(payload: dict) -> str:
    if not GEMINI_API_KEY or genai is None:
        return _build_quantitative_fallback_report(payload, RuntimeError("GEMINI_API_KEY 미설정"))

    client = genai.Client(api_key=GEMINI_API_KEY)
    safe_json = json.dumps(payload, ensure_ascii=False).replace(" | ", " · ")

    prompt = f"""
너는 워렌 버핏, 찰리 멍거, 단융핑, 리루 4인의 거장으로 구성된 'AI 버크셔 투자감사위원회'이자 증거기반 회계·공시 감사관('깐깐한 김이사')이다.
아래 실시간 통합 원장(JSON)을 바탕으로 투자 의사결정용 종합 감사 리포트를 한국어 마크다운으로 작성하라.

[엄격 준수 규칙]:
1. 원장에 없는 숫자나 공시번호(`doc_id`), URL을 절대 지어내지 말고 결측치는 `N/A`로 표기하라.
2. **하이퍼링크 필수 반영 규칙**: 모든 표와 본문에서 종목명은 원장의 `stock_link`(`[**종목명**](URL) (티커)`)를 그대로 사용하고, 공시 내역은 반드시 `md_link`(`[**공시제목**](URL)`) 형식의 클릭 가능한 하이퍼링크로 출력하라.
3. 모든 마크다운 표 셀 내부에는 절대 `|` 기호를 넣지 마라. (구분 필요 시 `·` 사용)
4. [이중 트랙 판정 규율]:
   - Track A(한국 저PBR·순현금·자사주소각 특수상황주): DART 재무건전성(부채비율·영업이익률), 52주 위치, 자사주 소각·감액배당 촉매, 액션 시그널(`ACCUMULATE`, `STRONG_HOLD`, `TRIM_CHECK`, `WATCH_ENTRY`)을 최우선 평가하라.
   - Track B(글로벌·국내 배당성장복리주 & 우선주 괴리율): ROE, 배당수익률, 보통주 대비 우선주 할인 괴리율(`preferred_spread_top8`), 글로벌 240종목 내 저PER·고ROE 가치우량주(`global_value_gems_top10`)를 정밀 분석하라.
5. 리포트 최상단에 `### 📌 [5초 요약] AI Berkshire 핵심 감사 대시보드` 표를 먼저 배치한 뒤, 아래 6개 섹션 구조를 빠짐없이 작성하라:
   - `## 1. [거시환경 & 7대 매크로 지표 (1D · 1W · 1M · 6M) 기관 국면 진단]`
   - `## 2. [코어 보유 4종목 & 지정 관찰 4종목 정밀 점검표 및 실행 의견]` (DART 재무비율, 액션 시그널, 최신 공시 하이퍼링크 필수 포함)
   - `## 3. [글로벌 10개 권역 ETF (1D · 1W · 1M · 6M) & 8개국 업종 로테이션 · 가치우량주 Top 10]`
   - `## 4. [배당성장주 유니버스 Top 15 (30점 만점 · 순위변동) & 우선주 괴리율 분석]`
   - `## 5. [한·미 전 시장 미편입 신규 공시·촉매 레이더 (일간 · 주간 · 월간)]` (현재가·PER·PBR·배당률 및 공시 원문 하이퍼링크 필수 포함)
   - `## 6. [AI 버크셔 4인 거장 합의 & 깐깐한 김이사 최종 감사 총평]`

[기준 시각]: {NOW_KST} ({SESSION_LABEL})
[실시간 통합 원장 JSON]:
{safe_json}
"""

    candidate_models = [
        "gemini-3.8-flash",
        "gemini-3.5-flash-lite",
        "gemini-3.8-pro",
        "gemini-4-hydrogen",
    ]
    blocked_keywords = (
        "omni", "nano-banana", "image", "tts", "embedding", "aqa",
        "2.5", "2.0", "4-neon", "4-carbon",
    )

    last_err = None
    tried = set()

    def _try_models(model_list):
        nonlocal last_err
        for m_name in model_list:
            clean_name = m_name.replace("models/", "").strip()
            if not clean_name or clean_name in tried:
                continue
            if any(bad in clean_name.lower() for bad in blocked_keywords):
                continue
            tried.add(clean_name)

            for attempt in range(1, 4):
                try:
                    resp = client.models.generate_content(
                        model=clean_name,
                        contents=prompt,
                        config=types.GenerateContentConfig(temperature=0.15),
                    )
                    text = getattr(resp, "text", None)
                    if text and text.strip():
                        print(f"✅ AI 리포트 생성 완료 (사용 모델: {clean_name}, 시도: {attempt}회)")
                        return text.strip()
                except Exception as e:
                    last_err = e
                    err_str = str(e)
                    print(f"⚠️ 모델 {clean_name} 호출 재시도/폴백 ({attempt}/3): {err_str[:200]}")
                    if "503" in err_str or "UNAVAILABLE" in err_str:
                        time.sleep(3.0 * attempt)
                        continue
                    time.sleep(1.0)
                    break
        return None

    res_text = _try_models(candidate_models)
    if res_text:
        return res_text

    try:
        discovered = [
            m.name for m in client.models.list()
            if "gemini" in getattr(m, "name", "").lower()
            and not any(bad in getattr(m, "name", "").lower() for bad in blocked_keywords)
            and "generateContent" in (
                getattr(m, "supported_actions", None)
                or getattr(m, "supported_generation_methods", None)
                or []
            )
        ]
        res_text = _try_models(discovered[:6])
        if res_text:
            return res_text
    except Exception as e:
        last_err = e

    print(f"🛡️ 모든 Gemini 모델 일시 장애로 무중단 정량 폴백 리포트를 생성합니다. (사유: {last_err})")
    return _build_quantitative_fallback_report(payload, last_err or RuntimeError("Gemini API Unavailable"))


# ==============================================================================
# 8. 4색 전용 시맨틱 하이라이팅 & 네이버 메일 인라인 HTML 표 서식 렌더링
# ==============================================================================
def _highlight_plain_segment(seg: str) -> str:
    blue_terms = (
        "신대양제지", "남화산업", "동아지질", "F&F홀딩스",
        "텔코웨어", "KZ정밀", "INVENI", "SNT홀딩스",
    )
    for term in blue_terms:
        seg = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#1d4ed8;font-weight:700;">\1</span>',
            seg,
        )

    green_terms = (
        "적극보유", "STRONG_HOLD", "ACCUMULATE", "보유유지", "HOLD",
        "RISK-ON", "위험선호", "CLEAN", "초과할인매력",
    )
    for term in green_terms:
        seg = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#15803d;font-weight:700;">\1</span>',
            seg,
        )

    red_terms = (
        "매도", "제외", "AVOID", "RED FLAG", "RED_FLAG_HALT",
        "RISK-OFF", "위험회피", "신용경색", "INVALIDATED",
    )
    for term in red_terms:
        seg = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#dc2626;font-weight:700;">\1</span>',
            seg,
        )

    purple_terms = (
        "주식소각", "자사주", "공개매수", "기업가치제고", "밸류업", "감액배당", "우선주",
        "SC 13D", "SC TO-T", "SC 13E-3", "YF-CATALYST", "TRIM_CHECK", "WATCH_ENTRY", "비중축소", "관망", "WATCH",
    )
    for term in purple_terms:
        seg = re.sub(
            rf"(?<![\w>])({re.escape(term)})(?![\w<])",
            r'<span style="color:#7e22ce;font-weight:700;">\1</span>',
            seg,
        )
    return seg


def apply_four_color_highlights(html_fragment: str) -> str:
    """HTML 태그(<a href=...>, <span> 등) 내부 속성을 건드리지 않고 순수 텍스트 노드에만 4색 시맨틱 강조 적용"""
    parts = re.split(r"(<[^>]+>)", html_fragment)
    for idx in range(0, len(parts), 2):
        if parts[idx]:
            parts[idx] = _highlight_plain_segment(parts[idx])
    return "".join(parts)


def _inline_fmt(text: str) -> str:
    t = text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
    t = t.replace("&lt;br&gt;", "<br>").replace("&lt;br/&gt;", "<br>")
    t = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", t)
    t = re.sub(r"`(.+?)`", r'<code style="background:#f1f5f9;padding:1px 4px;border-radius:3px;font-size:12px;">\1</code>', t)
    t = re.sub(
        r"\[([^\]]+)\]\((https?://[^\)]+)\)",
        r'<a href="\2" target="_blank" rel="noopener noreferrer" style="color:#1d4ed8;text-decoration:underline;font-weight:600;">\1</a>',
        t,
    )
    return apply_four_color_highlights(t)


def _flush_table(rows: list) -> str:
    if not rows:
        return ""
    parsed = []
    for r in rows:
        cells = [c.strip() for c in r.strip().strip("|").split("|")]
        if all(re.match(r"^:?-{2,}:?$", c) for c in cells if c):
            continue
        parsed.append(cells)

    if not parsed:
        return ""

    out = [
        '<table style="border-collapse:collapse;width:100%;margin:10px 0 18px 0;'
        'font-size:12px;line-height:1.45;border:1px solid #cbd5e1;">'
    ]
    for r_idx, cells in enumerate(parsed):
        out.append("<tr>")
        tag = "th" if r_idx == 0 else "td"
        bg = "#f1f5f9" if r_idx == 0 else ("#ffffff" if r_idx % 2 == 1 else "#f8fafc")
        fw = "700" if r_idx == 0 else "400"
        for c in cells:
            out.append(
                f'<{tag} style="border:1px solid #cbd5e1;padding:6px 7px;background:{bg};'
                f'font-weight:{fw};text-align:left;vertical-align:top;">{_inline_fmt(c)}</{tag}>'
            )
        out.append("</tr>")
    out.append("</table>")
    return "".join(out)


def markdown_to_email_html(md_text: str) -> str:
    """네이버 메일 클라이언트용 인라인 CSS HTML 변환기 (표 서식 + 하이퍼링크 + 4색 시맨틱 강조)"""
    lines = md_text.splitlines()
    html_parts = [
        '<!DOCTYPE html><html><head><meta charset="utf-8"></head>'
        '<body style="font-family:-apple-system,BlinkMacSystemFont,\'Malgun Gothic\',\'Apple SD Gothic Neo\',sans-serif;'
        'color:#1f2937;line-height:1.6;max-width:1100px;margin:0 auto;padding:18px;background:#ffffff;">'
        '<div style="border-bottom:2px solid #1d4ed8;padding-bottom:10px;margin-bottom:16px;">'
        '<div style="font-size:18px;font-weight:800;color:#1d4ed8;">📊 AI Berkshire 글로벌 투자·공시 감사 브리핑 (v8.0)</div>'
        f'<div style="font-size:12px;color:#4b5563;margin-top:4px;">기준 시각: {NOW_KST} | 실행 세션: {SESSION_LABEL} | '
        '색상 범례: <span style="color:#1d4ed8;font-weight:700;">■ 핵심종목/원문링크</span> · '
        '<span style="color:#15803d;font-weight:700;">■ 매수/보유/긍정</span> · '
        '<span style="color:#dc2626;font-weight:700;">■ 경고/회피</span> · '
        '<span style="color:#7e22ce;font-weight:700;">■ 특수상황/촉매</span></div>'
        "</div>"
    ]

    table_buf = []
    for line in lines:
        s = line.strip()
        if s.startswith("|") and s.endswith("|"):
            table_buf.append(s)
            continue
        if table_buf:
            html_parts.append(_flush_table(table_buf))
            table_buf = []

        if not s:
            html_parts.append('<div style="height:6px;"></div>')
        elif s == "---":
            html_parts.append('<hr style="border:none;border-top:1px solid #cbd5e1;margin:16px 0;">')
        elif s.startswith("### "):
            html_parts.append(f'<h3 style="font-size:14.5px;color:#1e293b;margin:14px 0 6px 0;">{_inline_fmt(s[4:])}</h3>')
        elif s.startswith("## "):
            html_parts.append(
                f'<h2 style="font-size:16px;color:#0f172a;border-left:4px solid #1d4ed8;'
                f'padding-left:8px;margin:20px 0 8px 0;">{_inline_fmt(s[3:])}</h2>'
            )
        elif s.startswith("# "):
            html_parts.append(f'<h1 style="font-size:18px;color:#0f172a;margin:18px 0 10px 0;">{_inline_fmt(s[2:])}</h1>')
        elif s.startswith("> "):
            html_parts.append(
                f'<div style="border-left:3px solid #7e22ce;background:#faf5ff;padding:8px 12px;'
                f'margin:8px 0;font-size:13px;">{_inline_fmt(s[2:])}</div>'
            )
        elif s.startswith("- ") or s.startswith("* "):
            html_parts.append(f'<div style="margin:3px 0 3px 12px;font-size:13.5px;">• {_inline_fmt(s[2:])}</div>')
        else:
            html_parts.append(f'<p style="margin:4px 0;font-size:13.5px;">{_inline_fmt(s)}</p>')

    if table_buf:
        html_parts.append(_flush_table(table_buf))

    html_parts.append(
        '<div style="margin-top:24px;padding-top:10px;border-top:1px solid #e2e8f0;font-size:11.5px;color:#64748b;">'
        "※ 본 리포트는 OpenDART · SEC EDGAR · FRED · Yahoo Finance 실시간 원장 데이터 기반 자동 감사 자료이며, "
        "표 내 종목명 및 공시 제목을 클릭하면 공식 원문 페이지로 즉시 이동합니다."
        "</div></body></html>"
    )
    return "\n".join(html_parts)


def save_local_artifacts(report_md: str, report_html: str, payload: dict):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.html")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")

    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_md)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(report_html)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)

    print(f"✅ [아티팩트 저장 완료] {md_path}, {html_path}, {json_path}")
    return {"md": md_path, "html": html_path, "json": json_path}


def send_naver_email(subject: str, body_md: str, body_html: str) -> bool:
    if DRY_RUN:
        print("🛡️ DRY_RUN 활성화: 외부 메일 발송을 생략합니다.")
        return False
    if not NAVER_APP_PASS:
        print("⚠️ NAVER_APP_PASS 시크릿이 비어 있어 메일 발송을 건너뜁니다.")
        return False

    from email.mime.multipart import MIMEMultipart
    from email.mime.text import MIMEText

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_md, "plain", "utf-8"))
    msg.attach(MIMEText(body_html, "html", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")
    return True


def update_google_doc(report_md: str) -> bool:
    if DRY_RUN or not GOOGLE_DOC_ID or not GCP_SA_JSON:
        return False
    try:
        from google.oauth2 import service_account
        from googleapiclient.discovery import build

        sa_info = json.loads(GCP_SA_JSON)
        creds = service_account.Credentials.from_service_account_info(
            sa_info, scopes=["https://www.googleapis.com/auth/documents"]
        )
        service = build("docs", "v1", credentials=creds)
        doc = service.documents().get(documentId=GOOGLE_DOC_ID).execute()
        end_idx = doc.get("body", {}).get("content", [{}])[-1].get("endIndex", 2)
        reqs = []
        if end_idx > 2:
            reqs.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}})
        reqs.append({"insertText": {"location": {"index": 1}, "text": report_md}})
        service.documents().batchUpdate(documentId=GOOGLE_DOC_ID, body={"requests": reqs}).execute()
        print(f"✅ [Google Docs 동기화 완료] ID: {GOOGLE_DOC_ID[:8]}...")
        return True
    except Exception as e:
        print(f"⚠️ Google Docs 동기화 건너뜀: {e}")
        return False


# ==============================================================================
# 9. 메인 파이프라인 오케스트레이터
# ==============================================================================
def main():
    t0 = time.time()
    print(f"🚀 AI Berkshire Pipeline v8.0 시작 (mode={RUN_MODE}, session={SESSION_LABEL}, dry_run={DRY_RUN}, 시각={NOW_KST})")

    print("⏳ [1/5] 7대 거시지표(FRED·미재무부·YF 4중 통합) & OpenDART 기업코드 일일캐시 병렬 수집 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        fut_macro = ex.submit(collect_macro_7_indicators)
        fut_dart = ex.submit(get_corp_map)
        macro_7 = fut_macro.result()
        dart_maps = fut_dart.result()

    code_to_corp = dart_maps.get("code_to_corp", {})
    watchlist = load_dividend_watchlist()

    print("⏳ [2/5] 코어 4종목 · 지정 관찰 4종목 시세·52주위치·DART 재무비율·공시 원문 링크·시그널 산출 중...")
    core_watch_8 = collect_core_and_watch(code_to_corp)
    core_cache = {x["ticker"]: x for x in core_watch_8}

    print("⏳ [3/5] 글로벌 10개 권역 ETF & 8개국 30업종 대표주(240종목) 배치 분석 · 가치우량주 Top 10 추출 중...")
    with ThreadPoolExecutor(max_workers=2) as ex:
        fut_etf = ex.submit(collect_region_etfs)
        fut_leaders = ex.submit(collect_country_sector_leaders)
        region_etfs_10 = fut_etf.result()
        sector_leaders = fut_leaders.result()

    print("⏳ [4/5] 배당성장주 81종목 스코어링(우선주 괴리율 포함) & 한·미 실시간 신규 공시 레이더 스캔 중...")
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        w["ticker"] for w in watchlist if w.get("market") == "KR"
    } | {tkr.split(".")[0] for _, tkr, _ in COUNTRY_SECTOR_LEADERS["KR"]}

    excluded_us = {e["ticker"] for e in REGION_ETFS} | {
        w["ticker"] for w in watchlist if w.get("market") == "US"
    } | {tkr for _, tkr, _ in COUNTRY_SECTOR_LEADERS["US"]}

    with ThreadPoolExecutor(max_workers=3) as ex:
        fut_div = ex.submit(build_dividend_universe_scored, watchlist, core_cache)
        fut_kr_rad = ex.submit(scan_kr_new_radar, excluded_kr)
        fut_us_rad = ex.submit(scan_us_new_radar, excluded_us)
        div_res = fut_div.result()
        kr_radar = fut_kr_rad.result()
        us_radar = fut_us_rad.result()

    payload = {
        "as_of_kst": NOW_KST,
        "session_label": SESSION_LABEL,
        "run_mode": RUN_MODE,
        "macro_7": macro_7,
        "core_and_watch_8": core_watch_8,
        "region_etfs_10": region_etfs_10,
        "country_sector_summary_8x30": sector_leaders["summary"],
        "sector_rotation_top5": sector_leaders["sector_rotation_top5"],
        "sector_rotation_bottom3": sector_leaders["sector_rotation_bottom3"],
        "global_value_gems_top10": sector_leaders["global_value_gems_top10"],
        "dividend_top30": div_res["scored"][:30],
        "preferred_spread_top8": div_res["pref_spread_top8"],
        "kr_new_radar": kr_radar,
        "us_new_radar": us_radar,
    }

    print("🧠 [5/5] AI 버크셔 4인 거장 + 감사관 통합 브리핑 생성 및 네이버 메일(하이퍼링크 + 4색 HTML 표) 발송 중...")
    report_md = generate_ai_report(payload)
    report_html = markdown_to_email_html(report_md)
    save_local_artifacts(report_md, report_html, payload)

    mail_subject = f"[AI 버크셔 공시·매크로 감사 v8.0] {NOW_DT.strftime('%Y-%m-%d %H:%M')} ({SESSION_LABEL})"
    send_naver_email(mail_subject, report_md, report_html)
    update_google_doc(report_md)

    elapsed = round(time.time() - t0, 1)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {elapsed}초)")


if __name__ == "__main__":
    main()
