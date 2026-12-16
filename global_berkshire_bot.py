#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Global Portfolio & Disclosure Audit Pipeline (v9.7 최종 무결성 완결판)
- [1/5] FRED 7대 거시지표(1D/1W/1M/6M) & 코어·관찰 8종목 DART 실시간 회계감사
- [2/5] 글로벌 10개 권역 ETF & BI 2027 선정 50개 전 종목(선별 Top7 최선순위 + 43종목 일괄)
- [3/5] 배당성장 유니버스 전 종목(80여 개 일체) 30점 만점(가치10·배당10·성장10) + 시장별 상대 백분위(Pctl)
- [4/5] 우선주(PREF_OUTLIER) 격리·모회사 귀속, 자본잠식(NEG_EQUITY)·ROE 상한캡(40%), 구코드 자동 치환, 한·미 신규 레이더
- [5/5] 4대 구루 합의 평결 · 김이사 행정 명령(현역 Gemini 라우터) & 5색 시맨틱 HTML 메일 발송
"""

import os
import io
import re
import sys
import html
import json
import time
import math
import inspect
import zipfile
import smtplib
import logging
import tempfile
import threading
import requests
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

# yfinance SQLite 캐시 잠금 방지 및 콘솔 404 노이즈 억제
_YF_TZ_CACHE_DIR = tempfile.mkdtemp(prefix="yf_tz_cache_")
logging.getLogger("yfinance").setLevel(logging.CRITICAL)
try:
    yf.set_tz_cache_location(_YF_TZ_CACHE_DIR)
except Exception:
    pass

# ==============================================================================
# 1. 환경변수 및 API 설정 (GitHub Secrets 자동 연동)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

NAVER_EMAIL    = (os.environ.get("NAVER_EMAIL") or os.environ.get("NAVER_USER") or "pakjuny@naver.com").strip()
NAVER_APP_PASS = (os.environ.get("NAVER_APP_PASS") or os.environ.get("NAVER_APP_PW") or "").strip()
RECEIVER_EMAIL = os.environ.get("RECEIVER_EMAIL", NAVER_EMAIL).strip()
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()
DRY_RUN        = os.environ.get("DRY_RUN", "false").strip().lower() == "true"
GITHUB_RUN_ID  = os.environ.get("GITHUB_RUN_ID", "local").strip()

CACHE_DIR  = "cache"
REPORT_DIR = "reports"

DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
SEC_SEARCH_URL = "https://" + "efts.sec.gov/LATEST/search-index"
FRED_CSV_BASE  = "https://" + "fred.stlouisfed.org/graph/fredgraph.csv?id="

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/9.7 (pakjuny@naver.com)"}
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
D7_STR = (NOW_DT - timedelta(days=7)).strftime("%Y%m%d")
D30_STR = (NOW_DT - timedelta(days=30)).strftime("%Y%m%d")
D90_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")
D7_DASH = (NOW_DT - timedelta(days=7)).strftime("%Y-%m-%d")

GEMINI_MODEL_CANDIDATES = [
    "gemini-3.8-flash",
    "gemini-3.5-flash-lite",
]

# 구 종목코드 및 사명 변경 표준화 매핑 테이블
LEGACY_TICKER_MAP = {
    "030470": ("015360", "INVENI"),
    "051370": ("036560", "KZ정밀"),
}

# ==============================================================================
# 2. 마스터 유니버스 정의 (매크로 7 · 코어/관찰 8 · 10권역 ETF · BI 2027 50종목)
# ==============================================================================
MACRO_SERIES = [
    {"code": "BAMLH0A0HYM2",   "name": "미 하이일드 스프레드 (OAS)",   "unit": "%p", "digits": 2},
    {"code": "BAMLH0A0HYM2EY", "name": "미 하이일드 실효수익률",       "unit": "%",  "digits": 2},
    {"code": "VIXCLS",         "name": "CBOE VIX 변동성 지수",         "unit": "",   "digits": 2},
    {"code": "T10Y2Y",         "name": "미 장단기 금리차 (10Y-2Y)",    "unit": "%p", "digits": 2},
    {"code": "DGS10",          "name": "미 국채 10년물 명목금리",      "unit": "%",  "digits": 2},
    {"code": "DFII10",         "name": "미 10년물 실질금리 (TIPS)",    "unit": "%",  "digits": 2},
    {"code": "NFCI",           "name": "시카고연준 금융상황지수",      "unit": "",   "digits": 2},
]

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

# 블룸버그 인텔리전스(BI) 선정 '2027년 주목할 기업 50곳'
# priority_rank 1~7: 선별 핵심 7종목(최선순위), 8~50: 나머지 43개 기업 일괄 반영
BI_2027_50_UNIVERSE = [
    # --- [최선순위] 선별 핵심 7종목 (BI 지정 순위 반영) ---
    {"priority_rank": 1,  "tier": "선별 Top7 (#1)", "bi_no": 23, "name": "HD현대중공업",       "bbg": "329180:KS", "ticker": "329180.KS", "country": "KR", "theme": "LNG선 수주·자체엔진 마진(+20% 원가우위)"},
    {"priority_rank": 2,  "tier": "선별 Top7 (#2)", "bi_no": 7,  "name": "비야디 (BYD)",       "bbg": "1211:HK",   "ticker": "1211.HK",   "country": "HK", "theme": "해외 현지생산 확대·자동차 이익률 개선"},
    {"priority_rank": 3,  "tier": "선별 Top7 (#3)", "bi_no": 30, "name": "미디어텍 (MediaTek)","bbg": "2454:TT",   "ticker": "2454.TW",   "country": "TW", "theme": "맞춤형 AI ASIC 매출·파운드리 마진 방어"},
    {"priority_rank": 4,  "tier": "선별 Top7 (#4)", "bi_no": 35, "name": "nVent Electric",     "bbg": "NVT:US",    "ticker": "NVT",       "country": "US", "theme": "AI 데이터센터 액체냉각 3공장 가동(매출+31%)"},
    {"priority_rank": 5,  "tier": "선별 Top7 (#5)", "bi_no": 43, "name": "쇼피파이 (Shopify)", "bbg": "SHOP:US",   "ticker": "SHOP",      "country": "US", "theme": "AI 쇼핑 에이전트 경유 GMV 확대(매출+26%)"},
    {"priority_rank": 6,  "tier": "선별 Top7 (#6)", "bi_no": 46, "name": "스텁허브 (StubHub)", "bbg": "STUB:US",   "ticker": "STUB",      "country": "US", "theme": "AI 검색 확산에 따른 수수료 인하 압박 검증"},
    {"priority_rank": 7,  "tier": "선별 Top7 (#7)", "bi_no": 50, "name": "바이킹 테라퓨틱스",  "bbg": "VKTX:US",   "ticker": "VKTX",      "country": "US", "theme": "비만치료제 VK2735 임상 3상 결과 발표"},
    # --- [일반 관찰 43종목] BI 원문 번호순 일괄 반영 ---
    {"priority_rank": 8,  "tier": "BI 50 관찰",     "bi_no": 1,  "name": "1&1",                "bbg": "1U1:GR",    "ticker": "1U1.DE",    "country": "DE", "theme": "독일 5G 네트워크 구축·통신 점유율 변곡점"},
    {"priority_rank": 9,  "tier": "BI 50 관찰",     "bi_no": 2,  "name": "액센추어 (Accenture)","bbg": "ACN:US",   "ticker": "ACN",       "country": "US", "theme": "기업용 생성형 AI 컨설팅 수주 전환 속도"},
    {"priority_rank": 10, "tier": "BI 50 관찰",     "bi_no": 3,  "name": "태국공항공사 (AOT)", "bbg": "AOT:TB",    "ticker": "AOT.BK",    "country": "TH", "theme": "동남아 항공 여객 회복 및 면세 수수료 재편"},
    {"priority_rank": 11, "tier": "BI 50 관찰",     "bi_no": 4,  "name": "앱러빈 (AppLovin)",  "bbg": "APP:US",    "ticker": "APP",       "country": "US", "theme": "AI 광고 엔진 AXON의 이커머스 확장 지속성"},
    {"priority_rank": 12, "tier": "BI 50 관찰",     "bi_no": 5,  "name": "벨웨이 (Bellway)",   "bbg": "BWY:LN",    "ticker": "BWY.L",     "country": "UK", "theme": "영국 금리 인하 사이클 주택 착공 회복"},
    {"priority_rank": 13, "tier": "BI 50 관찰",     "bi_no": 6,  "name": "BNP파리바",          "bbg": "BNP:FP",    "ticker": "BNP.PA",    "country": "FR", "theme": "유럽 금리 정상화 속 IB·자사주 매입 여력"},
    {"priority_rank": 14, "tier": "BI 50 관찰",     "bi_no": 8,  "name": "챔피언 홈스",        "bbg": "SKY:US",    "ticker": "SKY",       "country": "US", "theme": "미국 조립식 주택 수요 및 마진 방어력"},
    {"priority_rank": 15, "tier": "BI 50 관찰",     "bi_no": 9,  "name": "차이나 가스 홀딩스", "bbg": "384:HK",    "ticker": "0384.HK",   "country": "HK", "theme": "중국 도시가스 판매량 및 현금흐름 개선"},
    {"priority_rank": 16, "tier": "BI 50 관찰",     "bi_no": 10, "name": "디어앤컴퍼니 (Deere)","bbg": "DE:US",    "ticker": "DE",        "country": "US", "theme": "정밀농업 자율주행 구독 및 농기계 재고 사이클"},
    {"priority_rank": 17, "tier": "BI 50 관찰",     "bi_no": 11, "name": "델타항공 (Delta)",   "bbg": "DAL:US",    "ticker": "DAL",       "country": "US", "theme": "프리미엄 좌석·로열티 카드 수익성 유지"},
    {"priority_rank": 18, "tier": "BI 50 관찰",     "bi_no": 12, "name": "도이체 판트브리프방크","bbg": "PBB:GR",   "ticker": "PBB.DE",    "country": "DE", "theme": "유럽 상업용 부동산 익스포저 대손충당금 추이"},
    {"priority_rank": 19, "tier": "BI 50 관찰",     "bi_no": 13, "name": "둥산정밀",           "bbg": "002384:CH", "ticker": "002384.SZ", "country": "CN", "theme": "AI 서버 PCB 및 글로벌 스마트폰 부품 점유율"},
    {"priority_rank": 20, "tier": "BI 50 관찰",     "bi_no": 14, "name": "듀오링고 (Duolingo)","bbg": "DUOL:US",   "ticker": "DUOL",      "country": "US", "theme": "AI 기반 유료 구독자(Max) 전환 및 신규 과목 확장"},
    {"priority_rank": 21, "tier": "BI 50 관찰",     "bi_no": 15, "name": "EDP 리뉴어블스",     "bbg": "EDPR:PL",   "ticker": "EDPR.LS",   "country": "PT", "theme": "글로벌 재생에너지 자산 매각 및 CAPEX 축소"},
    {"priority_rank": 22, "tier": "BI 50 관찰",     "bi_no": 16, "name": "엔테인 (Entain)",    "bbg": "ENT:LN",    "ticker": "ENT.L",     "country": "UK", "theme": "북미 BetMGM 수익 전환 및 영국 온라인 규제 대응"},
    {"priority_rank": 23, "tier": "BI 50 관찰",     "bi_no": 17, "name": "플루언스 에너지",    "bbg": "FLNC:US",   "ticker": "FLNC",      "country": "US", "theme": "AI 데이터센터 전력망 ESS 수주잔고 매출화"},
    {"priority_rank": 24, "tier": "BI 50 관찰",     "bi_no": 18, "name": "포르툼 (Fortum)",    "bbg": "FORTUM:FH", "ticker": "FORTUM.HE", "country": "FI", "theme": "북유럽 전력가격 변동성과 무탄소 발전 수익"},
    {"priority_rank": 25, "tier": "BI 50 관찰",     "bi_no": 19, "name": "FPT",                "bbg": "FPTVN19:TB","ticker": "FPT.VN",    "country": "VN", "theme": "베트남 IT 아웃소싱·AI 데이터센터 수주 성장"},
    {"priority_rank": 26, "tier": "BI 50 관찰",     "bi_no": 20, "name": "글렌코어 (Glencore)","bbg": "GLEN:LN",   "ticker": "GLEN.L",    "country": "UK", "theme": "구리·코발트 공급 제약과 석탄 부문 현금창출"},
    {"priority_rank": 27, "tier": "BI 50 관찰",     "bi_no": 21, "name": "고투 고젝 토코피디아","bbg": "GOTO:IJ",  "ticker": "GOTO.JK",   "country": "ID", "theme": "인도네시아 핀테크·모빌리티 EBITDA 흑자 안착"},
    {"priority_rank": 28, "tier": "BI 50 관찰",     "bi_no": 22, "name": "한소제약 (Hansoh)",  "bbg": "3692:HK",   "ticker": "3692.HK",   "country": "HK", "theme": "글로벌 빅파마 ADC 기술수출 마일스톤 유입"},
    {"priority_rank": 29, "tier": "BI 50 관찰",     "bi_no": 24, "name": "헬로프레시",         "bbg": "HFG:GR",    "ticker": "HFG.DE",    "country": "DE", "theme": "밀키트 역성장 방어 및 즉석식품(RTE) 마진 개선"},
    {"priority_rank": 30, "tier": "BI 50 관찰",     "bi_no": 25, "name": "인튜이티브 서지컬",  "bbg": "ISRG:US",   "ticker": "ISRG",      "country": "US", "theme": "차세대 다빈치5(da Vinci 5) 수술로봇 설치 가속"},
    {"priority_rank": 31, "tier": "BI 50 관찰",     "bi_no": 26, "name": "장시동업",           "bbg": "358:HK",    "ticker": "0358.HK",   "country": "HK", "theme": "전력망·AI발 구리 수요 증가에 따른 제련 마진"},
    {"priority_rank": 32, "tier": "BI 50 관찰",     "bi_no": 27, "name": "차이나 진마오",      "bbg": "817:HK",    "ticker": "0817.HK",   "country": "HK", "theme": "중국 국유 부동산 개발사 유동성 및 분양 회복"},
    {"priority_rank": 33, "tier": "BI 50 관찰",     "bi_no": 28, "name": "KBR",                "bbg": "KBR:US",    "ticker": "KBR",       "country": "US", "theme": "방산·우주 엔지니어링 및 암모니아·에너지 전환"},
    {"priority_rank": 34, "tier": "BI 50 관찰",     "bi_no": 29, "name": "맥쿼리 그룹",        "bbg": "MQG:AU",    "ticker": "MQG.AX",    "country": "AU", "theme": "글로벌 인프라 자산운용 성과보수 및 원자재 트레이딩"},
    {"priority_rank": 35, "tier": "BI 50 관찰",     "bi_no": 31, "name": "미드아메리카 아파트","bbg": "MAA:US",    "ticker": "MAA",       "country": "US", "theme": "미국 선벨트 지역 임대료 반등 및 신규 공급 둔화"},
    {"priority_rank": 36, "tier": "BI 50 관찰",     "bi_no": 32, "name": "모자이크 (Mosaic)",  "bbg": "MOS:US",    "ticker": "MOS",       "country": "US", "theme": "인산염·칼륨 비료 가격 사이클 및 남미 수요"},
    {"priority_rank": 37, "tier": "BI 50 관찰",     "bi_no": 33, "name": "문터스 (Munters)",   "bbg": "MTRS:SS",   "ticker": "MTRS.ST",   "country": "SE", "theme": "데이터센터 항온항습·냉각 시스템 수주잔고"},
    {"priority_rank": 38, "tier": "BI 50 관찰",     "bi_no": 34, "name": "머피 오일",          "bbg": "MUR:US",    "ticker": "MUR",       "country": "US", "theme": "멕시코만·베트남 심해 유전 탐사 및 자사주 소각"},
    {"priority_rank": 39, "tier": "BI 50 관찰",     "bi_no": 36, "name": "필립모리스 (PMI)",   "bbg": "PM:US",     "ticker": "PM",        "country": "US", "theme": "무연담배(ZYN·아이코스) 매출 비중 50% 돌파"},
    {"priority_rank": 40, "tier": "BI 50 관찰",     "bi_no": 37, "name": "포르쉐 AG",          "bbg": "P911:GR",   "ticker": "P911.DE",   "country": "DE", "theme": "중국 럭셔리 수요 부진 방어 및 전동화 신차 효과"},
    {"priority_rank": 41, "tier": "BI 50 관찰",     "bi_no": 38, "name": "PPL",                "bbg": "PPL:US",    "ticker": "PPL",       "country": "US", "theme": "펜실베이니아·켄터키 데이터센터 전력망 CAPEX"},
    {"priority_rank": 42, "tier": "BI 50 관찰",     "bi_no": 39, "name": "프로그레시브 (PGR)", "bbg": "PGR:US",    "ticker": "PGR",       "country": "US", "theme": "미국 자동차보험 합산비율(Combined Ratio) 우위"},
    {"priority_rank": 43, "tier": "BI 50 관찰",     "bi_no": 40, "name": "PSEG",               "bbg": "PEG:US",    "ticker": "PEG",       "country": "US", "theme": "원자력 발전 기반 AI 데이터센터 전력 장기계약"},
    {"priority_rank": 44, "tier": "BI 50 관찰",     "bi_no": 41, "name": "라쿠텐 그룹",        "bbg": "4755:JP",   "ticker": "4755.T",    "country": "JP", "theme": "라쿠텐 모바일 가입자 1,000만 돌파·사채 차환"},
    {"priority_rank": 45, "tier": "BI 50 관찰",     "bi_no": 42, "name": "SAP",                "bbg": "SAP:GR",    "ticker": "SAP.DE",    "country": "DE", "theme": "클라우드 ERP(S/4HANA) 전환 및 Joule AI 수익화"},
    {"priority_rank": 46, "tier": "BI 50 관찰",     "bi_no": 44, "name": "시그에너지",         "bbg": "6656:HK",   "ticker": "6656.HK",   "country": "HK", "theme": "분산형 에너지저장장치(ESS) 해외 수출 성장"},
    {"priority_rank": 47, "tier": "BI 50 관찰",     "bi_no": 45, "name": "스냅 (Snap)",        "bbg": "SNAP:US",   "ticker": "SNAP",      "country": "US", "theme": "직접반응형(DR) 광고 및 Snapchat+ 구독 수익"},
    {"priority_rank": 48, "tier": "BI 50 관찰",     "bi_no": 47, "name": "도요타자동차",       "bbg": "7203:JP",   "ticker": "7203.T",    "country": "JP", "theme": "하이브리드(HEV) 글로벌 고마진 및 자사주 매입"},
    {"priority_rank": 49, "tier": "BI 50 관찰",     "bi_no": 48, "name": "TPG",                "bbg": "TPG:US",    "ticker": "TPG",       "country": "US", "theme": "사모신용(Private Credit) AUM 확대 및 성과보수"},
    {"priority_rank": 50, "tier": "BI 50 관찰",     "bi_no": 49, "name": "벤처 글로벌",        "bbg": "VG:US",     "ticker": "VG",        "country": "US", "theme": "미국 LNG 액화 플랜트 상업가동 및 장기계약"},
]

POSITIVE_TRIGGERS = ("배당", "공개매수", "소각", "자기주식", "기업가치제고", "대량보유", "최대주주변경", "단일판매")
RED_FLAG_WORDS    = ("유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자", "상장폐지", "관리종목", "회생", "파산", "자기주식처분")

# ==============================================================================
# 3. 스레드 안전 세션, 메모리 캐시 및 공통 유틸리티
# ==============================================================================
_thread_local = threading.local()
_CACHE_LOCK = threading.Lock()
_YF_MEM_CACHE = {}
_KR_RT_MEM_CACHE = {}
_FIN_AUDIT_MEM_CACHE = {}

def get_session():
    sess = getattr(_thread_local, "session", None)
    if sess is None:
        sess = requests.Session()
        retry = Retry(total=2, backoff_factor=0.4, status_forcelist=[429, 500, 502, 503, 504])
        adapter = HTTPAdapter(max_retries=retry, pool_connections=16, pool_maxsize=16)
        sess.mount("https://", adapter)
        sess.mount("http://", adapter)
        _thread_local.session = sess
    return sess

def safe_round(val, digits=2):
    try:
        if val is None:
            return None
        f = float(val)
        return None if (math.isnan(f) or math.isinf(f)) else round(f, digits)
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

def fmt_num(val, suffix="", digits=2, signed=False):
    if val is None:
        return "N/A"
    if isinstance(val, int) and digits == 0:
        return f"{val:+,}{suffix}" if signed else f"{val:,}{suffix}"
    fmt_str = f"{{:{'+' if signed else ''},.{digits}f}}{{}}"
    return fmt_str.format(val, suffix)

def make_stock_link(label, ticker):
    """국내 종목(6자리 또는 6자리.KS/.KQ)은 네이버 증권, 해외 종목은 야후 파이낸스로 연결"""
    clean = str(ticker).strip()
    kr_match = re.match(r"^(\d{6})(?:\.(?:KS|KQ))?$", clean, re.IGNORECASE)
    if kr_match:
        kr_code = kr_match.group(1)
        return f"[{label}](https://finance.naver.com/item/main.naver?code={kr_code})"
    return f"[{label}](https://finance.yahoo.com/quote/{clean})"

def normalize_kr_code(raw_code, raw_name=""):
    c = str(raw_code or "").strip()
    if re.match(r"^\d+$", c) and len(c) < 6:
        c = c.zfill(6)
    if c in LEGACY_TICKER_MAP:
        new_c, new_nm = LEGACY_TICKER_MAP[c]
        return new_c, (new_nm or raw_name)
    return c, raw_name

def load_dividend_watchlist(filepath="dividend_growth_watchlist.json"):
    if not os.path.exists(filepath):
        raise FileNotFoundError(f"워치리스트 파일을 찾을 수 없습니다: {filepath}")
    with open(filepath, "r", encoding="utf-8") as f:
        data = json.load(f)

    if isinstance(data, dict):
        items = data.get("stocks") or data.get("watchlist") or []
        schema_ver = data.get("schema_version", "3.0")
    elif isinstance(data, list):
        items = data
        schema_ver = "3.0"
    else:
        items = []
        schema_ver = "3.0"

    if not items:
        raise ValueError(f"워치리스트 항목이 비어 있습니다: {filepath}")

    # 구 종목코드 정규화 및 중복 제거 (동일 market+ticker 병합)
    deduped = {}
    for raw_it in items:
        it = dict(raw_it)
        mkt = str(it.get("market") or "KR").upper().strip()
        it["market"] = mkt
        if mkt == "KR":
            norm_tkr, norm_nm = normalize_kr_code(it.get("ticker", ""), it.get("name", ""))
            norm_ptkr, norm_pnm = normalize_kr_code(it.get("parent_ticker") or norm_tkr, it.get("parent_name") or norm_nm)
            it["ticker"] = norm_tkr
            it["name"] = norm_nm
            it["parent_ticker"] = norm_ptkr
            it["parent_name"] = norm_pnm
            if it.get("yf_ticker"):
                old_prefix = str(raw_it.get("ticker", "")).strip()
                if old_prefix in LEGACY_TICKER_MAP:
                    it["yf_ticker"] = it["yf_ticker"].replace(old_prefix, norm_tkr)
        else:
            tkr = str(it.get("ticker") or "").strip().upper()
            it["ticker"] = tkr
            it["parent_ticker"] = str(it.get("parent_ticker") or tkr).strip().upper()
            it["parent_name"] = it.get("parent_name") or it.get("name") or tkr

        key = (mkt, it["ticker"])
        if key not in deduped:
            deduped[key] = it
        else:
            # 기존 항목이 있더라도 is_held=True 등 중요 플래그는 보존 병합
            if it.get("is_held"):
                deduped[key]["is_held"] = True

    return list(deduped.values()), schema_ver

def assign_group_percentiles(items, group_key_fn, score_key="total_30", out_key="pctl"):
    """시장/계층 내부 상대 백분위(0~100%) 산출로 국가별 데이터 비대칭 인플레이션 보정"""
    buckets = {}
    for it in items:
        g = group_key_fn(it)
        buckets.setdefault(g, []).append(it)

    for g, grp_items in buckets.items():
        n = len(grp_items)
        if n <= 1:
            for it in grp_items:
                it[out_key] = 100
            continue
        sorted_grp = sorted(grp_items, key=lambda x: x.get(score_key, 0.0))
        for idx, it in enumerate(sorted_grp):
            it[out_key] = int(round((idx / (n - 1)) * 100))

def calc_unified_30_score(
    per=None,
    pbr=None,
    div_yield_pct=None,
    roe_pct=None,
    rev_growth_pct=None,
    earn_growth_pct=None,
    ret_6m_pct=None,
    bonus_div_pt=0.0,
    has_red_flag=False,
):
    """
    [통일 30점 만점 고도화 평가 엔진 - v9.7]
    1) 가치주 관점 (10.0점): PBR(5.0점, 자본잠식 PBR<=0 자동 0점·NEG_EQUITY) + PER(5.0점)
    2) 배당주 관점 (10.0점): 배당수익률(8.0점) + 배당/우선주스프레드/주주환원 가산(2.0점)
    3) 성장주 관점 (10.0점): ROE(5.0점, >40% 상한 Winsorizing 캡 적용) + 매출·이익 성장률/6M 모멘텀(5.0점)
    + 데이터 충족률(confidence_pct) 및 이상치 플래그(outliers) 동시 산출
    """
    outliers = []
    avail_cnt = 0
    total_indicators = 5  # PBR, PER, 배당률, ROE, 성장률(매출/이익/6M)

    # 1. 가치주 관점 (10점)
    if pbr is not None:
        avail_cnt += 1
        if pbr <= 0:
            s_pbr = 0.0
            outliers.append("NEG_EQUITY")
        elif pbr <= 0.45:
            s_pbr = 5.0
        elif pbr <= 0.75:
            s_pbr = 4.3
        elif pbr <= 1.20:
            s_pbr = 3.5
        elif pbr <= 2.20:
            s_pbr = 2.5
        elif pbr <= 4.00:
            s_pbr = 1.4
        else:
            s_pbr = 0.5
    else:
        s_pbr = 0.0

    if per is not None:
        avail_cnt += 1
        if per <= 0:
            s_per = 0.0
        elif per <= 7.0:
            s_per = 5.0
        elif per <= 11.0:
            s_per = 4.2
        elif per <= 15.0:
            s_per = 3.4
        elif per <= 22.0:
            s_per = 2.4
        elif per <= 32.0:
            s_per = 1.2
        else:
            s_per = 0.4
    else:
        s_per = 0.0
    val_score = round(min(10.0, s_pbr + s_per), 1)

    # 2. 배당주 관점 (10점)
    if div_yield_pct is not None:
        avail_cnt += 1
    dy = div_yield_pct if (div_yield_pct is not None and div_yield_pct > 0) else 0.0
    if dy > 15.0:
        dy = 15.0
        outliers.append("DY_CAP_15%")
    s_dy = min(8.0, dy * 1.15)
    s_div_extra = min(2.0, max(0.0, bonus_div_pt))
    if has_red_flag:
        s_div_extra = max(0.0, s_div_extra - 2.0)
    div_score = round(min(10.0, s_dy + s_div_extra), 1)

    # 3. 성장주 관점 (10점) — ROE > 40% 구간 상한 캡(Winsorizing) 적용
    if roe_pct is not None:
        avail_cnt += 1
        eff_roe = roe_pct
        if eff_roe > 40.0:
            eff_roe = 40.0
            outliers.append("ROE_CAP_40%")
        if eff_roe <= 0:
            s_roe = 0.0
        elif eff_roe >= 20.0:
            s_roe = 5.0
        elif eff_roe >= 15.0:
            s_roe = 4.2
        elif eff_roe >= 10.0:
            s_roe = 3.2
        elif eff_roe >= 5.0:
            s_roe = 2.0
        else:
            s_roe = 1.0
    else:
        s_roe = 0.0

    growth_candidates = []
    if rev_growth_pct is not None:
        growth_candidates.append(rev_growth_pct)
    if earn_growth_pct is not None:
        growth_candidates.append(earn_growth_pct)

    if growth_candidates or ret_6m_pct is not None:
        avail_cnt += 1

    if growth_candidates:
        g_rate = max(growth_candidates)
        if g_rate >= 25.0:
            s_g = 5.0
        elif g_rate >= 15.0:
            s_g = 4.0
        elif g_rate >= 8.0:
            s_g = 3.0
        elif g_rate >= 0.0:
            s_g = 2.0
        else:
            s_g = 0.8
    elif ret_6m_pct is not None:
        if ret_6m_pct >= 20.0:
            s_g = 4.2
        elif ret_6m_pct >= 5.0:
            s_g = 3.2
        elif ret_6m_pct >= -10.0:
            s_g = 2.2
        else:
            s_g = 1.2
    else:
        s_g = 1.0
    gro_score = round(min(10.0, s_roe + s_g), 1)

    total_score = round(val_score + div_score + gro_score, 1)
    confidence_pct = int(round((avail_cnt / total_indicators) * 100))

    return {
        "val_10": val_score,
        "div_10": div_score,
        "gro_10": gro_score,
        "total_30": total_score,
        "confidence_pct": confidence_pct,
        "outliers": outliers,
    }

# ==============================================================================
# 4. FRED 7대 거시지표 수집 및 기관 국면·액션 시그널 진단
# ==============================================================================
def fetch_fred_series(meta):
    code = meta["code"]
    sess = get_session()
    vals = []
    try:
        resp = sess.get(f"{FRED_CSV_BASE}{code}", timeout=12)
        if resp.status_code == 200 and "," in resp.text:
            for line in resp.text.splitlines()[1:]:
                parts = line.split(",")
                if len(parts) >= 2 and parts[1].strip() not in ("", "."):
                    v = parse_num(parts[1])
                    if v is not None:
                        vals.append((parts[0].strip(), v))
    except Exception:
        pass

    latest = vals[-1][1] if len(vals) >= 1 else None
    d1 = safe_round(latest - vals[-2][1], 2) if len(vals) >= 2 else None
    w1 = safe_round(latest - vals[-6][1], 2) if len(vals) >= 6 else None
    m1 = safe_round(latest - vals[-22][1], 2) if len(vals) >= 22 else None
    m6 = safe_round(latest - vals[-126][1], 2) if len(vals) >= 126 else None

    return {
        "code": code,
        "name": meta["name"],
        "unit": meta["unit"],
        "latest": safe_round(latest, 2),
        "chg_1d": d1,
        "chg_1w": w1,
        "chg_1m": m1,
        "chg_6m": m6,
        "as_of": vals[-1][0] if vals else "N/A",
    }

def collect_macro_dashboard():
    with ThreadPoolExecutor(max_workers=7) as ex:
        rows = list(ex.map(fetch_fred_series, MACRO_SERIES))

    by_code = {r["code"]: r for r in rows}
    vix = (by_code.get("VIXCLS") or {}).get("latest")
    hy = (by_code.get("BAMLH0A0HYM2") or {}).get("latest")
    nfci = (by_code.get("NFCI") or {}).get("latest")
    t10y2y = (by_code.get("T10Y2Y") or {}).get("latest")

    degraded = sum(1 for r in rows if r["latest"] is None)
    stress_pts = 0
    if vix is not None and vix >= 25.0:
        stress_pts += 2
    elif vix is not None and vix >= 20.0:
        stress_pts += 1
    if hy is not None and hy >= 4.5:
        stress_pts += 2
    elif hy is not None and hy >= 3.5:
        stress_pts += 1
    if nfci is not None and nfci > 0.0:
        stress_pts += 1
    if t10y2y is not None and t10y2y < 0.0:
        stress_pts += 1

    if stress_pts >= 4:
        regime = "DEFENSIVE (방어·현금비중 확대)"
    elif stress_pts <= 1:
        regime = "RISK_ON (확장·적극적 가치매수)"
    else:
        regime = "NEUTRAL (중립·선별 대응)"

    for r in rows:
        c = r["code"]
        lv = r["latest"]
        m1 = r["chg_1m"]
        if lv is None:
            r["signal"] = "CAUTION_WATCH"
            r["note"] = "데이터 지연 수신 (폴백 모니터링)"
        elif c == "BAMLH0A0HYM2":
            r["signal"] = "STRESS_ALERT" if lv >= 4.5 else ("CAUTION_WATCH" if lv >= 3.5 else "NORMAL_FLOW")
            r["note"] = f"1개월 {fmt_num(m1, '%p', 2, True)} 변동, 신용 스프레드 경계 수준 점검"
        elif c == "BAMLH0A0HYM2EY":
            r["signal"] = "STRESS_ALERT" if lv >= 8.5 else ("CAUTION_WATCH" if lv >= 7.0 else "NORMAL_FLOW")
            r["note"] = f"실효수익률 {fmt_num(lv, '%')}, 한계기업 차환 조달비용 압박 모니터링"
        elif c == "VIXCLS":
            r["signal"] = "STRESS_ALERT" if lv >= 25.0 else ("CAUTION_WATCH" if lv >= 20.0 else "NORMAL_FLOW")
            r["note"] = f"VIX {fmt_num(lv)} ({'경계 국면 상회' if lv >= 20 else '안정권 유지'})"
        elif c == "T10Y2Y":
            r["signal"] = "STRESS_ALERT" if lv < 0.0 else ("CAUTION_WATCH" if lv < 0.25 else "NORMAL_FLOW")
            r["note"] = f"장단기차 {fmt_num(lv, '%p', 2, True)} ({'정상 우상향' if lv >= 0 else '역전 경계'})"
        elif c == "DGS10":
            r["signal"] = "STRESS_ALERT" if lv >= 4.8 else ("CAUTION_WATCH" if lv >= 4.3 else "NORMAL_FLOW")
            r["note"] = f"명목 10년물 {fmt_num(lv, '%')}, 장기 할인율 및 밸류에이션 기준점"
        elif c == "DFII10":
            r["signal"] = "STRESS_ALERT" if lv >= 2.3 else ("CAUTION_WATCH" if lv >= 1.9 else "NORMAL_FLOW")
            r["note"] = f"실질금리 {fmt_num(lv, '%')}, 실질 자본비용 및 성장주 멀티플 제약 강도"
        elif c == "NFCI":
            r["signal"] = "STRESS_ALERT" if lv > 0.2 else ("CAUTION_WATCH" if lv > 0.0 else "NORMAL_FLOW")
            r["note"] = f"NFCI {fmt_num(lv, '', 2, True)} ({'금융여건 완화적' if lv < 0 else '유동성 긴축 전환'})"

    return {"regime": regime, "degraded_count": degraded, "indicators": rows}

# ==============================================================================
# 5. 실시간 시세 & OpenDART 재무제표 정밀 감사 (이상치 필터 + 3Q/2Q 연율화 보정)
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

def fetch_kr_realtime(code):
    with _CACHE_LOCK:
        if code in _KR_RT_MEM_CACHE:
            return dict(_KR_RT_MEM_CACHE[code])

    out = {"price": None, "chg_pct": None, "per": None, "pbr": None, "div_yield": None}
    headers = {"User-Agent": "Mozilla/5.0"}
    sess = get_session()
    try:
        basic = sess.get(f"{NAVER_M_BASE}/{code}/basic", headers=headers, timeout=8).json()
        p = parse_num(basic.get("closePrice"))
        if p is not None and p > 0:
            out["price"] = int(p)
        out["chg_pct"] = safe_round(parse_num(basic.get("fluctuationsRatio")), 2)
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
            elif key == "pbr" and val and -500 < val < 80:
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

    with _CACHE_LOCK:
        _KR_RT_MEM_CACHE[code] = dict(out)
    return out

def fetch_yf_metrics(yf_ticker, is_etf=False):
    cache_key = (yf_ticker, is_etf)
    with _CACHE_LOCK:
        if cache_key in _YF_MEM_CACHE:
            return dict(_YF_MEM_CACHE[cache_key])

    out = {
        "price": None, "currency": "", "chg_1d_pct": None, "ret_1w_pct": None,
        "ret_1m_pct": None, "ret_6m_pct": None, "ret_1y_pct": None,
        "per": None, "pbr": None, "roe_pct": None, "div_yield_pct": None,
        "rev_growth_pct": None, "earn_growth_pct": None, "target_upside_pct": None
    }
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="1y", auto_adjust=True)
        if hist is not None and not hist.empty and "Close" in hist:
            closes = hist["Close"].dropna()
            if len(closes) >= 1:
                out["price"] = safe_round(closes.iloc[-1], 2)
            if len(closes) >= 2 and closes.iloc[-2] > 0:
                out["chg_1d_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-2] - 1) * 100, 2)
            if len(closes) >= 6 and closes.iloc[-6] > 0:
                out["ret_1w_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-6] - 1) * 100, 2)
            if len(closes) >= 22 and closes.iloc[-22] > 0:
                out["ret_1m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-22] - 1) * 100, 2)
            if len(closes) >= 126 and closes.iloc[-126] > 0:
                out["ret_6m_pct"] = safe_round((closes.iloc[-1] / closes.iloc[-126] - 1) * 100, 2)
            if len(closes) >= 200 and closes.iloc[0] > 0:
                out["ret_1y_pct"] = safe_round((closes.iloc[-1] / closes.iloc[0] - 1) * 100, 2)

        inf = tk.info or {}
        out["currency"] = str(inf.get("currency") or "").upper()
        if out["price"] is None:
            out["price"] = safe_round(inf.get("currentPrice") or inf.get("regularMarketPrice") or inf.get("previousClose"), 2)

        pe = safe_round(inf.get("trailingPE") or inf.get("forwardPE"), 2)
        if pe and 0 < pe < 180:
            out["per"] = pe

        if not is_etf:
            pb = safe_round(inf.get("priceToBook"), 2)
            if pb is not None and -500.0 <= pb < 80.0:
                out["pbr"] = pb
            roe = inf.get("returnOnEquity")
            if roe is not None:
                roe_val = safe_round(float(roe) * 100, 1)
                if roe_val is not None and -99.0 <= roe_val <= 3000.0:
                    out["roe_pct"] = roe_val

            rg = inf.get("revenueGrowth")
            if rg is not None:
                out["rev_growth_pct"] = safe_round(float(rg) * 100, 1)
            eg = inf.get("earningsGrowth") or inf.get("earningsQuarterlyGrowth")
            if eg is not None:
                out["earn_growth_pct"] = safe_round(float(eg) * 100, 1)

            t_mean = inf.get("targetMeanPrice")
            if t_mean and out["price"] and out["price"] > 0:
                out["target_upside_pct"] = safe_round((float(t_mean) / float(out["price"]) - 1) * 100, 1)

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
            cand_dy = safe_round(f_rdy * 100, 2) if f_rdy <= 0.25 else safe_round(f_rdy, 2)

        if cand_dy is not None and 0 <= cand_dy <= 15.0:
            out["div_yield_pct"] = cand_dy
    except Exception:
        pass

    with _CACHE_LOCK:
        _YF_MEM_CACHE[cache_key] = dict(out)
    return out

def fetch_dart_financial_audit(corp_code):
    """OpenDART 최근 확정 재무제표 기반 부채비율·OPM·ROE 실측 감사 및 이상치 차단"""
    default_out = {"debt_ratio_pct": None, "opm_pct": None, "roe_pct": None, "audit_basis": "N/A"}
    if not corp_code:
        return default_out

    with _CACHE_LOCK:
        if corp_code in _FIN_AUDIT_MEM_CACHE:
            return dict(_FIN_AUDIT_MEM_CACHE[corp_code])

    sess = get_session()
    cur_yr = NOW_DT.year
    candidates = [
        (str(cur_yr - 1), "11011"),
        (str(cur_yr),     "11014"),
        (str(cur_yr),     "11012"),
        (str(cur_yr - 2), "11011"),
    ]

    for bsns_year, reprt_code in candidates:
        for fs_div in ("CFS", "OFS"):
            try:
                res = sess.get(f"{DART_API_BASE}/fnlttSinglAcntAll.json", params={
                    "crtfc_key": DART_API_KEY,
                    "corp_code": corp_code,
                    "bsns_year": bsns_year,
                    "reprt_code": reprt_code,
                    "fs_div": fs_div,
                }, timeout=12).json()
                if not isinstance(res, dict) or res.get("status") != "000":
                    continue
                rows = res.get("list") or []
                if not rows:
                    continue

                liab = equity = rev = op_inc = ni = None
                ni_is_cumulative = True

                for row in rows:
                    acct_id = (row.get("account_id") or "").strip()
                    acct_nm = (row.get("account_nm") or "").replace(" ", "")
                    cur_val = parse_num(row.get("thstrm_amount"))
                    add_val = parse_num(row.get("thstrm_add_amount"))

                    if liab is None and ("Liabilities" == acct_id or acct_id.endswith("_Liabilities") or acct_nm == "부채총계"):
                        liab = cur_val
                    if equity is None and ("Equity" == acct_id or acct_id.endswith("_Equity") or acct_nm in ("자본총계", "지배기업소유주지분")):
                        equity = cur_val
                    if rev is None and ("Revenue" in acct_id or acct_nm in ("매출액", "영업수익", "수익(매출액)")):
                        rev = add_val if add_val is not None else cur_val
                    if op_inc is None and ("OperatingIncomeLoss" in acct_id or acct_nm in ("영업이익", "영업이익(손실)")):
                        op_inc = add_val if add_val is not None else cur_val
                    if ni is None and ("ProfitLoss" in acct_id or acct_nm in ("당기순이익", "당기순이익(손실)", "분기순이익", "반기순이익")):
                        if add_val is not None:
                            ni = add_val
                            ni_is_cumulative = True
                        elif cur_val is not None:
                            ni = cur_val
                            ni_is_cumulative = False

                debt_ratio = safe_round((liab / equity) * 100, 1) if (liab is not None and equity and equity > 0) else None
                if debt_ratio is not None and not (0 <= debt_ratio <= 2000):
                    debt_ratio = None

                opm = safe_round((op_inc / rev) * 100, 1) if (op_inc is not None and rev and rev > 0) else None
                if opm is not None and not (-85.0 <= opm <= 85.0):
                    opm = None

                roe = None
                if ni is not None and equity and equity > 0:
                    if reprt_code == "11014":
                        ann_mult = (4.0 / 3.0) if ni_is_cumulative else 4.0
                    elif reprt_code == "11012":
                        ann_mult = 2.0 if ni_is_cumulative else 4.0
                    else:
                        ann_mult = 1.0
                    roe_cand = safe_round(((ni * ann_mult) / equity) * 100, 1)
                    if roe_cand is not None and -85.0 <= roe_cand <= 85.0:
                        roe = roe_cand

                if any(v is not None for v in (debt_ratio, opm, roe)):
                    rep_label = {"11011": "사업", "11014": "3Q", "11012": "반기"}.get(reprt_code, reprt_code)
                    out = {
                        "debt_ratio_pct": debt_ratio,
                        "opm_pct": opm,
                        "roe_pct": roe,
                        "audit_basis": f"{bsns_year}.{rep_label}({fs_div})",
                    }
                    with _CACHE_LOCK:
                        _FIN_AUDIT_MEM_CACHE[corp_code] = dict(out)
                    return out
            except Exception:
                continue

    with _CACHE_LOCK:
        _FIN_AUDIT_MEM_CACHE[corp_code] = dict(default_out)
    return default_out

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
                    "url": f"{DART_VIEW_BASE}{rno}" if rno else "",
                    "is_today": (rdt == TODAY_STR),
                    "is_trigger": any(w in rnm for w in POSITIVE_TRIGGERS),
                    "is_red_flag": any(w in rnm for w in RED_FLAG_WORDS),
                })
    except Exception:
        pass
    return items

# ==============================================================================
# 6. 코어·관찰 8종목 + 10권역 ETF + BI 2027 50종목 일괄 + 배당성장 전체 + 한·미 레이더
# ==============================================================================
def collect_core_and_watch(code_to_corp):
    def _fetch_core_watch(item):
        sc, meta = item
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(meta.get("yf_ticker") or f"{sc}.KS")
        if yf_m["price"] is None:
            yf_m = fetch_yf_metrics(f"{sc}.KQ")
        fin = fetch_dart_financial_audit(corp_code)
        disc = fetch_dart_disclosures(corp_code, bgn_de=D90_STR, page_count=15)
        today_disc = [d for d in disc if d["is_today"]]
        red_flags = [d for d in disc if d["is_red_flag"] and d["date"] >= D30_STR]
        latest = disc[0] if disc else None
        disc_link = f"[{latest['title'][:22]}]({latest['url']})" if latest else "최근 90일 주요공시 없음"

        opm = fin["opm_pct"]
        debt = fin["debt_ratio_pct"]
        roe = fin["roe_pct"] if fin["roe_pct"] is not None else yf_m["roe_pct"]
        pbr = rt["pbr"] or yf_m["pbr"]
        per = rt["per"] or yf_m["per"]
        dy = rt["div_yield"] if rt["div_yield"] is not None else yf_m["div_yield_pct"]

        has_rf = len(red_flags) > 0
        if has_rf or (opm is not None and opm < 0) or (debt is not None and debt >= 150.0):
            signal = "FINANCIAL_CAUTION"
        elif "코어" in meta["group"] and (pbr is not None and pbr <= 0.55) and (dy is not None and dy >= 3.0):
            signal = "ACCUMULATE"
        elif "코어" in meta["group"]:
            signal = "STRONG_HOLD"
        elif (pbr is not None and pbr <= 0.65) and (dy is not None and dy >= 4.5):
            signal = "WATCH_ENTRY"
        else:
            signal = "WATCH"

        return {
            "ticker": sc,
            "name": meta["name"],
            "group": meta["group"],
            "weight_band": meta["weight_band"],
            "track": meta["track"],
            "signal": signal,
            "price": rt["price"] or yf_m["price"],
            "chg_1d_pct": rt["chg_pct"] if rt["chg_pct"] is not None else yf_m["chg_1d_pct"],
            "ret_1m_pct": yf_m["ret_1m_pct"],
            "ret_6m_pct": yf_m["ret_6m_pct"],
            "per": per,
            "pbr": pbr,
            "roe_pct": roe,
            "opm_pct": opm,
            "debt_ratio_pct": debt,
            "audit_basis": fin["audit_basis"],
            "div_yield_pct": dy,
            "has_red_flag": has_rf,
            "red_flags": red_flags[:2],
            "today_disclosures": today_disc,
            "latest_disclosure": latest,
            "disclosure_link": disc_link,
        }

    with ThreadPoolExecutor(max_workers=8) as ex:
        return list(ex.map(_fetch_core_watch, CORE_WATCH_UNIVERSE.items()))

def collect_region_etfs():
    def _fetch_region_etf(etf):
        m = fetch_yf_metrics(etf["ticker"], is_etf=True)
        r1m = m["ret_1m_pct"]
        r6m = m["ret_6m_pct"]
        pe = m["per"]
        if (r1m is not None and r1m >= 2.0) and (r6m is not None and r6m >= 5.0) and (pe is None or pe <= 22.0):
            signal = "OVERWEIGHT"
        elif (r1m is not None and r1m <= -3.0) and (r6m is not None and r6m < 0.0):
            signal = "UNDERWEIGHT_CAUTION"
        else:
            signal = "NEUTRAL_HOLD"
        return {
            "region": etf["region"],
            "ticker": etf["ticker"],
            "name": etf["name"],
            "price": m["price"],
            "chg_1d_pct": m["chg_1d_pct"],
            "ret_1w_pct": m["ret_1w_pct"],
            "ret_1m_pct": r1m,
            "ret_6m_pct": r6m,
            "ret_1y_pct": m["ret_1y_pct"],
            "per": pe,
            "div_yield_pct": m["div_yield_pct"],
            "signal": signal,
        }
    with ThreadPoolExecutor(max_workers=6) as ex:
        return list(ex.map(_fetch_region_etf, REGION_ETFS))

def collect_bi_2027_all50():
    """
    BI 2027 선정 50개 전 종목 일괄 수집 및 30점 만점(가치10+배당10+성장10) + 상대 백분위(Pctl) 평가
    - 선별 7종목(priority_rank 1~7)을 최선순위로 고정 배치하고, 나머지 43종목은 총점순 정렬
    """
    def _eval_bi_item(item):
        tkr = item["ticker"]
        m = fetch_yf_metrics(tkr, is_etf=False)
        if tkr.endswith(".KS") or tkr.endswith(".KQ"):
            kr_code = tkr.split(".")[0]
            rt = fetch_kr_realtime(kr_code)
            if rt["price"]:
                m["price"] = rt["price"]
            if rt["chg_pct"] is not None:
                m["chg_1d_pct"] = rt["chg_pct"]
            if rt["per"]:
                m["per"] = rt["per"]
            if rt["pbr"]:
                m["pbr"] = rt["pbr"]
            if rt["div_yield"] is not None:
                m["div_yield_pct"] = rt["div_yield"]

        is_top7 = item["priority_rank"] <= 7
        bonus_pt = 1.5 if is_top7 else 0.5
        sc = calc_unified_30_score(
            per=m["per"],
            pbr=m["pbr"],
            div_yield_pct=m["div_yield_pct"],
            roe_pct=m["roe_pct"],
            rev_growth_pct=m["rev_growth_pct"],
            earn_growth_pct=m["earn_growth_pct"],
            ret_6m_pct=m["ret_6m_pct"],
            bonus_div_pt=bonus_pt,
        )

        tot = sc["total_30"]
        per = m["per"]
        roe = m["roe_pct"]
        r6m = m["ret_6m_pct"]

        if "NEG_EQUITY" in sc["outliers"]:
            signal = "EVENT_CAUTION"
        elif tot >= 18.0:
            signal = "STRONG_BUY"
        elif tot >= 14.0 and (r6m is not None and r6m <= -15.0):
            signal = "ACCUMULATE"
        elif tot >= 13.0 and (roe is not None and roe >= 14.0):
            signal = "BUY_ON_DIP"
        elif per is None or (roe is not None and roe < 0):
            signal = "EVENT_CAUTION"
        else:
            signal = "WATCH_HOLD"

        return {
            **item,
            **m,
            "val_10": sc["val_10"],
            "div_10": sc["div_10"],
            "gro_10": sc["gro_10"],
            "total_30": tot,
            "confidence_pct": sc["confidence_pct"],
            "outliers": sc["outliers"],
            "signal": signal,
        }

    with ThreadPoolExecutor(max_workers=12) as ex:
        results = list(ex.map(_eval_bi_item, BI_2027_50_UNIVERSE))

    # BI 50 전체 및 국가군 내 상대 백분위 산출
    assign_group_percentiles(results, lambda x: "US" if x["country"] == "US" else "NON_US", "total_30", "pctl")

    top7_list = sorted([r for r in results if r["priority_rank"] <= 7], key=lambda x: x["priority_rank"])
    rest43_list = sorted([r for r in results if r["priority_rank"] > 7], key=lambda x: (-x["total_30"], x["bi_no"]))
    return top7_list + rest43_list

def build_dividend_and_pref_analysis(watchlist, code_to_corp):
    """
    배당성장 유니버스 전 종목 일체 30점 만점(가치10+배당10+성장10) + 시장별 상대 백분위(Pctl) 점수화
    - 우선주(PREF_OUTLIER)는 독립 랭킹에서 격리하고 모회사 보통주 배당 스프레드 가산점(+0~2.0점)으로 귀속
    """
    kr_yf_map = {}
    for it in watchlist:
        if it["market"] == "KR":
            kr_yf_map[it["ticker"]] = it.get("yf_ticker") or f"{it['ticker']}.KS"
            p_tkr = it.get("parent_ticker", it["ticker"])
            if p_tkr not in kr_yf_map:
                kr_yf_map[p_tkr] = f"{p_tkr}.KS"

    kr_cache = {}
    def _fetch_kr_div(sc):
        corp_code = code_to_corp.get(sc, "")
        rt = fetch_kr_realtime(sc)
        yf_m = fetch_yf_metrics(kr_yf_map.get(sc, f"{sc}.KS"))
        if yf_m["price"] is None:
            alt = f"{sc}.KQ" if kr_yf_map.get(sc, "").endswith(".KS") else f"{sc}.KS"
            yf_m = fetch_yf_metrics(alt)
        fin = fetch_dart_financial_audit(corp_code)
        disc = fetch_dart_disclosures(corp_code, bgn_de=D30_STR, page_count=8)
        return sc, rt, yf_m, fin, disc

    with ThreadPoolExecutor(max_workers=10) as ex:
        for sc, rt, yf_m, fin, disc in ex.map(_fetch_kr_div, kr_yf_map.keys()):
            kr_cache[sc] = {"rt": rt, "yf": yf_m, "fin": fin, "disc": disc}

    non_kr = [it for it in watchlist if it["market"] != "KR"]
    global_cache = {}
    with ThreadPoolExecutor(max_workers=10) as ex:
        futs = {ex.submit(fetch_yf_metrics, it.get("yf_ticker") or it["ticker"]): it["ticker"] for it in non_kr}
        for fut in as_completed(futs):
            global_cache[futs[fut]] = fut.result()

    grouped = {}
    pref_spread_list = []

    for it in watchlist:
        mkt = it["market"]
        tkr = it["ticker"]
        p_tkr = it.get("parent_ticker", tkr)
        p_name = it.get("parent_name", it["name"])
        is_pref = (
            bool(it.get("is_preferred", False))
            or it.get("track") == "PREF_SPREAD"
            or (mkt == "KR" and str(it.get("name", "")).endswith(("우", "우B", "우C")) and tkr != p_tkr)
        )

        grp = grouped.setdefault(p_tkr, {
            "parent_ticker": p_tkr,
            "parent_name": p_name,
            "market": mkt,
            "sector": it.get("sector", ""),
            "eval_profile": it.get("eval_profile", "") if not is_pref else "KR_OPERATING",
            "is_held": bool(it.get("is_held", False)) or (p_tkr in CORE_WATCH_UNIVERSE),
            "common_metrics": {},
            "preferred_variants": [],
            "disclosures_30d": [],
            "flags": []
        })

        if it.get("is_held") or (p_tkr in CORE_WATCH_UNIVERSE):
            grp["is_held"] = True
        if not is_pref and it.get("eval_profile"):
            grp["eval_profile"] = it["eval_profile"]

        if mkt == "KR":
            if not grp["common_metrics"]:
                pb = kr_cache.get(p_tkr, {})
                prt, pyf, pfin = pb.get("rt", {}), pb.get("yf", {}), pb.get("fin", {})
                grp["common_metrics"] = {
                    "price": prt.get("price") or pyf.get("price"),
                    "ret_1m_pct": pyf.get("ret_1m_pct"),
                    "ret_6m_pct": pyf.get("ret_6m_pct"),
                    "per": prt.get("per") or pyf.get("per"),
                    "pbr": prt.get("pbr") or pyf.get("pbr"),
                    "roe_pct": pfin.get("roe_pct") if pfin.get("roe_pct") is not None else pyf.get("roe_pct"),
                    "opm_pct": pfin.get("opm_pct"),
                    "debt_ratio_pct": pfin.get("debt_ratio_pct"),
                    "div_yield_pct": prt.get("div_yield") if prt.get("div_yield") is not None else pyf.get("div_yield_pct"),
                    "rev_growth_pct": pyf.get("rev_growth_pct"),
                    "earn_growth_pct": pyf.get("earn_growth_pct"),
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
                    bonus += min(1.2, dy_sprd * 0.4)
                if disc_pct and disc_pct > 0:
                    bonus += min(0.8, disc_pct * 0.015)
                bonus = round(min(2.0, bonus), 2)
                grp["preferred_variants"].append({
                    "ticker": tkr, "name": it["name"], "div_yield_pct": p_dy,
                    "discount_pct": disc_pct, "dy_spread_pct": dy_sprd, "bonus": bonus
                })
                if p_price and c_price and disc_pct is not None:
                    pref_spread_list.append({
                        "pref_ticker": tkr,
                        "pref_name": it["name"],
                        "common_name": p_name,
                        "common_price": c_price,
                        "pref_price": p_price,
                        "discount_pct": disc_pct,
                        "pref_dy": p_dy,
                        "dy_spread": dy_sprd,
                        "signal": "ACCUMULATE (초과할인)" if disc_pct >= 35.0 else "WATCH_ENTRY (적정할인)",
                    })
        else:
            grp["common_metrics"] = global_cache.get(tkr, {})

    scored = []
    for p_tkr, g in grouped.items():
        cm = g["common_metrics"]
        pbr = cm.get("pbr")
        per = cm.get("per")
        dy = cm.get("div_yield_pct")
        roe = cm.get("roe_pct")
        debt = cm.get("debt_ratio_pct")
        prof = g.get("eval_profile", "")

        has_rf = False
        has_pos_disc = False
        for d in g["disclosures_30d"]:
            if d.get("is_today"):
                g["flags"].append(f"금일공시:{d['title']}")
            if d.get("is_trigger"):
                has_pos_disc = True
            if d.get("is_red_flag"):
                has_rf = True
                g["flags"].append(f"RedFlag:{d['title']}")

        pref_bonus = max([pv["bonus"] for pv in g["preferred_variants"]], default=0.0)
        extra_div_pt = pref_bonus + (0.8 if has_pos_disc else 0.3)

        sc = calc_unified_30_score(
            per=per,
            pbr=pbr,
            div_yield_pct=dy,
            roe_pct=roe,
            rev_growth_pct=cm.get("rev_growth_pct"),
            earn_growth_pct=cm.get("earn_growth_pct"),
            ret_6m_pct=cm.get("ret_6m_pct"),
            bonus_div_pt=extra_div_pt,
            has_red_flag=has_rf,
        )

        if g["is_held"]:
            g["flags"].append("코어·관찰보유")
        if pref_bonus > 0:
            g["flags"].append(f"우선주우위(+{pref_bonus}점)")
        for out_tag in sc["outliers"]:
            g["flags"].append(out_tag)

        g["val_10"] = sc["val_10"]
        g["div_10"] = sc["div_10"]
        g["gro_10"] = sc["gro_10"]
        g["total_30"] = sc["total_30"]
        g["confidence_pct"] = sc["confidence_pct"]
        g["flags"] = list(dict.fromkeys(g["flags"]))

        tot = sc["total_30"]
        if has_rf or (prof != "FINANCIAL" and debt is not None and debt >= 180.0):
            g["signal"] = "FINANCIAL_CAUTION"
        elif "NEG_EQUITY" in sc["outliers"]:
            g["signal"] = "FINANCIAL_CAUTION"
        elif tot >= 21.0:
            g["signal"] = "ACCUMULATE"
        elif g["is_held"] or tot >= 17.5:
            g["signal"] = "STRONG_HOLD"
        elif tot >= 14.0:
            g["signal"] = "WATCH_ENTRY"
        else:
            g["signal"] = "WATCH"

        scored.append(g)

    # 시장(KR / US / CN·HK) 내부 상대 백분위(Pctl) 산출
    assign_group_percentiles(scored, lambda x: x["market"], "total_30", "pctl")

    scored.sort(key=lambda x: x["total_30"], reverse=True)

    os.makedirs(REPORT_DIR, exist_ok=True)
    hist_path = os.path.join(REPORT_DIR, "rank_history.json")
    prev_ranks = {}
    if os.path.exists(hist_path):
        try:
            with open(hist_path, "r", encoding="utf-8") as f:
                prev_ranks = json.load(f)
        except Exception:
            prev_ranks = {}

    new_ranks = {}
    for idx, g in enumerate(scored, 1):
        tkr = g["parent_ticker"]
        new_ranks[tkr] = idx
        if tkr not in prev_ranks:
            g["rank_delta"] = "NEW"
        else:
            diff = prev_ranks[tkr] - idx
            g["rank_delta"] = f"+{diff}" if diff > 0 else str(diff)

    if not DRY_RUN:
        try:
            with open(hist_path, "w", encoding="utf-8") as f:
                json.dump(new_ranks, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    pref_spread_list.sort(key=lambda x: (x["discount_pct"] or 0), reverse=True)
    return scored, pref_spread_list, len(watchlist), len(grouped)

def scan_kr_new_radar(excluded_codes, code_to_corp):
    radar_map = {}
    sess = get_session()
    for page in range(1, 7):
        try:
            res = sess.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "bgn_de": D7_STR, "end_de": TODAY_STR,
                "page_no": page, "page_count": 100
            }, timeout=12).json()
            if res.get("status") != "000":
                break
            for d in (res.get("list") or []):
                sc = (d.get("stock_code") or "").strip()
                cname = (d.get("corp_name") or "").strip()
                if not re.match(r"^\d{6}$", sc) or sc in excluded_codes or "스팩" in cname or "리츠" in cname:
                    continue
                rnm = (d.get("report_nm") or "").strip()
                rdt = (d.get("rcept_dt") or "").strip()
                rno = (d.get("rcept_no") or "").strip()
                if any(w in rnm for w in POSITIVE_TRIGGERS) and not any(w in rnm for w in RED_FLAG_WORDS):
                    entry = radar_map.setdefault(sc, {
                        "ticker": sc, "name": cname, "events": [],
                        "daily_cnt": 0, "weekly_cnt": 0, "score": 0
                    })
                    entry["events"].append({
                        "date": rdt, "title": rnm, "doc_id": rno,
                        "url": f"{DART_VIEW_BASE}{rno}" if rno else ""
                    })
                    entry["weekly_cnt"] += 1
                    w_pts = 4 if any(k in rnm for k in ("공개매수", "소각", "기업가치제고")) else (3 if "대량보유" in rnm else 2)
                    if rdt == TODAY_STR:
                        entry["daily_cnt"] += 1
                        entry["score"] += w_pts * 2
                    else:
                        entry["score"] += w_pts
        except Exception:
            break

    hits = list(radar_map.values())
    top_candidates = sorted(hits, key=lambda x: (x["score"], x["weekly_cnt"]), reverse=True)[:6]
    for it in top_candidates:
        sc = it["ticker"]
        m = fetch_kr_realtime(sc)
        fa = fetch_dart_financial_audit(code_to_corp.get(sc, ""))
        it["metrics"] = m
        it["fin_audit"] = fa
        it["events"].sort(key=lambda e: e["date"], reverse=True)
        it["events"] = it["events"][:3]
        top_ev = it["events"][0] if it["events"] else None
        it["disclosure_link"] = f"[{top_ev['title'][:22]}]({top_ev['url']})" if top_ev else "N/A"
        it["cycle_label"] = "일간" if it["daily_cnt"] > 0 else "주간"

        opm = fa.get("opm_pct")
        debt = fa.get("debt_ratio_pct")
        pbr = m.get("pbr")
        if (opm is not None and opm < 0) or (debt is not None and debt >= 150.0):
            it["signal"] = "FINANCIAL_CAUTION"
            it["rec_weight"] = "0.0% (편입 배제)"
        elif (pbr is not None and 0 < pbr <= 0.65) and (opm is not None and opm >= 5.0):
            it["signal"] = "ACCUMULATE"
            it["rec_weight"] = "신규 2~5% 편입권장"
        else:
            it["signal"] = "WATCH"
            it["rec_weight"] = "0.0% (관망 0%)"
    return top_candidates

def extract_us_ticker(src):
    tickers = src.get("tickers") or []
    if tickers and str(tickers[0]).strip():
        return str(tickers[0]).strip().upper()
    for dn in (src.get("display_names") or []):
        for cand in re.findall(r"\(([A-Z]{1,5}(?:-[A-Z])?)\)", str(dn)):
            if cand != "CIK":
                return cand
    return ""

def scan_us_new_radar(excluded_tickers):
    us_hits = {}
    sess = get_session()
    try:
        resp = sess.get(SEC_SEARCH_URL, params={
            "q": '"tender offer" OR "activist" OR "share repurchase"',
            "forms": "SC 13D,SC TO-T",
            "dateRange": "custom",
            "startdt": D7_DASH,
            "enddt": TODAY_DASH,
        }, headers=SEC_HEADERS, timeout=12).json()
        for h in ((resp.get("hits") or {}).get("hits") or [])[:25]:
            src = h.get("_source") or {}
            tkr = extract_us_ticker(src)
            if not tkr or tkr in excluded_tickers or tkr in us_hits or len(us_hits) >= 5:
                continue
            names = src.get("display_names") or [tkr]
            yf_m = fetch_yf_metrics(tkr)
            adsh = str(src.get("adsh", "")).strip()
            form_type = src.get("form", "")
            pbr = yf_m["pbr"]
            sig = "WATCH_ENTRY" if ("TO-T" in form_type or (pbr is not None and 0 < pbr <= 1.2)) else "WATCH"
            us_hits[tkr] = {
                "ticker": tkr,
                "name": str(names[0]).split("(")[0].strip(),
                "form": form_type,
                "filed_at": src.get("file_date", ""),
                "doc_id": adsh,
                "url": f"https://www.sec.gov/edgar/searchedgar/companysearch?q={tkr}",
                "signal": sig,
                "metrics": {
                    "price": yf_m["price"],
                    "per": yf_m["per"],
                    "pbr": pbr,
                    "roe_pct": yf_m["roe_pct"],
                    "div_yield_pct": yf_m["div_yield_pct"],
                }
            }
    except Exception:
        pass
    return list(us_hits.values())

# ==============================================================================
# 7. 4대 구루 합의 평결 & 깐깐한 김이사 최종 감사관 행정 명령 (현역 모델 라우터)
# ==============================================================================
def generate_guru_synthesis(payload):
    fallback = {
        "core_comments": {},
        "kr_radar_comments": {},
        "us_radar_comments": {},
        "guru_verdict": {
            "buffett": "거시 변동성이 확대될수록 무차입 순현금과 배당기준일 공시가 확인된 저PBR 코어 자산을 하단에서 분할 매수하는 안전마진 원칙이 유효합니다.",
            "munger": "단순 고배당이나 자본잠식(NEG_EQUITY)·ROE 극단치(ROE_CAP_40%) 종목에 현혹되지 말고 영업이익률·부채비율·실제 수익 전환 여부를 반드시 검증해야 합니다.",
            "duan_yongping": "주가의 단기 소음보다 기업이 벌어들이는 현금흐름과 자사주 소각·배당 등 본분(本分)에 충실한 자본 배분 공시에 집중해야 합니다.",
            "li_lu": "BI 2027 최선순위 7종목 중 실적·가치 겸비 종목과 시장별 상대 백분위(Pctl) 상위권 배당성장주 및 초과할인 우선주 스프레드에서 복리 기회를 포착할 수 있습니다."
        },
        "chief_auditor_orders": [
            "1. 코어 자산 집행 원칙: ACCUMULATE 시그널이 부여된 저PBR·고수익 코어 핵심주에 대해 목표 비중 밴드 상단 범위 내에서 분할 매수를 집행할 것.",
            "2. BI 2027 50종목 및 배당성장 전수 검증 원칙: 가치(10)·배당(10)·성장(10) 30점 만점과 시장별 상대 백분위(Pctl), 데이터 충족률을 교차 검증할 것.",
            "3. 부실·극단치 종목 편입 절대 금지: 영업이익 적자, 부채비율 150% 초과, 자본잠식(NEG_EQUITY)으로 FINANCIAL_CAUTION이 발령된 종목은 편입을 엄격히 차단할 것."
        ]
    }
    if not GEMINI_API_KEY:
        return fallback

    compact_payload = {
        "macro": payload["macro"],
        "core_watch": [
            {
                "ticker": c["ticker"], "name": c["name"], "group": c["group"], "signal": c["signal"],
                "price": c["price"], "per": c["per"], "pbr": c["pbr"],
                "roe": c["roe_pct"], "opm": c["opm_pct"], "debt": c["debt_ratio_pct"],
                "dy": c["div_yield_pct"], "latest_disc": (c["latest_disclosure"] or {}).get("title")
            }
            for c in payload["core_and_watch_8"]
        ],
        "bi_top7": [
            {
                "rank": b["priority_rank"], "name": b["name"], "ticker": b["ticker"],
                "val_10": b["val_10"], "div_10": b["div_10"], "gro_10": b["gro_10"],
                "total_30": b["total_30"], "pctl": b["pctl"], "signal": b["signal"]
            }
            for b in payload["bi_2027_50"][:7]
        ],
        "dividend_top8": [
            {
                "ticker": d["parent_ticker"], "name": d["parent_name"], "market": d["market"],
                "val_10": d["val_10"], "div_10": d["div_10"], "gro_10": d["gro_10"],
                "total_30": d["total_30"], "pctl": d["pctl"], "signal": d["signal"]
            }
            for d in payload["dividend_all"][:8]
        ],
        "kr_radar": [
            {
                "ticker": k["ticker"], "name": k["name"], "signal": k["signal"],
                "metrics": k["metrics"], "fin": k["fin_audit"], "events": [e["title"] for e in k["events"]]
            }
            for k in payload["new_radar"]["kr"]
        ],
        "us_radar": payload["new_radar"]["us"],
    }

    prompt = f"""
너는 가치투자 4대 구루(워렌 버핏, 찰리 멍거, 단융핑, 리루) 위원회이자 깐깐한 김이사(수석 감사관)이다.
제공된 실시간 정량 원장(JSON) 전체를 통합 분석하여 아래 JSON 스키마에 맞춰 한국어 분석 및 최종 투자 의사결정을 생성하라.
(금액·주수 표기 금지, 원장에 없는 수치 추정 절대 금지, 실제 포착된 티커와 수치를 직접 인용할 것)

[실시간 통합 원장]:
{json.dumps(compact_payload, ensure_ascii=False)}

출력 JSON 스키마 (반드시 유효한 JSON만 출력):
{{
  "core_comments": {{
    "016590": "공시 및 회계감사 수치 기반 1~2문장 코멘트",
    "111710": "...",
    "028100": "...",
    "007700": "...",
    "078000": "...",
    "036560": "...",
    "015360": "...",
    "036530": "..."
  }},
  "kr_radar_comments": {{
    "티커6자리": "공시 트리거 및 재무 건전성 기반 4대 구루 의사결정 근거 1~2문장"
  }},
  "us_radar_comments": {{
    "미국티커": "SEC 공시 및 밸류에이션 기반 4대 구루 판단 1~2문장"
  }},
  "guru_verdict": {{
    "buffett": "워렌 버핏 관점의 거시·코어 자산 안전마진 및 현금창출력 총평 (2~3문장, 실제 종목·수치 인용)",
    "munger": "찰리 멍거 관점의 회계 품질·부채·영업이익률 리스크 필터링 총평 (2~3문장, 실제 종목·수치 인용)",
    "duan_yongping": "단융핑 관점의 본분(本分)·주주환원 공시(소각·배당) 실행력 총평 (2~3문장, 실제 종목·수치 인용)",
    "li_lu": "리루 관점의 BI 2027 최선순위 7종목 및 배당성장 전수 30점 만점 상위 복리 기회 총평 (2~3문장, 실제 종목·수치 인용)"
  }},
  "chief_auditor_orders": [
    "1. 코어 자산 집행 원칙: (구체적 실행 지침 1~2문장)",
    "2. BI 2027 50종목 및 배당성장 전수 감사 원칙: (가치10·배당10·성장10 및 상대 백분위 기준 실행 지침 1~2문장)",
    "3. 부실·극단치 종목 편입 절대 금지 및 공시 추적: (구체적 차단 기준 및 후속 감사 명령 1~2문장)"
  ]
}}
"""
    client = genai.Client(api_key=GEMINI_API_KEY)
    candidates = list(GEMINI_MODEL_CANDIDATES)
    try:
        for m in client.models.list():
            mname = getattr(m, "name", "")
            if "gemini" in mname and "flash" in mname and "tts" not in mname and "image" not in mname:
                short_name = mname.replace("models/", "")
                if short_name not in candidates:
                    candidates.append(short_name)
    except Exception:
        pass

    for model_name in candidates[:5]:
        try:
            resp = client.models.generate_content(
                model=model_name,
                contents=prompt,
                config=types.GenerateContentConfig(
                    temperature=0.15,
                    response_mime_type="application/json"
                ),
            )
            txt = (getattr(resp, "text", None) or "").strip()
            if txt:
                parsed = json.loads(txt)
                if isinstance(parsed, dict):
                    print(f"✅ [4대 구루·김이사 종합 의결 생성 완료] 사용 모델: {model_name}", flush=True)
                    return parsed
        except Exception as e:
            print(f"⚠️ 모델 {model_name} 폴백 전환: {e}", flush=True)
            time.sleep(1.2)
    return fallback

def build_reports(payload, guru_data):
    macro = payload["macro"]
    core_watch = payload["core_and_watch_8"]
    region_etfs = payload["region_etfs_10"]
    bi_50 = payload["bi_2027_50"]
    div_all = payload["dividend_all"]
    pref_all = payload["preferred_all"]
    kr_radar = payload["new_radar"]["kr"]
    us_radar = payload["new_radar"]["us"]

    core_comments = guru_data.get("core_comments") or {}
    kr_comments = guru_data.get("kr_radar_comments") or {}
    us_comments = guru_data.get("us_radar_comments") or {}
    verdict = guru_data.get("guru_verdict") or {}
    orders = guru_data.get("chief_auditor_orders") or []

    acc_cores = [f"{c['name']}({c['ticker']})" for c in core_watch if "코어" in c["group"] and c["signal"] in ("ACCUMULATE", "STRONG_HOLD")]
    caution_watch = [f"{c['name']}({c['ticker']})" for c in core_watch if c["signal"] == "FINANCIAL_CAUTION"]
    top_bi = bi_50[0] if bi_50 else None
    top_div = div_all[0] if div_all else None
    top_pref = pref_all[0] if pref_all else None
    top_kr = kr_radar[0] if kr_radar else None

    md = [
        "# 📊 AI Berkshire 글로벌 투자·공시 정밀 감사 브리핑 (v9.7 무결성 완결판)",
        f"- **기준 시각:** {NOW_KST} | **감사 기준:** OpenDART · FRED · Yahoo Finance 실측 원장 | **거시 국면:** **{macro['regime']}**",
        "- **통일 30점 만점 고도화 기준:** `가치(10점: PBR·PER, 자본잠식 0점)` + `배당(10점: 배당률·우선주스프레드)` + `성장(10점: ROE[40%상한캡]·성장률)` + `시장내 상대백분위(Pctl) 및 데이터충족률`",
        "- **5색 시맨틱 범례:** `파랑(핵심종목·티커·원문링크·수치)` | `초록(STRONG_BUY·ACCUMULATE·STRONG_HOLD·OVERWEIGHT)` | `빨강(FINANCIAL_CAUTION·EVENT_CAUTION·NEG_EQUITY·RedFlag)` | `보라(BUY_ON_DIP·WATCH_ENTRY·구루판결)` | `검정(일반데이터)`",
        "",
        "## 0. [5초 요약] AI Berkshire 핵심 감사 대시보드",
        "| 구분 | 주요 진단 수치 및 감사 상태 | 액션 시그널 | 핵심 감사관 요약 의견 |",
        "| :--- | :--- | :---: | :--- |",
        f"| **거시 환경 (Macro 7)** | **{macro['regime']}** (Degraded: {macro['degraded_count']}개) | **{macro['regime'].split()[0]}** | VIX·하이일드 스프레드·실질금리 종합 진단 기반 선별적 가치배분 유지 |",
        f"| **Track A (코어 포트폴리오)** | {', '.join(acc_cores[:2]) if acc_cores else '코어 4종목 밴드 점검'} | **ACCUMULATE** | 배당기준일·수주 공시 및 무차입 순현금·저PBR 안전마진 확인 종목 분할매수 유지 |",
        f"| **Track A (지정 관찰군)** | {', '.join(caution_watch) if caution_watch else '특이 경고 없음 (정상 관찰)'} | **{'FINANCIAL_CAUTION' if caution_watch else 'WATCH'}** | 영업이익률(OPM)·부채비율 150% 기준 실시간 회계감사 통과 종목만 선별 진입 |",
        f"| **BI 2027 최선순위 Top 7 (총 50)** | 1순위 {top_bi['name'] if top_bi else 'N/A'} (`{top_bi['ticker'] if top_bi else ''}`) · {top_bi['total_30'] if top_bi else 0}/30점 (Pctl {top_bi['pctl'] if top_bi else 0}%) | **{top_bi['signal'] if top_bi else 'WATCH_HOLD'}** | 선별 7종목 최선순위 배치 및 나머지 43개 기업 포함 총 50종목 전수 평가 |",
        f"| **배당성장 전수 ({len(div_all)}종목)** | 1위 {top_div['parent_name'] if top_div else 'N/A'} ({top_div['total_30'] if top_div else 0}/30점) · 우선주 {top_pref['pref_name'] if top_pref else 'N/A'} {fmt_num(top_pref['discount_pct'] if top_pref else None, '%', 1)} 할인 | **{top_div['signal'] if top_div else 'WATCH'}** | 우선주 격리·자본잠식 0점·ROE 40% 캡·시장별 백분위(Pctl) 적용 전수 채점 |",
        f"| **신규 공시 레이더 1위** | {top_kr['name'] if top_kr else '포착 대기'} (`{top_kr['ticker'] if top_kr else '-'}`) | **{top_kr['signal'] if top_kr else 'WATCH'}** | 최근 7일 주주가치 트리거(소각·배당·대량보유) 및 DART 재무 건전성 교차 검증 |",
        "",
        f"## 1. [1/6] 거시환경 & 7대 매크로 지표 (1D·1W·1M·6M) 기관 국면 진단",
        f"- **종합 판정 국면:** **{macro['regime']}** (Degraded 지표 수: {macro['degraded_count']}개)",
        "| 지표 코드 | 지표명 | 최신값 | 1D 변동 | 1W 변동 | 1M 변동 | 6M 변동 | 액션 시그널 | 감사관 해석 및 스트레스 레벨 |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]

    for r in macro["indicators"]:
        u = r["unit"]
        md.append(
            f"| `{r['code']}` | {r['name']} | {fmt_num(r['latest'], u)} | "
            f"{fmt_num(r['chg_1d'], u, 2, True)} | {fmt_num(r['chg_1w'], u, 2, True)} | "
            f"{fmt_num(r['chg_1m'], u, 2, True)} | {fmt_num(r['chg_6m'], u, 2, True)} | **{r['signal']}** | {r['note']} |"
        )

    md.extend([
        "",
        "## 2. [2/6] 코어 보유 4종목 & 지정 관찰 4종목 정밀 회계감사",
        "| 구분 | 종목명(티커) | 목표 비중 밴드 | 투자 트랙 | 현재가(1D) | PER / PBR / ROE | 배당률 / OPM / 부채비율 | 액션 시그널 | 최신 공시 |",
        "| :--- | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |",
    ])
    for c in core_watch:
        stk = make_stock_link(c["name"], c["ticker"])
        p_str = f"{fmt_num(c['price'], '원', 0)} ({fmt_num(c['chg_1d_pct'], '%', 2, True)})"
        val_str = f"{fmt_num(c['per'], 'x')} / {fmt_num(c['pbr'], 'x')} / {fmt_num(c['roe_pct'], '%', 1)}"
        fin_str = f"{fmt_num(c['div_yield_pct'], '%')} / {fmt_num(c['opm_pct'], '%', 1)} / {fmt_num(c['debt_ratio_pct'], '%', 1)}"
        rf_tag = "🚨 RedFlag" if c["has_red_flag"] else "✅ 정상"
        md.append(
            f"| {c['group']} | {stk} (`{c['ticker']}`) | {c['weight_band']} | {c['track']} | {p_str} | "
            f"{val_str} | {fin_str} | **{c['signal']}** | {c['disclosure_link']} ({rf_tag}) |"
        )

    md.append("")
    md.append("### 🧭 코어·관찰 8종목 감사관 실천 지침 및 4대 구루 코멘트")
    for c in core_watch:
        bold_name = f"**{c['name']}**"
        comm = core_comments.get(c["ticker"]) or f"{c['track']} 기준 PBR {fmt_num(c['pbr'], 'x')}, OPM {fmt_num(c['opm_pct'], '%', 1)}, 부채비율 {fmt_num(c['debt_ratio_pct'], '%', 1)} ({c['audit_basis']}) 검증 완료."
        md.append(f"- {make_stock_link(bold_name, c['ticker'])} (`{c['ticker']}`) | 공시근거: {c['disclosure_link']} | **Comment (구루 감사):** {comm}")

    md.extend([
        "",
        "## 3. [3/6] 글로벌 10개 권역 ETF & BI 선정 ‘2027년 주목할 50개 기업’ 전수 평가",
        "### (3-1) 글로벌 10개 권역 대표 ETF 성과 현황 (1D·1W·1M·6M·1Y)",
        "| 권역 | ETF (티커) | 현재가($) | 1D | 1W | 1M | 6M | 1Y | PER / 배당률 | 액션 시그널 |",
        "| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for e in region_etfs:
        etf_link = make_stock_link(e["ticker"], e["ticker"])
        md.append(
            f"| {e['region']} | {etf_link} ({e['name']}) | {fmt_num(e['price'], '', 2)} | "
            f"{fmt_num(e['chg_1d_pct'], '%', 2, True)} | {fmt_num(e['ret_1w_pct'], '%', 2, True)} | "
            f"{fmt_num(e['ret_1m_pct'], '%', 2, True)} | {fmt_num(e['ret_6m_pct'], '%', 2, True)} | "
            f"{fmt_num(e['ret_1y_pct'], '%', 2, True)} | {fmt_num(e['per'], 'x')} / {fmt_num(e['div_yield_pct'], '%')} | **{e['signal']}** |"
        )

    md.extend([
        "",
        "### (3-2) BI 2027 주목할 기업 50곳 전수 평가표 (선별 7종목 최선순위 + 나머지 43종목 일괄 반영)",
        "- **배점 기준 (30점 만점):** `가치(10점: PBR·PER)` + `배당(10점: 배당률·환원)` + `성장(10점: ROE[40%캡]·성장률)` | `총점 [데이터충족%] · 권역Pctl`",
        "| 우선순위 | 구분 (BI번호) | 국가 | 종목명(티커) | 현재가 | PER / PBR | ROE / 배당률 | 매출성장(6M) | 세부점수 (가치/배당/성장) | 총점(30) [신뢰·Pctl] | 액션 시그널 | 2027 핵심 변곡점 (BI 가설) |",
        "| :---: | :---: | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ])
    for idx, b in enumerate(bi_50, 1):
        stk = make_stock_link(b["name"], b["ticker"])
        p_dig = 0 if b["country"] == "KR" else 2
        curr_lbl = "원" if b["country"] == "KR" else f" {b.get('currency', '')}".rstrip()
        g_txt = f"{fmt_num(b.get('rev_growth_pct'), '%', 1, True)} ({fmt_num(b.get('ret_6m_pct'), '%', 1, True)})"
        sub_sc = f"{b['val_10']} / {b['div_10']} / {b['gro_10']}"
        tot_lbl = f"**{b['total_30']}점** [{b['confidence_pct']}% · P{b['pctl']}%]"
        md.append(
            f"| {idx} | {b['tier']} (#{b['bi_no']}) | {b['country']} | {stk} (`{b['ticker']}`) | "
            f"{fmt_num(b['price'], curr_lbl, p_dig)} | {fmt_num(b['per'], 'x')} / {fmt_num(b['pbr'], 'x')} | "
            f"{fmt_num(b['roe_pct'], '%', 1)} / {fmt_num(b['div_yield_pct'], '%')} | {g_txt} | "
            f"{sub_sc} | {tot_lbl} | **{b['signal']}** | {b['theme']} |"
        )

    md.extend([
        "",
        f"## 4. [4/6] 배당성장 유니버스 전 종목 ({len(div_all)}종목 일체) & 우선주 스프레드 전수 분석",
        f"### (4-1) 배당성장 유니버스 전체 통합 순위표 ({len(div_all)}개 보통주 그룹 전수 — 우선주 분리·시장별 Pctl 병기)",
        "| 순위(변동) | 시장 | 종목명(티커) | 업종 | 현재가 | PER / PBR | ROE / 배당률 | 부채비율 / 6M | 세부점수 (가치/배당/성장) | 총점(30) [신뢰·시장Pctl] | 액션 시그널 | 특이 플래그 |",
        "| :---: | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ])
    for idx, g in enumerate(div_all, 1):
        cm = g["common_metrics"]
        stk = make_stock_link(g["parent_name"], g["parent_ticker"])
        flags_txt = ", ".join(g["flags"]) if g["flags"] else "-"
        p_unit = "원" if g["market"] == "KR" else ""
        p_dig = 0 if g["market"] == "KR" else 2
        sub_sc = f"{g['val_10']} / {g['div_10']} / {g['gro_10']}"
        tot_lbl = f"**{g['total_30']}점** [{g['confidence_pct']}% · P{g['pctl']}%]"
        md.append(
            f"| {idx} ({g.get('rank_delta', 'NEW')}) | {g['market']} | {stk} (`{g['parent_ticker']}`) | {g['sector']} | "
            f"{fmt_num(cm.get('price'), p_unit, p_dig)} | {fmt_num(cm.get('per'), 'x')} / {fmt_num(cm.get('pbr'), 'x')} | "
            f"{fmt_num(cm.get('roe_pct'), '%', 1)} / {fmt_num(cm.get('div_yield_pct'), '%')} | "
            f"{fmt_num(cm.get('debt_ratio_pct'), '%', 1)} / {fmt_num(cm.get('ret_6m_pct'), '%', 1, True)} | "
            f"{sub_sc} | {tot_lbl} | **{g['signal']}** | {flags_txt} |"
        )

    if pref_all:
        md.extend([
            "",
            f"### (4-2) 우선주(`PREF_OUTLIER`) 격리 및 배당 스프레드 전체 분석 ({len(pref_all)}종목 — 모회사 점수에 가산 귀속)",
            "| 순위 | 우선주 종목명(티커) | 보통주명 | 보통주가(원) | 우선주가(원) | 할인 괴리율 | 우선주 배당률 | 배당 스프레드 | 액션 시그널 |",
            "| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
        ])
        for idx, p in enumerate(pref_all, 1):
            pstk = make_stock_link(p["pref_name"], p["pref_ticker"])
            md.append(
                f"| {idx} | {pstk} (`{p['pref_ticker']}`) | {p['common_name']} | "
                f"{fmt_num(p['common_price'], '', 0)} | {fmt_num(p['pref_price'], '', 0)} | "
                f"**{fmt_num(p['discount_pct'], '%', 1)}** | {fmt_num(p['pref_dy'], '%')} | "
                f"{fmt_num(p['dy_spread'], '%p', 2, True)} | **{p['signal']}** |"
            )

    md.extend([
        "",
        "## 5. [5/6] 한·미 미편입 신규 공시·촉매 레이더 (구루 정밀 회계감사표)",
        "### (5-1) 한국 전 시장(KOSPI·KOSDAQ) 신규 주주가치 촉매 포착 상위 종목",
    ])
    if kr_radar:
        md.extend([
            "| 주기 | 종목명(티커) | 현재가(등락) | PER / PBR | ROE / 부채비율 / OPM | 배당률 | 액션 시그널 | 권장비중 | 대표 DART 공시 원문 |",
            "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
        ])
        for k in kr_radar:
            m = k["metrics"]
            fa = k["fin_audit"]
            stk = make_stock_link(k["name"], k["ticker"])
            md.append(
                f"| {k['cycle_label']} | {stk} (`{k['ticker']}`) | {fmt_num(m.get('price'), '원', 0)} ({fmt_num(m.get('chg_pct'), '%', 2, True)}) | "
                f"{fmt_num(m.get('per'), 'x')} / {fmt_num(m.get('pbr'), 'x')} | "
                f"{fmt_num(fa.get('roe_pct'), '%', 1)} / {fmt_num(fa.get('debt_ratio_pct'), '%', 1)} / {fmt_num(fa.get('opm_pct'), '%', 1)} | "
                f"{fmt_num(m.get('div_yield'), '%')} | **{k['signal']}** | {k['rec_weight']} | {k['disclosure_link']} |"
            )
        md.append("")
        for k in kr_radar:
            bold_name = f"**{k['name']}**"
            k_comm = kr_comments.get(k["ticker"]) or "주주가치 제고 공시 포착. PBR 및 부채비율·OPM 안전마진 검증 후 분할 접근 여부 판단."
            md.append(f"- {make_stock_link(bold_name, k['ticker'])} (`{k['ticker']}`) | 공시근거: {k['disclosure_link']} | **Comment (4대 구루 의사결정 근거):** {k_comm}")
    else:
        md.append("- 최근 7일 내 기존 유니버스 외 신규 주주가치 트리거 포착 종목이 없습니다.")

    if us_radar:
        md.extend([
            "",
            "### (5-2) 미국 SEC EDGAR 최근 7일 행동주의·공개매수 레이더",
            "| 티커 | 기업명 | 공시 양식 (일자) | 현재가($) | PER / PBR | ROE / 배당률 | 액션 시그널 |",
            "| :--- | :--- | :---: | :---: | :---: | :---: | :---: |",
        ])
        for u in us_radar:
            um = u["metrics"]
            stk = make_stock_link(u["ticker"], u["ticker"])
            md.append(
                f"| {stk} | {u['name']} | {u['form']} ({u['filed_at']}) | {fmt_num(um.get('price'), '', 2)} | "
                f"{fmt_num(um.get('per'), 'x')} / {fmt_num(um.get('pbr'), 'x')} | "
                f"{fmt_num(um.get('roe_pct'), '%', 1)} / {fmt_num(um.get('div_yield_pct'), '%')} | **{u['signal']}** |"
            )
        md.append("")
        for u in us_radar:
            bold_tkr = f"**{u['ticker']}**"
            u_comm = us_comments.get(u["ticker"]) or f"SEC {u['form']} 공시 포착. 밸류에이션 멀티플 및 현금흐름 검증 후 편입 여부 판단."
            md.append(f"- {make_stock_link(bold_tkr, u['ticker'])} ({u['name']}) | **Comment (4대 구루 의사결정 근거):** {u_comm}")

    md.extend([
        "",
        "## 6. [6/6] AI 버크셔 4인 거장 합의 평결 & 깐깐한 김이사 최종 감사관 행정 명령",
        "### 1) AI 버크셔 4인 거장 합의 평결",
        f"- **워렌 버핏 (Warren Buffett):** \"{verdict.get('buffett', '')}\"",
        f"- **찰리 멍거 (Charlie Munger):** \"{verdict.get('munger', '')}\"",
        f"- **단융핑 (Duan Yongping):** \"{verdict.get('duan_yongping', '')}\"",
        f"- **리루 (Li Lu):** \"{verdict.get('li_lu', '')}\"",
        "",
        "### 2) 깐깐한 김이사 최종 감사관 행정 명령",
    ])
    for ord_line in orders:
        md.append(f"> **{ord_line}**")

    md.extend([
        "",
        "※ 본 리포트는 OpenDART · FRED · Yahoo Finance 실시간 원장 데이터 기반 자동 감사 자료이며, 국내 종목명 클릭 시 네이버 증권, 해외 종목명 클릭 시 야후 파이낸스, 공시 제목 클릭 시 공식 원문 페이지로 즉시 이동합니다.",
    ])
    return "\n".join(md)

# ==============================================================================
# 8. 5색 시맨틱 HTML 렌더러 (파랑·초록·빨강·보라·검정), 상태 원장, Docs & 메일 발송
# ==============================================================================
def apply_five_color_html(escaped_text):
    s = re.sub(
        r"\[([^\]]+)\]\((https?://[^\)]+)\)",
        r'<a href="\2" target="_blank" style="color:#1d4ed8;text-decoration:underline;font-weight:700;">\1</a>',
        escaped_text,
    )
    s = re.sub(
        r"`([^`]+)`",
        r'<code style="color:#7e22ce;background:#f3e8ff;padding:1px 5px;border-radius:3px;font-size:12px;font-weight:600;">\1</code>',
        s,
    )
    green_terms = (
        "ACCUMULATE (초과할인)", "STRONG_BUY", "ACCUMULATE", "STRONG_HOLD", "OVERWEIGHT",
        "NORMAL_FLOW", "✅ 정상", "초과할인매력", "RISK_ON"
    )
    red_terms = (
        "FINANCIAL_CAUTION", "EVENT_CAUTION", "UNDERWEIGHT_CAUTION", "STRESS_ALERT",
        "🚨 RedFlag", "RedFlag", "NEG_EQUITY", "DEFENSIVE", "편입 배제"
    )
    purple_terms = (
        "WATCH_ENTRY (적정할인)", "BUY_ON_DIP", "WATCH_ENTRY", "WATCH_HOLD",
        "NEUTRAL_HOLD", "CAUTION_WATCH", "WATCH", "NEUTRAL", "ROE_CAP_40%", "DY_CAP_15%",
        "선별 Top7 (#1)", "선별 Top7 (#2)", "선별 Top7 (#3)", "선별 Top7 (#4)",
        "선별 Top7 (#5)", "선별 Top7 (#6)", "선별 Top7 (#7)",
        "Comment (구루 감사):", "Comment (4대 구루 의사결정 근거):",
        "워렌 버핏 (Warren Buffett):", "찰리 멍거 (Charlie Munger):",
        "단융핑 (Duan Yongping):", "리루 (Li Lu):", "적정할인구간"
    )

    for term in green_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#15803d;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#15803d;font-weight:700;">{term}</span>')
    for term in red_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#dc2626;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#dc2626;font-weight:700;">{term}</span>')
    for term in purple_terms:
        s = s.replace(f"**{term}**", f'<strong style="color:#7e22ce;">{term}</strong>')
        s = s.replace(term, f'<span style="color:#7e22ce;font-weight:700;">{term}</span>')

    s = re.sub(r"\*\*(.+?)\*\*", r'<strong style="color:#1d4ed8;">\1</strong>', s)

    s = re.sub(
        r"(\+\d+(?:\.\d+)?(?:%|%p))",
        r'<span style="color:#15803d;font-weight:600;">\1</span>',
        s,
    )
    s = re.sub(
        r"(-\d+(?:\.\d+)?(?:%|%p))",
        r'<span style="color:#dc2626;font-weight:600;">\1</span>',
        s,
    )
    return s

def markdown_to_email_html(md_text):
    lines = md_text.splitlines()
    html_parts = [
        '<html><body style="font-family: -apple-system, BlinkMacSystemFont, \'Malgun Gothic\', sans-serif; '
        'color: #1f2937; line-height: 1.6; max-width: 1220px; margin: 0 auto; padding: 16px;">'
    ]
    in_table = False
    table_rows = []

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
                c_html = apply_five_color_html(html.escape(c))
                html_parts.append(f'<{tag} style="border: 1px solid #cbd5e1; padding: 6px 8px; text-align: left; color: #1f2937;">{c_html}</{tag}>')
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
            html_parts.append(f'<h2 style="color:#0f172a;border-bottom:2px solid #0f172a;padding-bottom:6px;margin-top:18px;">{apply_five_color_html(html.escape(stripped[2:]))}</h2>')
        elif stripped.startswith("## "):
            html_parts.append(f'<h3 style="color:#1e3a8a;margin-top:20px;margin-bottom:8px;">{apply_five_color_html(html.escape(stripped[3:]))}</h3>')
        elif stripped.startswith("### "):
            html_parts.append(f'<h4 style="color:#7e22ce;margin-top:14px;margin-bottom:6px;">{apply_five_color_html(html.escape(stripped[4:]))}</h4>')
        elif stripped.startswith("> "):
            html_parts.append(f'<blockquote style="border-left:4px solid #7e22ce;background:#faf5ff;padding:10px 14px;margin:8px 0;color:#1f2937;">{apply_five_color_html(html.escape(stripped[2:]))}</blockquote>')
        elif stripped.startswith("- ") or stripped.startswith("* "):
            html_parts.append(f'<div style="margin:5px 0 5px 12px;color:#1f2937;">• {apply_five_color_html(html.escape(stripped[2:]))}</div>')
        elif stripped == "":
            html_parts.append('<div style="height:6px;"></div>')
        else:
            html_parts.append(f'<p style="margin:6px 0;color:#1f2937;">{apply_five_color_html(html.escape(stripped))}</p>')

    if in_table:
        _flush_table()
    html_parts.append("</body></html>")
    return "\n".join(html_parts)

def save_local_artifacts(report_text, payload, email_sent=False, docs_written=False):
    os.makedirs(REPORT_DIR, exist_ok=True)
    ts = NOW_DT.strftime("%Y%m%d_%H%M")
    md_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.md")
    json_path = os.path.join(REPORT_DIR, f"berkshire_ledger_{ts}.json")
    html_path = os.path.join(REPORT_DIR, f"berkshire_audit_{ts}.html")
    state_path = os.path.join(REPORT_DIR, "latest_state.json")

    html_text = markdown_to_email_html(report_text)
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(report_text)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, ensure_ascii=False, indent=2)
    with open(html_path, "w", encoding="utf-8") as f:
        f.write(html_text)

    state_obj = {
        "run_id": GITHUB_RUN_ID,
        "timestamp_kst": NOW_KST,
        "dry_run": DRY_RUN,
        "data_validated": True,
        "report_saved": True,
        "email_sent": bool(email_sent),
        "docs_written": bool(docs_written),
        "rank_state_updated": not DRY_RUN,
        "artifacts": {
            "markdown": md_path,
            "ledger": json_path,
            "html": html_path,
        },
    }
    with open(state_path, "w", encoding="utf-8") as f:
        json.dump(state_obj, f, ensure_ascii=False, indent=2)

    print(f"✅ [아티팩트·상태파일 저장 완료] {state_path} | {json.dumps(state_obj, ensure_ascii=False)}", flush=True)
    return state_obj

def update_google_doc(doc_id, text):
    if DRY_RUN or not doc_id or not GCP_SA_JSON:
        return False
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
        print("✅ [Google Docs 동기화 완료]", flush=True)
        return True
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 건너뜀]: {e}", flush=True)
        return False

def send_naver_email(subject, body_text):
    if DRY_RUN:
        print("ℹ️ DRY_RUN=true 설정으로 이메일 발송을 건너뜁니다.", flush=True)
        return False
    if not NAVER_APP_PASS:
        raise RuntimeError("DRY_RUN=false 상태이나 NAVER_APP_PASS 시크릿이 설정되지 않았습니다.")
    try:
        msg = MIMEMultipart("alternative")
        msg["Subject"] = subject
        msg["From"] = NAVER_EMAIL
        msg["To"] = RECEIVER_EMAIL
        msg.attach(MIMEText(body_text, "plain", "utf-8"))
        msg.attach(MIMEText(markdown_to_email_html(body_text), "html", "utf-8"))
        with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
            server.login(NAVER_EMAIL, NAVER_APP_PASS)
            server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
        print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}", flush=True)
        return True
    except Exception as e:
        raise RuntimeError(f"네이버 메일 발송 실패: {e}") from e

# ==============================================================================
# 9. 메인 실행 파이프라인 및 무음 종료 방지 엔트리포인트
# ==============================================================================
def main(dry_run=None):
    global DRY_RUN
    if dry_run is not None:
        DRY_RUN = bool(dry_run)

    t0 = time.time()
    print(f"🚀 [BOOT] AI Berkshire v9.7 무결성 완결판 시작 (run_id={GITHUB_RUN_ID}, dry_run={DRY_RUN}, time={NOW_KST})", flush=True)
    if not DART_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY를 먼저 등록하세요.")

    print("⏳ [1/5] FRED 7대 거시지표 및 코어·관찰 8종목 정밀 감사 수집 중...", flush=True)
    code_to_corp = get_corp_map()
    macro_data = collect_macro_dashboard()
    core_watch = collect_core_and_watch(code_to_corp)

    print("⏳ [2/5] 글로벌 10개 권역 ETF 및 BI 2027 선정 50개 전 종목(선별 Top7 우선) 수집 중...", flush=True)
    region_etfs = collect_region_etfs()
    bi_2027_50 = collect_bi_2027_all50()

    watchlist, schema_ver = load_dividend_watchlist()
    print(f"⏳ [3/5] 배당성장 유니버스 v{schema_ver} ({len(watchlist)}개 정규화 티커 전수) 30점 만점 채점 중...", flush=True)
    div_all, pref_all, total_tickers, total_groups = build_dividend_and_pref_analysis(watchlist, code_to_corp)

    print("⏳ [4/5] 미편입 한·미 신규 특이공시 레이더 스캔 중...", flush=True)
    excluded_kr = set(CORE_WATCH_UNIVERSE.keys()) | {
        it["ticker"] for it in watchlist if it["market"] == "KR"
    } | {
        it.get("parent_ticker", "") for it in watchlist if it["market"] == "KR"
    } | {"329180"}
    excluded_us = {it["ticker"].upper() for it in watchlist if it["market"] != "KR"} | {
        etf["ticker"].upper() for etf in REGION_ETFS
    } | {b["ticker"].upper() for b in bi_2027_50 if b["country"] == "US"}
    kr_radar = scan_kr_new_radar(excluded_kr, code_to_corp)
    us_radar = scan_us_new_radar(excluded_us)

    payload = {
        "timestamp_kst": NOW_KST,
        "macro": macro_data,
        "core_and_watch_8": core_watch,
        "region_etfs_10": region_etfs,
        "bi_2027_50": bi_2027_50,
        "dividend_universe_meta": {
            "schema_version": schema_ver,
            "total_tickers": total_tickers,
            "total_groups": total_groups,
        },
        "dividend_all": div_all,
        "preferred_all": pref_all,
        "new_radar": {"kr": kr_radar, "us": us_radar},
    }

    print("🧠 [5/5] 4대 구루 합의 평결 · 김이사 행정 명령 생성 및 리포트 발송 중...", flush=True)
    guru_data = generate_guru_synthesis(payload)
    final_report = build_reports(payload, guru_data)

    docs_written = update_google_doc(GOOGLE_DOC_ID, final_report)
    email_sent = send_naver_email(
        f"[AI 버크셔 감사 v9.7] {NOW_DT.strftime('%Y-%m-%d %H:%M')} BI50·배당전수({len(div_all)}종목)·거시·공시 브리핑",
        final_report,
    )
    state_obj = save_local_artifacts(final_report, payload, email_sent=email_sent, docs_written=docs_written)
    print(f"✅ 전체 파이프라인 완료! (총 소요시간: {time.time() - t0:.1f}초)", flush=True)
    return state_obj

def _parse_bool_env(name: str, default: bool = False) -> bool:
    val = os.getenv(name)
    if val is None or val.strip() == "":
        return default
    return val.strip().lower() in ("1", "true", "yes", "y", "on")

def _entrypoint() -> None:
    dry_run_flag = _parse_bool_env("DRY_RUN", default=False)
    expected_run_id = os.getenv("GITHUB_RUN_ID", "").strip()
    sig = inspect.signature(main)
    if "dry_run" in sig.parameters:
        main(dry_run=dry_run_flag)
    else:
        main()

    state_path = os.path.join(REPORT_DIR, "latest_state.json")
    if not os.path.exists(state_path):
        print("❌ [ERROR] reports/latest_state.json이 생성되지 않았습니다.", flush=True)
        sys.exit(1)

    with open(state_path, "r", encoding="utf-8") as f:
        state = json.load(f)

    if expected_run_id and str(state.get("run_id", "")) != expected_run_id:
        print(f"❌ [ERROR] 상태 파일이 이번 실행({expected_run_id})에서 갱신되지 않았습니다: {state}", flush=True)
        sys.exit(1)

    if not dry_run_flag and not state.get("email_sent", False):
        print(f"❌ [ERROR] DRY_RUN=false 모드였으나 메일이 발송되지 않았습니다: {state}", flush=True)
        sys.exit(1)

if __name__ == "__main__":
    _entrypoint()
