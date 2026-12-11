#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AI Berkshire Bot (v8.0 — Evidence-First, Zero-Hallucination & Strict Data Contract)
- Common Data Contract: OBSERVED / STALE / UNAVAILABLE + COMPLETE / PARTIAL / UNAVAILABLE
- DART & SEC Multi-Source Radar: Deduplication, Issuer/Submitter Separation, No Title-Only Catalyst Inflation
- Macro & Return Integrity: Official FRED with STALE/N/A (No Synthetic Proxies), Aligned Adj-Close Windows
- 30x8 Sector Matrix & Independent Daily/Weekly Country Picks
- Dividend Watchlist v2.0 Validation (COMMON_CORE vs PREF_SPREAD) & Holding Conflict Detection
- Deterministic 4-Guru Rule Evaluator, Spotlight Audit (주목/제외/검증 대기), Guarded AI Commentary, DRY_RUN & Idempotent Delivery
"""

import argparse
import csv
import hashlib
import io
import json
import logging
import math
import os
import re
import smtplib
import sqlite3
import subprocess
import sys
import time
import urllib.parse
import xml.etree.ElementTree as ET
import zipfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import pandas as pd
import requests
import yfinance as yf

# ==============================================================================
# 0. 실행 메타데이터 · 버전 · 상수 정의
# ==============================================================================
SCHEMA_VERSION = "8.0.0"
SCORE_VERSION = "v8.0-evidence-strict"
RETURN_VERSION = "v2.0-adjclose-aligned"

KST = timezone(timedelta(hours=9))
ET_TZ = timezone(timedelta(hours=-5))  # 표준시 기준 오프셋(일자 경계 보조)
UTC = timezone.utc

NOW_UTC = datetime.now(UTC)
NOW_KST = NOW_UTC.astimezone(KST)
TODAY_KST_STR = NOW_KST.strftime("%Y%m%d")
TODAY_ISO = NOW_KST.strftime("%Y-%m-%d")

REPORTS_DIR = Path("reports")
CACHE_DIR = Path("cache")
REPORTS_DIR.mkdir(parents=True, exist_ok=True)
CACHE_DIR.mkdir(parents=True, exist_ok=True)

SEC_USER_AGENT = os.getenv("SEC_USER_AGENT", "AIBerkshireResearchBot/8.0 (contact: pakjuny@naver.com)")
DART_API_BASE = "https://opendart.fss.or.kr/api"
FRED_CSV_BASE = "https://fred.stlouisfed.org/graph/fredgraph.csv?id="

# ==============================================================================
# 1. 마스터 유니버스 및 기준 설정
# ==============================================================================
CORE_WATCH_UNIVERSE: Dict[str, Dict[str, Any]] = {
    "016590": {
        "name": "신대양제지",
        "yf_ticker": "016590.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "CORE",
        "actual_held": True,
        "account_scope": "ISA/일반",
        "reference_weight_pct": 28.8,
        "target_band": "25~29%",
        "track": "저PBR자산+소각잠재",
    },
    "111710": {
        "name": "남화산업",
        "yf_ticker": "111710.KQ",
        "market": "KR",
        "exchange": "KOSDAQ",
        "currency": "KRW",
        "strategy_role": "CORE",
        "actual_held": True,
        "account_scope": "ISA/일반",
        "reference_weight_pct": 29.7,
        "target_band": "24~30%",
        "track": "고배당+무차입순현금",
    },
    "028100": {
        "name": "동아지질",
        "yf_ticker": "028100.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "CORE",
        "actual_held": True,
        "account_scope": "ISA/일반",
        "reference_weight_pct": 23.7,
        "target_band": "21~24%",
        "track": "PEF회수+자사주소각",
    },
    "007700": {
        "name": "F&F홀딩스",
        "yf_ticker": "007700.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "CORE",
        "actual_held": True,
        "account_scope": "ISA/일반",
        "reference_weight_pct": 17.8,
        "target_band": "18~20%",
        "track": "주주환원60%+저평가",
    },
    "078000": {
        "name": "텔코웨어",
        "yf_ticker": "078000.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "WATCH",
        "actual_held": False,
        "account_scope": "관찰",
        "reference_weight_pct": 0.0,
        "target_band": "0~5%",
        "track": "배당성장+자사주상폐",
    },
    "036560": {
        "name": "KZ정밀",
        "yf_ticker": "036560.KQ",
        "market": "KR",
        "exchange": "KOSDAQ",
        "currency": "KRW",
        "strategy_role": "WATCH",
        "actual_held": False,
        "account_scope": "관찰",
        "reference_weight_pct": 0.0,
        "target_band": "0~5%",
        "track": "고배당8%+배당성향40%",
    },
    "015360": {
        "name": "INVENI",
        "yf_ticker": "015360.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "WATCH",
        "actual_held": False,
        "account_scope": "관찰",
        "reference_weight_pct": 0.0,
        "target_band": "0~5%",
        "track": "고배당8%+지배구조개선",
    },
    "036530": {
        "name": "SNT홀딩스",
        "yf_ticker": "036530.KS",
        "market": "KR",
        "exchange": "KOSPI",
        "currency": "KRW",
        "strategy_role": "WATCH",
        "actual_held": False,
        "account_scope": "관찰",
        "reference_weight_pct": 0.0,
        "target_band": "0~5%",
        "track": "배당성장+자사주신탁",
    },
}

REGION_ETFS: List[Dict[str, str]] = [
    {"region": "한국 (KR)", "market": "KR", "ticker": "EWY", "name": "iShares MSCI South Korea"},
    {"region": "미국 (US)", "market": "US", "ticker": "SPY", "name": "SPDR S&P 500"},
    {"region": "일본 (JP)", "market": "JP", "ticker": "EWJ", "name": "iShares MSCI Japan"},
    {"region": "중국 본토 (CN)", "market": "CN", "ticker": "MCHI", "name": "iShares MSCI China"},
    {"region": "대만 (TW)", "market": "TW", "ticker": "EWT", "name": "iShares MSCI Taiwan"},
    {"region": "홍콩 (HK)", "market": "HK", "ticker": "EWH", "name": "iShares MSCI Hong Kong"},
    {"region": "신흥-베트남 (VN)", "market": "VN", "ticker": "VNM", "name": "VanEck Vietnam"},
    {"region": "신흥-인도 (IN)", "market": "IN", "ticker": "INDA", "name": "iShares MSCI India"},
    {"region": "신흥-남미 (LATAM)", "market": "LATAM", "ticker": "ILF", "name": "iShares Latin America 40"},
    {"region": "신흥-동남아 (ASEAN)", "market": "ASEAN", "ticker": "ASEA", "name": "Global X FTSE Southeast Asia"},
]

MARKET_BENCHMARK_MAP: Dict[str, str] = {
    "KR": "EWY",
    "US": "SPY",
    "JP": "EWJ",
    "CN": "MCHI",
    "TW": "EWT",
    "HK": "EWH",
    "VN": "VNM",
    "IN": "INDA",
}

FRED_SERIES_CONFIG: List[Dict[str, Any]] = [
    {"id": "BAMLH0A0HYM2", "name": "미 하이일드 스프레드(%)", "max_stale_days": 5},
    {"id": "BAMLH0A0HYM2EY", "name": "미 하이일드 실효수익률(%)", "max_stale_days": 5},
    {"id": "VIXCLS", "name": "CBOE VIX 지수", "max_stale_days": 5},
    {"id": "T10Y2Y", "name": "미 장단기 금리차(10Y-2Y, %p)", "max_stale_days": 5},
    {"id": "DGS10", "name": "미 국채 10년 명목금리(%)", "max_stale_days": 5},
    {"id": "DFII10", "name": "미 국채 10년 실질금리(TIPS, %)", "max_stale_days": 5},
    {"id": "NFCI", "name": "시카고 연은 금융상황지수(NFCI)", "max_stale_days": 14},
]

# 30개 업종 x 8개 시장 매트릭스 (DIRECT / PROXY / UNAVAILABLE 명시)
# 적절한 대표주가 없는 셀은 무관한 기업으로 채우지 않고 UNAVAILABLE로 남김
SECTOR_30_MATRIX: Dict[str, Dict[str, Optional[Dict[str, str]]]] = {
    "01. 반도체/파운드리": {
        "KR": {"ticker": "005930.KS", "name": "삼성전자", "coverage": "DIRECT"},
        "US": {"ticker": "NVDA", "name": "NVIDIA", "coverage": "DIRECT"},
        "JP": {"ticker": "8035.T", "name": "도쿄일렉트론", "coverage": "DIRECT"},
        "CN": {"ticker": "688981.SS", "name": "SMIC", "coverage": "DIRECT"},
        "TW": {"ticker": "2330.TW", "name": "TSMC", "coverage": "DIRECT"},
        "HK": {"ticker": "1347.HK", "name": "화홍반도체", "coverage": "DIRECT"},
        "VN": None,
        "IN": None,
    },
    "02. 메모리/반도체장비": {
        "KR": {"ticker": "000660.KS", "name": "SK하이닉스", "coverage": "DIRECT"},
        "US": {"ticker": "AMAT", "name": "Applied Materials", "coverage": "DIRECT"},
        "JP": {"ticker": "6857.T", "name": "어드밴테스트", "coverage": "DIRECT"},
        "CN": {"ticker": "002371.SZ", "name": "NAURA", "coverage": "DIRECT"},
        "TW": {"ticker": "2454.TW", "name": "미디어텍", "coverage": "PROXY", "proxy_reason": "팹리스 대표주로 대체"},
        "HK": None,
        "VN": None,
        "IN": None,
    },
    "03. AI서버/전자제조(EMS)": {
        "KR": {"ticker": "066570.KS", "name": "LG전자", "coverage": "PROXY", "proxy_reason": "가전·전장·서버 복합"},
        "US": {"ticker": "DELL", "name": "Dell Technologies", "coverage": "DIRECT"},
        "JP": {"ticker": "6702.T", "name": "후지쯔", "coverage": "DIRECT"},
        "CN": {"ticker": "601138.SS", "name": "폭스콘산업인터넷", "coverage": "DIRECT"},
        "TW": {"ticker": "2317.TW", "name": "훙하이정밀", "coverage": "DIRECT"},
        "HK": {"ticker": "0992.HK", "name": "레노버", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "DIXON.NS", "name": "Dixon Technologies", "coverage": "DIRECT"},
    },
    "04. 빅테크/인터넷플랫폼": {
        "KR": {"ticker": "035420.KS", "name": "NAVER", "coverage": "DIRECT"},
        "US": {"ticker": "GOOGL", "name": "Alphabet", "coverage": "DIRECT"},
        "JP": {"ticker": "4689.T", "name": "LY Corp", "coverage": "DIRECT"},
        "CN": {"ticker": "0700.HK", "name": "텐센트(HK상장)", "coverage": "PROXY", "proxy_reason": "본토 대형 플랫폼 홍콩 상장주"},
        "TW": None,
        "HK": {"ticker": "0700.HK", "name": "텐센트", "coverage": "DIRECT", "canonical_id": "TENCENT"},
        "VN": {"ticker": "FPT.VN", "name": "FPT Corp", "coverage": "PROXY", "proxy_reason": "IT서비스·디지털 대표"},
        "IN": {"ticker": "NAUKRI.NS", "name": "Info Edge", "coverage": "DIRECT"},
    },
    "05. IT서비스/소프트웨어": {
        "KR": {"ticker": "018260.KS", "name": "삼성에스디에스", "coverage": "DIRECT"},
        "US": {"ticker": "MSFT", "name": "Microsoft", "coverage": "DIRECT"},
        "JP": {"ticker": "9613.T", "name": "NTT데이터", "coverage": "DIRECT"},
        "CN": {"ticker": "002230.SZ", "name": "아이플라이텍", "coverage": "DIRECT"},
        "TW": None,
        "HK": {"ticker": "0268.HK", "name": "킹디인터내셔널", "coverage": "DIRECT"},
        "VN": {"ticker": "ELC.VN", "name": "ELCOM", "coverage": "DIRECT"},
        "IN": {"ticker": "TCS.NS", "name": "Tata Consultancy", "coverage": "DIRECT"},
    },
    "06. 통신서비스": {
        "KR": {"ticker": "017670.KS", "name": "SK텔레콤", "coverage": "DIRECT"},
        "US": {"ticker": "VZ", "name": "Verizon", "coverage": "DIRECT"},
        "JP": {"ticker": "9432.T", "name": "NTT", "coverage": "DIRECT"},
        "CN": {"ticker": "600941.SS", "name": "차이나모바일(A)", "coverage": "DIRECT"},
        "TW": {"ticker": "2412.TW", "name": "중화전신", "coverage": "DIRECT"},
        "HK": {"ticker": "0762.HK", "name": "China Unicom", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "BHARTIARTL.NS", "name": "Bharti Airtel", "coverage": "DIRECT"},
    },
    "07. 완성차/전기차": {
        "KR": {"ticker": "005380.KS", "name": "현대차", "coverage": "DIRECT"},
        "US": {"ticker": "TSLA", "name": "Tesla", "coverage": "DIRECT"},
        "JP": {"ticker": "7203.T", "name": "도요타", "coverage": "DIRECT"},
        "CN": {"ticker": "002594.SZ", "name": "BYD", "coverage": "DIRECT"},
        "TW": {"ticker": "2207.TW", "name": "화태자동차(Hotai)", "coverage": "DIRECT"},
        "HK": {"ticker": "1810.HK", "name": "샤오미(스마트EV)", "coverage": "PROXY", "proxy_reason": "스마트폰·EV 복합"},
        "VN": None,
        "IN": {"ticker": "MARUTI.NS", "name": "Maruti Suzuki", "coverage": "DIRECT"},
    },
    "08. 자동차부품/타이어": {
        "KR": {"ticker": "012330.KS", "name": "현대모비스", "coverage": "DIRECT"},
        "US": {"ticker": "APTV", "name": "Aptiv", "coverage": "DIRECT"},
        "JP": {"ticker": "6902.T", "name": "덴소", "coverage": "DIRECT"},
        "CN": {"ticker": "600660.SS", "name": "푸야오글라스", "coverage": "DIRECT"},
        "TW": {"ticker": "1319.TW", "name": "동양실업", "coverage": "DIRECT"},
        "HK": {"ticker": "0425.HK", "name": "민스그룹", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "MOTHERSON.NS", "name": "Samvardhana Motherson", "coverage": "DIRECT"},
    },
    "09. 이차전지/배터리소재": {
        "KR": {"ticker": "373220.KS", "name": "LG에너지솔루션", "coverage": "DIRECT"},
        "US": {"ticker": "ALB", "name": "Albemarle", "coverage": "PROXY", "proxy_reason": "리튬 소재 대표주"},
        "JP": {"ticker": "6752.T", "name": "파나소닉홀딩스", "coverage": "DIRECT"},
        "CN": {"ticker": "300750.SZ", "name": "CATL", "coverage": "DIRECT"},
        "TW": None,
        "HK": {"ticker": "1772.HK", "name": "간펑리튬", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "EXIDEIND.NS", "name": "Exide Industries", "coverage": "DIRECT"},
    },
    "10. 조선/해양플랜트": {
        "KR": {"ticker": "329180.KS", "name": "HD현대중공업", "coverage": "DIRECT"},
        "US": {"ticker": "HII", "name": "Huntington Ingalls", "coverage": "DIRECT"},
        "JP": {"ticker": "7011.T", "name": "미쓰비시중공업", "coverage": "PROXY", "proxy_reason": "방산·중공업·조선 복합"},
        "CN": {"ticker": "600150.SS", "name": "중국선박공업", "coverage": "DIRECT"},
        "TW": {"ticker": "2208.TW", "name": "대만국제조선(CSBC)", "coverage": "DIRECT"},
        "HK": {"ticker": "0317.HK", "name": "CSSC오프쇼어", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "MAZDOCK.NS", "name": "Mazagon Dock", "coverage": "DIRECT"},
    },
    "11. 방산/항공우주": {
        "KR": {"ticker": "012450.KS", "name": "한화에어로스페이스", "coverage": "DIRECT"},
        "US": {"ticker": "LMT", "name": "Lockheed Martin", "coverage": "DIRECT"},
        "JP": {"ticker": "7012.T", "name": "가와사키중공업", "coverage": "DIRECT"},
        "CN": {"ticker": "600893.SS", "name": "항발동력", "coverage": "DIRECT"},
        "TW": {"ticker": "2634.TW", "name": "한상항공(AIDC)", "coverage": "DIRECT"},
        "HK": {"ticker": "2357.HK", "name": "중항과공", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "HAL.NS", "name": "Hindustan Aeronautics", "coverage": "DIRECT"},
    },
    "12. 전력기기/변압기": {
        "KR": {"ticker": "267260.KS", "name": "HD현대일렉트릭", "coverage": "DIRECT"},
        "US": {"ticker": "ETN", "name": "Eaton", "coverage": "DIRECT"},
        "JP": {"ticker": "6501.T", "name": "히타치", "coverage": "DIRECT"},
        "CN": {"ticker": "600089.SS", "name": "TBEA", "coverage": "DIRECT"},
        "TW": {"ticker": "1519.TW", "name": "포춘일렉트릭", "coverage": "DIRECT"},
        "HK": {"ticker": "2727.HK", "name": "상하이전기", "coverage": "DIRECT"},
        "VN": {"ticker": "PC1.VN", "name": "PC1 Group", "coverage": "DIRECT"},
        "IN": {"ticker": "ABB.NS", "name": "ABB India", "coverage": "DIRECT"},
    },
    "13. 건설기계/산업장비": {
        "KR": {"ticker": "241560.KS", "name": "두산밥캣", "coverage": "DIRECT"},
        "US": {"ticker": "CAT", "name": "Caterpillar", "coverage": "DIRECT"},
        "JP": {"ticker": "6301.T", "name": "고마쓰", "coverage": "DIRECT"},
        "CN": {"ticker": "600031.SS", "name": "삼일중공업", "coverage": "DIRECT"},
        "TW": {"ticker": "2049.TW", "name": "하이윈(HIWIN)", "coverage": "DIRECT"},
        "HK": {"ticker": "3339.HK", "name": "롱킹홀딩스", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "LT.NS", "name": "Larsen & Toubro", "coverage": "DIRECT"},
    },
    "14. 해운/물류": {
        "KR": {"ticker": "011200.KS", "name": "HMM", "coverage": "DIRECT"},
        "US": {"ticker": "UPS", "name": "UPS", "coverage": "DIRECT"},
        "JP": {"ticker": "9101.T", "name": "일본우선(NYK)", "coverage": "DIRECT"},
        "CN": {"ticker": "601919.SS", "name": "코스코해운(A)", "coverage": "DIRECT"},
        "TW": {"ticker": "2603.TW", "name": "에버그린해운", "coverage": "DIRECT"},
        "HK": {"ticker": "1919.HK", "name": "COSCO Shipping(H)", "coverage": "DIRECT"},
        "VN": {"ticker": "HAH.VN", "name": "Hai An Transport", "coverage": "DIRECT"},
        "IN": {"ticker": "CONCOR.NS", "name": "Container Corp of India", "coverage": "DIRECT"},
    },
    "15. 항공/여객운송": {
        "KR": {"ticker": "003490.KS", "name": "대한항공", "coverage": "DIRECT"},
        "US": {"ticker": "DAL", "name": "Delta Air Lines", "coverage": "DIRECT"},
        "JP": {"ticker": "9202.T", "name": "ANA홀딩스", "coverage": "DIRECT"},
        "CN": {"ticker": "601111.SS", "name": "중국국제항공", "coverage": "DIRECT"},
        "TW": {"ticker": "2618.TW", "name": "에바항공", "coverage": "DIRECT"},
        "HK": {"ticker": "0293.HK", "name": "캐세이퍼시픽", "coverage": "DIRECT"},
        "VN": {"ticker": "VJC.VN", "name": "VietJet Aviation", "coverage": "DIRECT"},
        "IN": {"ticker": "INDIGO.NS", "name": "InterGlobe Aviation", "coverage": "DIRECT"},
    },
    "16. 철강/비철금속": {
        "KR": {"ticker": "005490.KS", "name": "POSCO홀딩스", "coverage": "DIRECT"},
        "US": {"ticker": "NUE", "name": "Nucor", "coverage": "DIRECT"},
        "JP": {"ticker": "5401.T", "name": "일본제철", "coverage": "DIRECT"},
        "CN": {"ticker": "600019.SS", "name": "바오산철강", "coverage": "DIRECT"},
        "TW": {"ticker": "2002.TW", "name": "중국강철(CSC)", "coverage": "DIRECT"},
        "HK": {"ticker": "2899.HK", "name": "쯔진광업", "coverage": "DIRECT"},
        "VN": {"ticker": "HPG.VN", "name": "Hoa Phat Group", "coverage": "DIRECT"},
        "IN": {"ticker": "TATASTEEL.NS", "name": "Tata Steel", "coverage": "DIRECT"},
    },
    "17. 석유화학/정밀화학": {
        "KR": {"ticker": "051910.KS", "name": "LG화학", "coverage": "DIRECT"},
        "US": {"ticker": "LIN", "name": "Linde", "coverage": "DIRECT"},
        "JP": {"ticker": "4063.T", "name": "신에쓰화학", "coverage": "DIRECT"},
        "CN": {"ticker": "600309.SS", "name": "완화화학", "coverage": "DIRECT"},
        "TW": {"ticker": "1301.TW", "name": "포모사플라스틱", "coverage": "DIRECT"},
        "HK": None,
        "VN": {"ticker": "DGC.VN", "name": "Duc Giang Chemicals", "coverage": "DIRECT"},
        "IN": {"ticker": "PIDILITIND.NS", "name": "Pidilite Industries", "coverage": "DIRECT"},
    },
    "18. 정유/에너지": {
        "KR": {"ticker": "010950.KS", "name": "S-Oil", "coverage": "DIRECT"},
        "US": {"ticker": "XOM", "name": "Exxon Mobil", "coverage": "DIRECT"},
        "JP": {"ticker": "5020.T", "name": "ENEOS홀딩스", "coverage": "DIRECT"},
        "CN": {"ticker": "601857.SS", "name": "페트로차이나(A)", "coverage": "DIRECT"},
        "TW": {"ticker": "6505.TW", "name": "포모사석화", "coverage": "DIRECT"},
        "HK": {"ticker": "0857.HK", "name": "PetroChina(H)", "coverage": "DIRECT"},
        "VN": {"ticker": "GAS.VN", "name": "PetroVietnam Gas", "coverage": "DIRECT"},
        "IN": {"ticker": "RELIANCE.NS", "name": "Reliance Industries", "coverage": "DIRECT"},
    },
    "19. 전력/가스유틸리티": {
        "KR": {"ticker": "015760.KS", "name": "한국전력", "coverage": "DIRECT"},
        "US": {"ticker": "NEE", "name": "NextEra Energy", "coverage": "DIRECT"},
        "JP": {"ticker": "9501.T", "name": "도쿄전력", "coverage": "DIRECT"},
        "CN": {"ticker": "600900.SS", "name": "창장전력", "coverage": "DIRECT"},
        "TW": None,
        "HK": {"ticker": "0002.HK", "name": "CLP Holdings", "coverage": "DIRECT"},
        "VN": {"ticker": "REE.VN", "name": "REE Corp", "coverage": "DIRECT"},
        "IN": {"ticker": "NTPC.NS", "name": "NTPC", "coverage": "DIRECT"},
    },
    "20. 건설/엔지니어링": {
        "KR": {"ticker": "000720.KS", "name": "현대건설", "coverage": "DIRECT"},
        "US": {"ticker": "PWR", "name": "Quanta Services", "coverage": "DIRECT"},
        "JP": {"ticker": "1801.T", "name": "다이세이건설", "coverage": "DIRECT"},
        "CN": {"ticker": "601668.SS", "name": "중국건축", "coverage": "DIRECT"},
        "TW": {"ticker": "2542.TW", "name": "흥부발건설", "coverage": "DIRECT"},
        "HK": {"ticker": "0688.HK", "name": "중국해외발전", "coverage": "DIRECT"},
        "VN": {"ticker": "CTD.VN", "name": "Coteccons", "coverage": "DIRECT"},
        "IN": {"ticker": "DLF.NS", "name": "DLF", "coverage": "DIRECT"},
    },
    "21. 은행": {
        "KR": {"ticker": "105560.KS", "name": "KB금융", "coverage": "DIRECT"},
        "US": {"ticker": "JPM", "name": "JPMorgan Chase", "coverage": "DIRECT"},
        "JP": {"ticker": "8306.T", "name": "미쓰비시UFJ", "coverage": "DIRECT"},
        "CN": {"ticker": "601398.SS", "name": "공상은행(A)", "coverage": "DIRECT"},
        "TW": {"ticker": "2881.TW", "name": "푸본금융", "coverage": "DIRECT"},
        "HK": {"ticker": "3988.HK", "name": "Bank of China(H)", "coverage": "DIRECT"},
        "VN": {"ticker": "VCB.VN", "name": "Vietcombank", "coverage": "DIRECT"},
        "IN": {"ticker": "HDFCBANK.NS", "name": "HDFC Bank", "coverage": "DIRECT"},
    },
    "22. 보험": {
        "KR": {"ticker": "000810.KS", "name": "삼성화재", "coverage": "DIRECT"},
        "US": {"ticker": "BRK-B", "name": "Berkshire Hathaway", "coverage": "DIRECT"},
        "JP": {"ticker": "8766.T", "name": "도쿄해상홀딩스", "coverage": "DIRECT"},
        "CN": {"ticker": "601318.SS", "name": "평안보험(A)", "coverage": "DIRECT"},
        "TW": {"ticker": "2882.TW", "name": "캐세이금융", "coverage": "DIRECT"},
        "HK": {"ticker": "1299.HK", "name": "AIA Group", "coverage": "DIRECT"},
        "VN": {"ticker": "BVH.VN", "name": "Bao Viet Holdings", "coverage": "DIRECT"},
        "IN": {"ticker": "SBILIFE.NS", "name": "SBI Life Insurance", "coverage": "DIRECT"},
    },
    "23. 증권/자산운용": {
        "KR": {"ticker": "006800.KS", "name": "미래에셋증권", "coverage": "DIRECT"},
        "US": {"ticker": "GS", "name": "Goldman Sachs", "coverage": "DIRECT"},
        "JP": {"ticker": "8604.T", "name": "노무라홀딩스", "coverage": "DIRECT"},
        "CN": {"ticker": "600030.SS", "name": "중신증권", "coverage": "DIRECT"},
        "TW": {"ticker": "2883.TW", "name": "KGI금융(개발금)", "coverage": "DIRECT"},
        "HK": {"ticker": "0388.HK", "name": "홍콩거래소(HKEX)", "coverage": "DIRECT"},
        "VN": {"ticker": "SSI.VN", "name": "SSI Securities", "coverage": "DIRECT"},
        "IN": {"ticker": "HDFCAMC.NS", "name": "HDFC AMC", "coverage": "DIRECT"},
    },
    "24. 제약/바이오": {
        "KR": {"ticker": "207940.KS", "name": "삼성바이오로직스", "coverage": "DIRECT"},
        "US": {"ticker": "LLY", "name": "Eli Lilly", "coverage": "DIRECT"},
        "JP": {"ticker": "4502.T", "name": "다케다제약", "coverage": "DIRECT"},
        "CN": {"ticker": "600276.SS", "name": "항서의약", "coverage": "DIRECT"},
        "TW": {"ticker": "4743.TWO", "name": "온코넥스(Oneness)", "coverage": "DIRECT"},
        "HK": {"ticker": "2269.HK", "name": "우시바이오로직스", "coverage": "DIRECT"},
        "VN": {"ticker": "DHG.VN", "name": "DHG Pharma", "coverage": "DIRECT"},
        "IN": {"ticker": "SUNPHARMA.NS", "name": "Sun Pharma", "coverage": "DIRECT"},
    },
    "25. 의료기기/헬스케어": {
        "KR": {"ticker": "000100.KS", "name": "유한양행", "coverage": "PROXY", "proxy_reason": "전통제약·라이선스 대표"},
        "US": {"ticker": "ISRG", "name": "Intuitive Surgical", "coverage": "DIRECT"},
        "JP": {"ticker": "7733.T", "name": "올림푸스", "coverage": "DIRECT"},
        "CN": {"ticker": "300760.SZ", "name": "마인드레이", "coverage": "DIRECT"},
        "TW": {"ticker": "1795.TW", "name": "로터스제약", "coverage": "DIRECT"},
        "HK": {"ticker": "1066.HK", "name": "위고그룹", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "APOLLOHOSP.NS", "name": "Apollo Hospitals", "coverage": "DIRECT"},
    },
    "26. 음식료/필수소비": {
        "KR": {"ticker": "097950.KS", "name": "CJ제일제당", "coverage": "DIRECT"},
        "US": {"ticker": "PG", "name": "Procter & Gamble", "coverage": "DIRECT"},
        "JP": {"ticker": "2502.T", "name": "아사히그룹", "coverage": "DIRECT"},
        "CN": {"ticker": "600519.SS", "name": "귀주모태주", "coverage": "DIRECT"},
        "TW": {"ticker": "1216.TW", "name": "통일기업", "coverage": "DIRECT"},
        "HK": {"ticker": "1044.HK", "name": "HengAn", "coverage": "DIRECT"},
        "VN": {"ticker": "VNM.VN", "name": "Vinamilk", "coverage": "DIRECT"},
        "IN": {"ticker": "HINDUNILVR.NS", "name": "Hindustan Unilever", "coverage": "DIRECT"},
    },
    "27. 유통/이커머스": {
        "KR": {"ticker": "139480.KS", "name": "이마트", "coverage": "DIRECT"},
        "US": {"ticker": "AMZN", "name": "Amazon", "coverage": "DIRECT"},
        "JP": {"ticker": "9983.T", "name": "패스트리테일링", "coverage": "DIRECT"},
        "CN": {"ticker": "002024.SZ", "name": "수닝닷컴", "coverage": "PROXY", "proxy_reason": "본토 오프라인·온라인 유통"},
        "TW": {"ticker": "2912.TW", "name": "통일초상(7-Eleven)", "coverage": "DIRECT"},
        "HK": {"ticker": "9988.HK", "name": "알리바바", "coverage": "DIRECT"},
        "VN": {"ticker": "MWG.VN", "name": "Mobile World", "coverage": "DIRECT"},
        "IN": {"ticker": "TRENT.NS", "name": "Trent", "coverage": "DIRECT"},
    },
    "28. 화장품/의류소비재": {
        "KR": {"ticker": "090430.KS", "name": "아모레퍼시픽", "coverage": "DIRECT"},
        "US": {"ticker": "NKE", "name": "Nike", "coverage": "DIRECT"},
        "JP": {"ticker": "4911.T", "name": "시세이도", "coverage": "DIRECT"},
        "CN": {"ticker": "603605.SS", "name": "프로야화장품", "coverage": "DIRECT"},
        "TW": {"ticker": "1476.TW", "name": "에클라텍스타일", "coverage": "DIRECT"},
        "HK": {"ticker": "2020.HK", "name": "안타스포츠", "coverage": "DIRECT"},
        "VN": {"ticker": "PNJ.VN", "name": "Phu Nhuan Jewelry", "coverage": "DIRECT"},
        "IN": {"ticker": "TITAN.NS", "name": "Titan Company", "coverage": "DIRECT"},
    },
    "29. 엔터/게임/미디어": {
        "KR": {"ticker": "352820.KS", "name": "하이브", "coverage": "DIRECT"},
        "US": {"ticker": "NFLX", "name": "Netflix", "coverage": "DIRECT"},
        "JP": {"ticker": "7974.T", "name": "닌텐도", "coverage": "DIRECT"},
        "CN": {"ticker": "002555.SZ", "name": "산치후위(37Games)", "coverage": "DIRECT"},
        "TW": None,
        "HK": {"ticker": "9999.HK", "name": "넷이즈", "coverage": "DIRECT"},
        "VN": None,
        "IN": {"ticker": "ZEEL.NS", "name": "Zee Entertainment", "coverage": "DIRECT"},
    },
    "30. 지주회사/복합기업": {
        "KR": {"ticker": "003550.KS", "name": "LG", "coverage": "DIRECT"},
        "US": {"ticker": "HON", "name": "Honeywell", "coverage": "DIRECT"},
        "JP": {"ticker": "8058.T", "name": "미쓰비시상사", "coverage": "DIRECT"},
        "CN": None,
        "TW": {"ticker": "1402.TW", "name": "원동신세기", "coverage": "DIRECT"},
        "HK": {"ticker": "0001.HK", "name": "CK Hutchison", "coverage": "DIRECT"},
        "VN": {"ticker": "VIC.VN", "name": "Vingroup", "coverage": "DIRECT"},
        "IN": {"ticker": "ADANIENT.NS", "name": "Adani Enterprises", "coverage": "DIRECT"},
    },
}

# ==============================================================================
# 2. 공통 유틸리티 및 데이터 계약 헬퍼
# ==============================================================================
def setup_logger(run_id: str) -> logging.Logger:
    log_path = REPORTS_DIR / f"run_{run_id}.log"
    logger = logging.getLogger("ai_berkshire_bot")
    logger.setLevel(logging.INFO)
    logger.handlers.clear()
    fmt = logging.Formatter("%(asctime)s [%(levelname)s] %(message)s")
    fh = logging.FileHandler(log_path, encoding="utf-8")
    fh.setFormatter(fmt)
    sh = logging.StreamHandler(sys.stdout)
    sh.setFormatter(fmt)
    logger.addHandler(fh)
    logger.addHandler(sh)
    return logger


def safe_round(val: Any, digits: int = 2) -> Optional[float]:
    if val is None:
        return None
    try:
        f = float(val)
        if math.isnan(f) or math.isinf(f):
            return None
        return round(f, digits)
    except Exception:
        return None


def fmt_num(val: Optional[float], suffix: str = "", digits: int = 2, signed: bool = False) -> str:
    if val is None:
        return "N/A"
    if signed:
        return f"{val:+.{digits}f}{suffix}"
    return f"{val:,.{digits}f}{suffix}"


def make_observation(
    value: Any,
    source: str,
    observed_at: Optional[str],
    fetched_at: str,
    status: str = "OBSERVED",
    reason_code: str = "OK",
    **extra: Any,
) -> Dict[str, Any]:
    """공통 데이터 계약: 없는 값(UNAVAILABLE)과 실제 0(OBSERVED)을 엄격히 분리."""
    if value is None and status == "OBSERVED":
        status = "UNAVAILABLE"
        if reason_code == "OK":
            reason_code = "MISSING_VALUE"
    payload: Dict[str, Any] = {
        "value": value,
        "source": source,
        "observed_at": observed_at,
        "fetched_at": fetched_at,
        "status": status,  # OBSERVED | STALE | UNAVAILABLE
        "reason_code": reason_code,
    }
    payload.update(extra)
    return payload


def get_git_commit_sha() -> str:
    env_sha = os.getenv("GITHUB_SHA", "").strip()
    if env_sha:
        return env_sha[:8]
    try:
        out = subprocess.check_output(["git", "rev-parse", "--short=8", "HEAD"], stderr=subprocess.DEVNULL)
        return out.decode("utf-8").strip()
    except Exception:
        return "local-uncommitted"


# ==============================================================================
# 3. 워치리스트 로드 · 무결성 대조 · 보유 상태 충돌 검증
# ==============================================================================
BUILTIN_FALLBACK_STOCKS: List[Dict[str, Any]] = [
    {
        "ticker": "016590",
        "yf_ticker": "016590.KS",
        "name": "신대양제지",
        "market": "KR",
        "exchange": "KOSPI",
        "sector": "제지",
        "benchmark_sector": "Materials_Energy_Utilities",
        "is_preferred": False,
        "parent_ticker": "016590",
        "parent_name": "신대양제지",
        "layer": "L1",
        "is_held": True,
        "track": "COMMON_CORE",
        "eval_profile": "KR_DIV_VALUE",
    },
    {
        "ticker": "005380",
        "yf_ticker": "005380.KS",
        "name": "현대차",
        "market": "KR",
        "exchange": "KOSPI",
        "sector": "자동차",
        "benchmark_sector": "Industrials_Logistics",
        "is_preferred": False,
        "parent_ticker": "005380",
        "parent_name": "현대차",
        "layer": "L3",
        "is_held": False,
        "track": "COMMON_CORE",
        "eval_profile": "KR_DIV_VALUE",
    },
    {
        "ticker": "005385",
        "yf_ticker": "005385.KS",
        "name": "현대차우",
        "market": "KR",
        "exchange": "KOSPI",
        "sector": "자동차",
        "benchmark_sector": "Industrials_Logistics",
        "is_preferred": True,
        "parent_ticker": "005380",
        "parent_name": "현대차",
        "layer": "L3",
        "is_held": False,
        "track": "PREF_SPREAD",
        "eval_profile": "PREF_SPREAD",
    },
    {
        "ticker": "VZ",
        "yf_ticker": "VZ",
        "name": "Verizon",
        "market": "US",
        "exchange": "NYSE",
        "sector": "통신",
        "benchmark_sector": "Tech_IT_Telecom",
        "is_preferred": False,
        "parent_ticker": "VZ",
        "parent_name": "Verizon",
        "layer": "L3",
        "is_held": False,
        "track": "COMMON_CORE",
        "eval_profile": "US_DIV_GROWTH",
    },
]


def load_and_validate_watchlist(filepath: str = "dividend_growth_watchlist.json") -> Dict[str, Any]:
    """
    워치리스트 정식 검증:
    - 파일 전체 SHA-256 해시, 스키마 버전, 실제 stocks 배열 기준 집계 대조
    - 빈 배열·파일 누락·헤더 불일치 시 BUILTIN_FALLBACK 표시 및 정식 랭킹 갱신 차단
    - 코어/관찰 마스터와 is_held 플래그 충돌 시 '보유 상태 확인 필요' 표기
    """
    if not os.path.exists(filepath):
        raw_bytes = json.dumps(BUILTIN_FALLBACK_STOCKS, ensure_ascii=False).encode("utf-8")
        return {
            "source_mode": "BUILTIN_FALLBACK",
            "filename": filepath,
            "watchlist_hash": hashlib.sha256(raw_bytes).hexdigest()[:16],
            "schema_version": "fallback",
            "header_valid": False,
            "validation_errors": ["FILE_NOT_FOUND"],
            "allow_rank_state_update": False,
            "stocks": BUILTIN_FALLBACK_STOCKS,
            "stats": {
                "total": len(BUILTIN_FALLBACK_STOCKS),
                "duplicates": 0,
                "common_core": sum(1 for s in BUILTIN_FALLBACK_STOCKS if s.get("track") == "COMMON_CORE"),
                "pref_spread": sum(1 for s in BUILTIN_FALLBACK_STOCKS if s.get("track") == "PREF_SPREAD"),
            },
            "holding_conflicts": [],
        }

    with open(filepath, "rb") as f:
        raw_bytes = f.read()
    file_hash = hashlib.sha256(raw_bytes).hexdigest()[:16]

    try:
        data = json.loads(raw_bytes.decode("utf-8"))
    except Exception as exc:
        return {
            "source_mode": "BUILTIN_FALLBACK",
            "filename": filepath,
            "watchlist_hash": file_hash,
            "schema_version": "invalid_json",
            "header_valid": False,
            "validation_errors": [f"JSON_PARSE_ERROR: {exc}"],
            "allow_rank_state_update": False,
            "stocks": BUILTIN_FALLBACK_STOCKS,
            "stats": {"total": len(BUILTIN_FALLBACK_STOCKS), "duplicates": 0, "common_core": 3, "pref_spread": 1},
            "holding_conflicts": [],
        }

    stocks = data.get("stocks") if isinstance(data, dict) else (data if isinstance(data, list) else [])
    if not stocks:
        return {
            "source_mode": "BUILTIN_FALLBACK",
            "filename": filepath,
            "watchlist_hash": file_hash,
            "schema_version": str(data.get("schema_version", "unknown")) if isinstance(data, dict) else "list",
            "header_valid": False,
            "validation_errors": ["EMPTY_STOCKS_ARRAY"],
            "allow_rank_state_update": False,
            "stocks": BUILTIN_FALLBACK_STOCKS,
            "stats": {"total": len(BUILTIN_FALLBACK_STOCKS), "duplicates": 0, "common_core": 3, "pref_spread": 1},
            "holding_conflicts": [],
        }

    seen_tickers = set()
    duplicates: List[str] = []
    deduped_stocks: List[Dict[str, Any]] = []
    for item in stocks:
        tkr = str(item.get("ticker", "")).strip()
        if not tkr:
            continue
        if tkr in seen_tickers:
            duplicates.append(tkr)
            continue
        seen_tickers.add(tkr)
        norm_item = dict(item)
        norm_item["ticker"] = tkr  # 선행 0 문자열 보존
        norm_item["parent_ticker"] = str(item.get("parent_ticker") or tkr).strip()
        norm_item["is_preferred"] = bool(item.get("is_preferred", False))
        norm_item["track"] = item.get("track") or ("PREF_SPREAD" if norm_item["is_preferred"] else "COMMON_CORE")
        deduped_stocks.append(norm_item)

    by_market: Dict[str, int] = {}
    by_track: Dict[str, int] = {}
    parent_groups = set()
    l2_overlap = 0
    for s in deduped_stocks:
        m = s.get("market", "UNKNOWN")
        by_market[m] = by_market.get(m, 0) + 1
        tr = s["track"]
        by_track[tr] = by_track.get(tr, 0) + 1
        parent_groups.add(s["parent_ticker"])
        if s.get("layer") == "L2" or s["ticker"] in CORE_WATCH_UNIVERSE:
            l2_overlap += 1

    errors: List[str] = []
    if duplicates:
        errors.append(f"DUPLICATE_TICKERS: {duplicates}")
    if isinstance(data, dict):
        hdr_total = data.get("total_tickers")
        if hdr_total is not None and int(hdr_total) != len(deduped_stocks):
            errors.append(f"HEADER_TOTAL_MISMATCH: header={hdr_total}, actual={len(deduped_stocks)}")
        hdr_market = data.get("counts_by_market")
        if isinstance(hdr_market, dict) and hdr_market != by_market:
            errors.append(f"HEADER_MARKET_MISMATCH: header={hdr_market}, actual={by_market}")
        hdr_track = data.get("counts_by_track")
        if isinstance(hdr_track, dict) and hdr_track != by_track:
            errors.append(f"HEADER_TRACK_MISMATCH: header={hdr_track}, actual={by_track}")

    # 보유 상태 충돌 검사
    holding_conflicts: List[Dict[str, Any]] = []
    for s in deduped_stocks:
        tkr = s["ticker"]
        if tkr in CORE_WATCH_UNIVERSE:
            master = CORE_WATCH_UNIVERSE[tkr]
            wl_held = bool(s.get("is_held", False))
            ms_held = bool(master["actual_held"])
            if wl_held != ms_held:
                holding_conflicts.append(
                    {
                        "ticker": tkr,
                        "name": master["name"],
                        "watchlist_is_held": wl_held,
                        "master_actual_held": ms_held,
                        "strategy_role": master["strategy_role"],
                        "status": "보유 상태 확인 필요",
                    }
                )

    header_valid = len(errors) == 0
    return {
        "source_mode": "OFFICIAL_JSON",
        "filename": filepath,
        "watchlist_hash": file_hash,
        "schema_version": str(data.get("schema_version", "1.0")) if isinstance(data, dict) else "list",
        "header_valid": header_valid,
        "validation_errors": errors,
        "allow_rank_state_update": header_valid,
        "stocks": deduped_stocks,
        "stats": {
            "total": len(deduped_stocks),
            "duplicates": len(duplicates),
            "unique_parent_groups": len(parent_groups),
            "by_market": by_market,
            "by_track": by_track,
            "common_core": by_track.get("COMMON_CORE", 0),
            "pref_spread": by_track.get("PREF_SPREAD", 0),
            "l2_overlap": l2_overlap,
        },
        "holding_conflicts": holding_conflicts,
    }


# ==============================================================================
# 4. 공식 FRED 거시지표 수집기 (가상 대체 수치 금지 · STALE/UNAVAILABLE 구분)
# ==============================================================================
def collect_fred_macro(
    session: requests.Session,
    cache_path: Path = CACHE_DIR / "fred_macro_cache.json",
    timeout_sec: int = 8,
    max_retries: int = 2,
) -> Dict[str, Any]:
    fetched_at = datetime.now(UTC).isoformat()
    cache: Dict[str, Any] = {}
    if cache_path.exists():
        try:
            cache = json.loads(cache_path.read_text(encoding="utf-8"))
        except Exception:
            cache = {}

    results: List[Dict[str, Any]] = []
    unavailable_or_stale_count = 0

    for cfg in FRED_SERIES_CONFIG:
        sid = cfg["id"]
        sname = cfg["name"]
        max_stale = int(cfg["max_stale_days"])
        obs_rows: List[Tuple[str, float]] = []
        last_err = "UNKNOWN"

        for attempt in range(max_retries + 1):
            try:
                resp = session.get(f"{FRED_CSV_BASE}{sid}", timeout=timeout_sec)
                if resp.status_code == 200 and resp.text:
                    reader = csv.reader(io.StringIO(resp.text))
                    next(reader, None)
                    for row in reader:
                        if len(row) >= 2 and row[1] not in ("", "."):
                            val = safe_round(row[1], 4)
                            if val is not None:
                                obs_rows.append((row[0].strip(), val))
                    if obs_rows:
                        break
                    last_err = "EMPTY_SERIES"
                else:
                    last_err = f"HTTP_{resp.status_code}"
            except requests.Timeout:
                last_err = "READ_TIMEOUT"
            except Exception as exc:
                last_err = f"REQUEST_ERR:{type(exc).__name__}"
            if attempt < max_retries:
                time.sleep(0.5 * (attempt + 1))

        if obs_rows:
            latest_date, latest_val = obs_rows[-1]
            prev_1d = obs_rows[-2][1] if len(obs_rows) >= 2 else None
            prev_1w = obs_rows[-6][1] if len(obs_rows) >= 6 else None
            prev_1m = obs_rows[-22][1] if len(obs_rows) >= 22 else None
            prev_6m = obs_rows[-127][1] if len(obs_rows) >= 127 else None

            try:
                obs_dt = datetime.strptime(latest_date, "%Y-%m-%d").replace(tzinfo=UTC)
                age_days = max(0, (NOW_UTC - obs_dt).days)
            except Exception:
                age_days = 0

            status = "OBSERVED" if age_days <= max_stale else "STALE"
            reason_code = "OK" if status == "OBSERVED" else f"EXCEEDED_FRESHNESS_{age_days}D"
            if status != "OBSERVED":
                unavailable_or_stale_count += 1

            item = {
                "id": sid,
                "name": sname,
                "latest": make_observation(
                    value=safe_round(latest_val, 3),
                    source="FRED_OFFICIAL",
                    observed_at=latest_date,
                    fetched_at=fetched_at,
                    status=status,
                    reason_code=reason_code,
                    age_days=age_days,
                ),
                "chg_1d": safe_round(latest_val - prev_1d, 3) if prev_1d is not None else None,
                "chg_1w": safe_round(latest_val - prev_1w, 3) if prev_1w is not None else None,
                "chg_1m": safe_round(latest_val - prev_1m, 3) if prev_1m is not None else None,
                "chg_6m": safe_round(latest_val - prev_6m, 3) if prev_6m is not None else None,
            }
            cache[sid] = item
            results.append(item)
        elif sid in cache:
            cached_item = dict(cache[sid])
            obs_date = cached_item.get("latest", {}).get("observed_at")
            try:
                obs_dt = datetime.strptime(obs_date, "%Y-%m-%d").replace(tzinfo=UTC)
                age_days = max(0, (NOW_UTC - obs_dt).days)
            except Exception:
                age_days = 999
            cached_item["latest"] = make_observation(
                value=cached_item.get("latest", {}).get("value"),
                source="FRED_CACHE",
                observed_at=obs_date,
                fetched_at=fetched_at,
                status="STALE",
                reason_code=f"FALLBACK_CACHE_AFTER_{last_err}",
                age_days=age_days,
            )
            unavailable_or_stale_count += 1
            results.append(cached_item)
        else:
            # 절대 HYG/TIP/IEF 등으로 가상 공식 수치를 만들어 채우지 않음
            unavailable_or_stale_count += 1
            results.append(
                {
                    "id": sid,
                    "name": sname,
                    "latest": make_observation(
                        value=None,
                        source="FRED_OFFICIAL",
                        observed_at=None,
                        fetched_at=fetched_at,
                        status="UNAVAILABLE",
                        reason_code=last_err,
                        age_days=None,
                    ),
                    "chg_1d": None,
                    "chg_1w": None,
                    "chg_1m": None,
                    "chg_6m": None,
                }
            )

    try:
        cache_path.write_text(json.dumps(cache, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception:
        pass

    commentary_limited = unavailable_or_stale_count >= 3
    return {
        "indicators": results,
        "total_count": len(results),
        "degraded_count": unavailable_or_stale_count,
        "commentary_status": "JUDGMENT_LIMITED" if commentary_limited else "NORMAL",
        "commentary_note": (
            f"공식 FRED 지표 {len(results)}개 중 {unavailable_or_stale_count}개가 지연(STALE) 또는 미수신(UNAVAILABLE) 상태이므로 거시 국면 단정을 제한합니다."
            if commentary_limited
            else "공식 FRED 거시지표 신선도 정상"
        ),
    }


# ==============================================================================
# 5. 시세 · 조정종가 수익률 · 벤치마크 정합성 엔진
# ==============================================================================
def _compute_window_return(
    closes: pd.Series,
    window_bars: int,
    currency: str,
    fetched_at: str,
    label: str,
) -> Dict[str, Any]:
    """실제 거래 세션 이력이 부족하면 가장 오래된 봉으로 대체하지 않고 UNAVAILABLE 반환."""
    valid = closes.dropna()
    if len(valid) <= window_bars:
        return make_observation(
            value=None,
            source="YFINANCE_ADJ_CLOSE",
            observed_at=str(valid.index[-1].date()) if len(valid) > 0 else None,
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code=f"INSUFFICIENT_HISTORY_{label}_NEED_{window_bars + 1}_HAVE_{len(valid)}",
            currency=currency,
        )
    start_price = float(valid.iloc[-(window_bars + 1)])
    end_price = float(valid.iloc[-1])
    if start_price <= 0:
        return make_observation(
            value=None,
            source="YFINANCE_ADJ_CLOSE",
            observed_at=str(valid.index[-1].date()),
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="NON_POSITIVE_START_PRICE",
            currency=currency,
        )
    ret_pct = safe_round((end_price / start_price - 1.0) * 100.0, 2)
    start_date = str(valid.index[-(window_bars + 1)].date())
    end_date = str(valid.index[-1].date())
    return make_observation(
        value=ret_pct,
        source="YFINANCE_ADJ_CLOSE",
        observed_at=end_date,
        fetched_at=fetched_at,
        status="OBSERVED",
        reason_code="OK",
        start_date=start_date,
        end_date=end_date,
        start_price=safe_round(start_price, 4),
        end_price=safe_round(end_price, 4),
        adjustment_type="ADJ_CLOSE",
        currency=currency,
    )


def _compute_wtd_return(closes: pd.Series, currency: str, fetched_at: str) -> Dict[str, Any]:
    """이번 주 누적 수익률(WTD): 직전 주 마지막 거래일 종가 대비 금주 최신 거래일 종가."""
    valid = closes.dropna()
    if len(valid) < 2:
        return make_observation(
            value=None,
            source="YFINANCE_ADJ_CLOSE",
            observed_at=None,
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="INSUFFICIENT_HISTORY_WTD",
            currency=currency,
        )
    last_dt = valid.index[-1]
    iso_year, iso_week, _ = last_dt.isocalendar()
    prev_week_bars = [
        idx for idx in valid.index if (idx.isocalendar()[0], idx.isocalendar()[1]) < (iso_year, iso_week)
    ]
    if not prev_week_bars:
        return make_observation(
            value=None,
            source="YFINANCE_ADJ_CLOSE",
            observed_at=str(last_dt.date()),
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="NO_PREVIOUS_WEEK_CLOSE",
            currency=currency,
        )
    base_dt = prev_week_bars[-1]
    start_price = float(valid.loc[base_dt])
    end_price = float(valid.loc[last_dt])
    if start_price <= 0:
        return make_observation(
            value=None,
            source="YFINANCE_ADJ_CLOSE",
            observed_at=str(last_dt.date()),
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="NON_POSITIVE_START_PRICE",
            currency=currency,
        )
    return make_observation(
        value=safe_round((end_price / start_price - 1.0) * 100.0, 2),
        source="YFINANCE_ADJ_CLOSE",
        observed_at=str(last_dt.date()),
        fetched_at=fetched_at,
        status="OBSERVED",
        reason_code="OK",
        start_date=str(base_dt.date()),
        end_date=str(last_dt.date()),
        start_price=safe_round(start_price, 4),
        end_price=safe_round(end_price, 4),
        adjustment_type="ADJ_CLOSE",
        currency=currency,
    )


def fetch_yf_equity_snapshot(yf_ticker: str, is_etf: bool = False) -> Dict[str, Any]:
    """
    단일 스레드 안전 조회 + 표시 현재가와 조정종가 수익률 계산 분리.
    배당수익률/PER/ROE 정규화 및 단위·정의 명시.
    """
    fetched_at = datetime.now(UTC).isoformat()
    try:
        tk = yf.Ticker(yf_ticker)
        hist = tk.history(period="9mo", interval="1d", auto_adjust=False)
        if hist is None or hist.empty:
            return {
                "yf_ticker": yf_ticker,
                "status": "UNAVAILABLE",
                "reason_code": "EMPTY_HISTORY",
                "fetched_at": fetched_at,
            }

        close_col = "Adj Close" if "Adj Close" in hist.columns else "Close"
        adj_closes = hist[close_col].dropna()
        raw_closes = hist["Close"].dropna()
        volumes = hist["Volume"].dropna() if "Volume" in hist.columns else pd.Series(dtype=float)

        info: Dict[str, Any] = {}
        try:
            info = tk.info or {}
        except Exception:
            info = {}

        currency = str(info.get("currency") or ("KRW" if yf_ticker.endswith((".KS", ".KQ")) else "USD"))
        exchange = str(info.get("exchange") or "UNKNOWN")

        latest_bar_date = str(raw_closes.index[-1].date())
        display_price_val = safe_round(info.get("regularMarketPrice") or raw_closes.iloc[-1], 4)
        price_session_type = "INTRADAY_OR_LAST" if info.get("regularMarketPrice") else "DAILY_CLOSE"

        ret_1d = _compute_window_return(adj_closes, 1, currency, fetched_at, "1D")
        ret_5d = _compute_window_return(adj_closes, 5, currency, fetched_at, "5D_TRADING")
        ret_1m = _compute_window_return(adj_closes, 21, currency, fetched_at, "1M_21D")
        ret_6m = _compute_window_return(adj_closes, 126, currency, fetched_at, "6M_126D")
        ret_wtd = _compute_wtd_return(adj_closes, currency, fetched_at)

        # 배당수익률 정규화 (yfinance trailingAnnualDividendYield는 소수, dividendYield는 버전별로 % 또는 소수 혼재)
        raw_ty = info.get("trailingAnnualDividendYield")
        raw_dy = info.get("dividendYield")
        div_yield_obs: Dict[str, Any]
        if raw_ty is not None and safe_round(raw_ty, 6) is not None:
            ty_float = float(raw_ty)
            if 0 <= ty_float <= 0.50:
                div_yield_obs = make_observation(
                    value=safe_round(ty_float * 100.0, 2),
                    source="YFINANCE_TRAILING_ANNUAL_YIELD",
                    observed_at=latest_bar_date,
                    fetched_at=fetched_at,
                    status="OBSERVED",
                    unit="PCT",
                    definition="TRAILING_12M_DIVIDEND_YIELD",
                    raw_value=ty_float,
                )
            else:
                div_yield_obs = make_observation(
                    value=None,
                    source="YFINANCE_TRAILING_ANNUAL_YIELD",
                    observed_at=latest_bar_date,
                    fetched_at=fetched_at,
                    status="UNAVAILABLE",
                    reason_code="OUT_OF_RANGE_DIV_YIELD",
                    raw_value=ty_float,
                )
        elif raw_dy is not None and safe_round(raw_dy, 6) is not None:
            dy_float = float(raw_dy)
            # dividendYield는 소수(0.045) 또는 백분율(4.5)일 수 있으므로 1.0 초과 시 백분율로 명시 정규화
            pct_val = dy_float if dy_float > 1.0 else dy_float * 100.0
            if 0 <= pct_val <= 50.0:
                div_yield_obs = make_observation(
                    value=safe_round(pct_val, 2),
                    source="YFINANCE_DIVIDEND_YIELD",
                    observed_at=latest_bar_date,
                    fetched_at=fetched_at,
                    status="OBSERVED",
                    unit="PCT",
                    definition="INDICATED_OR_TRAILING_YIELD",
                    raw_value=dy_float,
                )
            else:
                div_yield_obs = make_observation(
                    value=None,
                    source="YFINANCE_DIVIDEND_YIELD",
                    observed_at=latest_bar_date,
                    fetched_at=fetched_at,
                    status="UNAVAILABLE",
                    reason_code="OUT_OF_RANGE_DIV_YIELD",
                    raw_value=dy_float,
                )
        else:
            div_yield_obs = make_observation(
                value=None,
                source="YFINANCE",
                observed_at=latest_bar_date,
                fetched_at=fetched_at,
                status="UNAVAILABLE",
                reason_code="DIV_YIELD_MISSING",
            )

        trailing_pe = safe_round(info.get("trailingPE"), 2)
        forward_pe = safe_round(info.get("forwardPE"), 2)
        pbr = safe_round(info.get("priceToBook"), 2)
        roe_raw = info.get("returnOnEquity")
        roe_pct = safe_round(float(roe_raw) * 100.0, 2) if roe_raw is not None and safe_round(roe_raw, 6) is not None else None
        avg_vol_20d = safe_round(volumes.tail(20).mean(), 0) if len(volumes) >= 5 else None
        avg_turnover_20d = (
            safe_round(avg_vol_20d * float(raw_closes.iloc[-1]), 0)
            if avg_vol_20d is not None and len(raw_closes) > 0
            else None
        )

        # 배당 이력 확인 (최근 3년 연간 배당 합계 비교)
        div_growth_status = "UNVERIFIED"
        div_growth_years = 0
        if not is_etf:
            try:
                divs = tk.dividends
                if divs is not None and not divs.empty:
                    annual_divs = divs.groupby(divs.index.year).sum()
                    completed_years = [y for y in sorted(annual_divs.index) if y < NOW_KST.year]
                    if len(completed_years) >= 2:
                        y_prev, y_last = completed_years[-2], completed_years[-1]
                        if annual_divs[y_last] > annual_divs[y_prev] > 0:
                            div_growth_status = "GROWING_VERIFIED"
                            div_growth_years = 1
                        elif annual_divs[y_last] == annual_divs[y_prev] and annual_divs[y_last] > 0:
                            div_growth_status = "MAINTAINED_VERIFIED"
                        elif annual_divs[y_last] < annual_divs[y_prev]:
                            div_growth_status = "CUT_DETECTED"
            except Exception:
                div_growth_status = "UNVERIFIED"

        return {
            "yf_ticker": yf_ticker,
            "status": "OBSERVED",
            "reason_code": "OK",
            "currency": currency,
            "exchange": exchange,
            "fetched_at": fetched_at,
            "display_price": make_observation(
                value=display_price_val,
                source="YFINANCE_QUOTE",
                observed_at=latest_bar_date,
                fetched_at=fetched_at,
                status="OBSERVED",
                price_session_type=price_session_type,
                currency=currency,
            ),
            "returns": {
                "1D": ret_1d,
                "5D": ret_5d,
                "1M": ret_1m,
                "6M": ret_6m,
                "WTD": ret_wtd,
            },
            "metrics": {
                "trailing_pe": trailing_pe,
                "forward_pe": forward_pe,
                "pbr": pbr,
                "roe_pct": roe_pct,
                "div_yield": div_yield_obs,
                "avg_vol_20d": avg_vol_20d,
                "avg_turnover_20d": avg_turnover_20d,
                "div_growth_status": div_growth_status,
                "div_growth_years": div_growth_years,
            },
        }
    except Exception as exc:
        return {
            "yf_ticker": yf_ticker,
            "status": "UNAVAILABLE",
            "reason_code": f"YF_ERROR:{type(exc).__name__}",
            "fetched_at": fetched_at,
        }


def compute_aligned_excess_return(
    stock_ret_obs: Optional[Dict[str, Any]],
    bench_ret_obs: Optional[Dict[str, Any]],
    fetched_at: str,
) -> Dict[str, Any]:
    """
    종목과 벤치마크는 동일한 비교 기간·시점·수익률 정의일 때만 초과수익률 계산.
    벤치마크 결측을 0%로 채우거나 기준일이 어긋난 수치를 그대로 빼지 않음.
    """
    if not stock_ret_obs or stock_ret_obs.get("status") != "OBSERVED" or stock_ret_obs.get("value") is None:
        return make_observation(
            value=None,
            source="EXCESS_CALC",
            observed_at=None,
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="STOCK_RETURN_UNAVAILABLE",
        )
    if not bench_ret_obs or bench_ret_obs.get("status") != "OBSERVED" or bench_ret_obs.get("value") is None:
        return make_observation(
            value=None,
            source="EXCESS_CALC",
            observed_at=stock_ret_obs.get("observed_at"),
            fetched_at=fetched_at,
            status="UNAVAILABLE",
            reason_code="BENCHMARK_RETURN_UNAVAILABLE",
        )

    s_end = stock_ret_obs.get("end_date")
    b_end = bench_ret_obs.get("end_date")
    if s_end and b_end:
        try:
            d1 = datetime.strptime(s_end, "%Y-%m-%d")
            d2 = datetime.strptime(b_end, "%Y-%m-%d")
            if abs((d1 - d2).days) > 1:
                return make_observation(
                    value=None,
                    source="EXCESS_CALC",
                    observed_at=s_end,
                    fetched_at=fetched_at,
                    status="UNAVAILABLE",
                    reason_code=f"SESSION_DATE_MISMATCH_STOCK_{s_end}_VS_BENCH_{b_end}",
                )
        except Exception:
            pass

    excess = safe_round(float(stock_ret_obs["value"]) - float(bench_ret_obs["value"]), 2)
    return make_observation(
        value=excess,
        source="EXCESS_CALC",
        observed_at=s_end,
        fetched_at=fetched_at,
        status="OBSERVED",
        reason_code="OK",
        stock_end_date=s_end,
        bench_end_date=b_end,
    )


# ==============================================================================
# 6. DART 레이더: 수집 커버리지 명시 & 제목 가점 차단
# ==============================================================================
def classify_dart_event(report_nm: str, corp_name: str = "") -> Dict[str, Any]:
    """
    공시 제목은 후보 탐지에만 사용.
    자회사 신탁 해지·기재정정·단순 대량보유 변동·미검증 제목은 긍정 가점 0점으로 분리.
    """
    title = (report_nm or "").strip()
    is_correction = "기재정정" in title or "[정정]" in title
    is_subsidiary = "자회사" in title or "종속회사" in title
    issuer_scope = "SUBSIDIARY" if is_subsidiary else "PARENT"

    # 정정 공시는 원문 변경 비교 전까지 긍정 가점 0점
    if is_correction:
        return {
            "event_type": "CORRECTION_FILING",
            "stage": "CORRECTION_UNVERIFIED",
            "issuer_scope": issuer_scope,
            "materiality": "UNVERIFIED",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "NEUTRAL_HOLD",
            "catalyst_verified_score": 0,
            "evidence": "기재정정 공시는 원문 변경 전후 대비 확인 전까지 가점 0점 처리",
        }

    # 자기주식 신탁계약 해지는 체결/실제 매입과 엄격히 구분
    if "신탁계약해지" in title.replace(" ", ""):
        return {
            "event_type": "TREASURY_TRUST_TERMINATION",
            "stage": "TRUST_TERMINATION",
            "issuer_scope": issuer_scope,
            "materiality": "LOW_OR_NEGATIVE",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "CAUTION",
            "catalyst_verified_score": 0,
            "evidence": "자사주 신탁계약 해지 공시는 긍정 촉매 가점 불가(0점)",
        }

    if "소각" in title and ("결정" in title or "주식소각" in title):
        return {
            "event_type": "SHARE_CANCELLATION",
            "stage": "BOARD_DECISION",  # '소각 완료'로 확대 해석 금지
            "issuer_scope": issuer_scope,
            "materiality": "HIGH" if issuer_scope == "PARENT" else "MEDIUM",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "CANDIDATE_POSITIVE",
            "catalyst_verified_score": 0,  # 원문(소각비율·수량) 확인 전 검증 가점 0점
            "evidence": "제목 기반 소각 결정 탐지(소각 완료 아님 · 원문 검증 전 가점 0점)",
        }

    if "공개매수" in title:
        return {
            "event_type": "TENDER_OFFER",
            "stage": "ANNOUNCED",
            "issuer_scope": issuer_scope,
            "materiality": "HIGH",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "CANDIDATE_SPECIAL",
            "catalyst_verified_score": 0,
            "evidence": "제목 기반 공개매수 탐지(매수가·대상주식수 확인 전 가점 0점)",
        }

    if "기업가치제고" in title or "밸류업" in title:
        return {
            "event_type": "VALUE_UP_PLAN",
            "stage": "DISCLOSED",
            "issuer_scope": issuer_scope,
            "materiality": "MEDIUM",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "CANDIDATE_POSITIVE",
            "catalyst_verified_score": 0,
            "evidence": "제목 기반 기업가치제고 계획 탐지(세부 목표치 확인 전 가점 0점)",
        }

    if "대량보유" in title:
        return {
            "event_type": "LARGE_SHAREHOLDING",
            "stage": "REPORTED",
            "issuer_scope": issuer_scope,
            "materiality": "LOW",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "NEUTRAL_HOLD",
            "catalyst_verified_score": 0,
            "evidence": "단순 대량보유 변동은 보유목적(경영참여) 원문 확인 전 가점 0점",
        }

    if any(k in title for k in ("유상증자", "전환사채", "교환사채", "신주인수권부사채", "감자", "상장폐지", "관리종목")):
        return {
            "event_type": "DILUTION_OR_RISK",
            "stage": "RISK_DETECTED",
            "issuer_scope": issuer_scope,
            "materiality": "HIGH",
            "verification_status": "TITLE_DETECTED_ONLY",
            "title_signal": "RED_FLAG",
            "catalyst_verified_score": 0,
            "evidence": "희석화/관리 리스크 키워드 탐지",
        }

    return {
        "event_type": "GENERAL_DISCLOSURE",
        "stage": "DISCLOSED",
        "issuer_scope": issuer_scope,
        "materiality": "NONE",
        "verification_status": "TITLE_DETECTED_ONLY",
        "title_signal": "NEUTRAL",
        "catalyst_verified_score": 0,
        "evidence": "일반 공시",
    }


def collect_dart_radar(
    session: requests.Session,
    dart_api_key: str,
    max_pages: int = 20,
    timeout_sec: int = 10,
) -> Dict[str, Any]:
    """
    DART 최근 30일 공시 스캔:
    - 페이지 예산 내 수집 범위(수집 페이지/전체 페이지, 마지막 수집 접수일, 미확인 범위)를 명시
    - PARTIAL 상태에서는 '전체 Top 5' 표기를 금지
    - 코어/보유/워치리스트를 사전 제거하지 않고 수집 후 portfolio_tag로 구분
    """
    fetched_at = datetime.now(UTC).isoformat()
    if not dart_api_key:
        return {
            "status": "API_UNAVAILABLE",
            "coverage_status": "UNAVAILABLE",
            "reason_code": "MISSING_DART_API_KEY",
            "pages_fetched": 0,
            "total_pages": None,
            "page_limit_reached": False,
            "last_collected_date": None,
            "unverified_range": "전체 미조회",
            "daily": [],
            "weekly": [],
            "monthly": [],
            "all_items": [],
        }

    bgn_30d = (NOW_KST - timedelta(days=30)).strftime("%Y%m%d")
    bgn_7d = (NOW_KST - timedelta(days=7)).strftime("%Y%m%d")
    end_today = TODAY_KST_STR

    all_items: List[Dict[str, Any]] = []
    pages_fetched = 0
    total_pages: Optional[int] = None
    last_collected_date: Optional[str] = None
    error_reason: Optional[str] = None

    for page in range(1, max_pages + 1):
        try:
            resp = session.get(
                f"{DART_API_BASE}/list.json",
                params={
                    "crtfc_key": dart_api_key,
                    "bgn_de": bgn_30d,
                    "end_de": end_today,
                    "page_no": page,
                    "page_count": 100,
                },
                timeout=timeout_sec,
            )
            if resp.status_code != 200:
                error_reason = f"HTTP_{resp.status_code}_AT_PAGE_{page}"
                break
            data = resp.json()
            status_code = data.get("status")
            if status_code == "013":
                # 조회된 데이터 없음 (정상 0건)
                total_pages = 0
                break
            if status_code != "000":
                error_reason = f"DART_STATUS_{status_code}_{data.get('message', '')}"
                break

            pages_fetched += 1
            total_pages = int(data.get("total_page") or pages_fetched)
            rows = data.get("list") or []
            if not rows:
                break

            for r in rows:
                sc = str(r.get("stock_code") or "").strip()
                cname = str(r.get("corp_name") or "").strip()
                rdt = str(r.get("rcept_dt") or "").strip()
                rno = str(r.get("rcept_no") or "").strip()
                rnm = str(r.get("report_nm") or "").strip()
                if rdt:
                    last_collected_date = rdt
                if len(sc) != 6 or "스팩" in cname:
                    continue

                cls = classify_dart_event(rnm, cname)
                if sc in CORE_WATCH_UNIVERSE:
                    role = CORE_WATCH_UNIVERSE[sc]["strategy_role"]
                    p_tag = "보유" if role == "CORE" else "관찰"
                else:
                    p_tag = "신규"

                all_items.append(
                    {
                        "ticker": sc,  # 선행 0 문자열 보존
                        "corp_name": cname,
                        "rcept_dt": rdt,
                        "rcept_no": rno,  # 접수번호 문자열 보존
                        "report_nm": rnm,
                        "dart_url": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rno}" if rno else None,
                        "portfolio_tag": p_tag,
                        **cls,
                    }
                )

            if total_pages is not None and page >= total_pages:
                break
        except requests.Timeout:
            error_reason = f"TIMEOUT_AT_PAGE_{page}"
            break
        except Exception as exc:
            error_reason = f"ERROR_AT_PAGE_{page}:{type(exc).__name__}"
            break

    page_limit_reached = total_pages is not None and pages_fetched < total_pages
    if error_reason and pages_fetched == 0:
        coverage_status = "UNAVAILABLE"
        status_label = f"API 수집 실패 — 건수 미확인 ({error_reason})"
    elif error_reason or page_limit_reached:
        coverage_status = "PARTIAL"
        status_label = f"일부 수집 ({pages_fetched}/{total_pages or '?'}p, 마지막 수집일={last_collected_date or 'N/A'})"
    else:
        coverage_status = "COMPLETE"
        status_label = f"정상 수집 완료 ({pages_fetched}/{total_pages or 0}p, 총 {len(all_items)}건)"

    unverified_range = (
        f"{bgn_30d} ~ {last_collected_date} 구간 미수집 페이지 잔존"
        if coverage_status == "PARTIAL"
        else ("전체 미수집" if coverage_status == "UNAVAILABLE" else "없음")
    )

    candidate_items = [
        x for x in all_items if x["title_signal"] in ("CANDIDATE_POSITIVE", "CANDIDATE_SPECIAL")
    ]
    daily_items = [x for x in candidate_items if x["rcept_dt"] == end_today]
    weekly_items = [x for x in candidate_items if bgn_7d <= x["rcept_dt"] <= end_today]
    monthly_items = [x for x in candidate_items if bgn_30d <= x["rcept_dt"] <= end_today]

    return {
        "status": status_label,
        "coverage_status": coverage_status,
        "reason_code": error_reason or ("PAGE_BUDGET_REACHED" if page_limit_reached else "OK"),
        "fetched_at": fetched_at,
        "pages_fetched": pages_fetched,
        "total_pages": total_pages,
        "page_limit_reached": page_limit_reached,
        "last_collected_date": last_collected_date,
        "unverified_range": unverified_range,
        "daily": daily_items,
        "weekly": weekly_items,
        "monthly": monthly_items,
        "all_items": all_items,
    }


# ==============================================================================
# 7. SEC EDGAR 다중 수집원 파이프라인 (수집→중복제거→대상회사식별→기간필터→묶기→정렬)
# ==============================================================================
def normalize_and_group_sec_filings(
    raw_filings: List[Dict[str, Any]],
    cik_to_ticker: Dict[str, Dict[str, str]],
    ref_utc: datetime,
) -> Dict[str, Any]:
    """
    핵심 수정:
    1) 동일 accession_number를 가진 여러 수집원 문서를 하나로 병합하되 sources 보존
    2) 제출자(submitter_cik)와 대상 발행사(subject_cik)가 다를 때 제출자 CIK를 대상 회사로 오인하지 않음
    3) 월간(30일)에 오래된 공시(예: 12월 1일 공개매수)가 있어도 최신 공시(예: 12월 11일 8-K)가
       일간·주간 필터에서 탈락하지 않고 발행사별 이벤트 묶음에 모두 보존됨
    """
    deduped_map: Dict[str, Dict[str, Any]] = {}
    dup_count = 0

    for doc in raw_filings:
        acc = str(doc.get("accession_number") or "").strip()
        if not acc:
            continue
        src = str(doc.get("source") or "UNKNOWN")
        if acc in deduped_map:
            dup_count += 1
            if src not in deduped_map[acc]["sources"]:
                deduped_map[acc]["sources"].append(src)
            continue

        item = dict(doc)
        item["sources"] = [src]
        deduped_map[acc] = item

    # 대상 회사 식별 & 기간 분류
    today_et = ref_utc.astimezone(ET_TZ).strftime("%Y-%m-%d")
    cutoff_7d_et = (ref_utc.astimezone(ET_TZ) - timedelta(days=7)).strftime("%Y-%m-%d")
    cutoff_30d_et = (ref_utc.astimezone(ET_TZ) - timedelta(days=30)).strftime("%Y-%m-%d")

    verified_docs: List[Dict[str, Any]] = []
    pending_docs: List[Dict[str, Any]] = []
    mapping_failed_count = 0

    for acc, doc in deduped_map.items():
        form = str(doc.get("form") or "").upper().strip()
        filed_date = str(doc.get("filed_date") or "").strip()[:10]
        doc_url = str(doc.get("doc_url") or "").strip()
        submitter_cik = str(doc.get("submitter_cik") or "").strip().zfill(10) if doc.get("submitter_cik") else ""
        subject_cik = str(doc.get("subject_cik") or "").strip().zfill(10) if doc.get("subject_cik") else ""

        is_third_party_form = any(form.startswith(p) for p in ("SC 13D", "SC 13G", "SC TO", "13F"))
        target_cik = subject_cik if subject_cik else ("" if is_third_party_form else submitter_cik)

        mapped = cik_to_ticker.get(target_cik) if target_cik else None
        if not doc_url or not mapped or not mapped.get("ticker"):
            mapping_failed_count += 1
            doc_copy = dict(doc)
            doc_copy["verification_status"] = "VERIFICATION_PENDING"
            doc_copy["pending_reason"] = (
                "MISSING_DOC_URL"
                if not doc_url
                else ("SUBJECT_ISSUER_UNIDENTIFIED" if is_third_party_form and not subject_cik else "CIK_TICKER_UNMAPPED")
            )
            pending_docs.append(doc_copy)
            continue

        enriched = dict(doc)
        enriched["target_cik"] = target_cik
        enriched["submitter_cik"] = submitter_cik
        enriched["ticker"] = mapped["ticker"]
        enriched["company_name"] = mapped.get("name", mapped["ticker"])
        enriched["filed_date"] = filed_date
        enriched["verification_status"] = "ISSUER_VERIFIED"
        enriched["is_daily"] = filed_date == today_et
        enriched["is_weekly"] = cutoff_7d_et <= filed_date <= today_et
        enriched["is_monthly"] = cutoff_30d_et <= filed_date <= today_et
        verified_docs.append(enriched)

    def _group_by_issuer(docs_subset: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
        grouped: Dict[str, Dict[str, Any]] = {}
        for d in docs_subset:
            tkr = d["ticker"]
            if tkr not in grouped:
                grouped[tkr] = {
                    "ticker": tkr,
                    "company_name": d["company_name"],
                    "target_cik": d["target_cik"],
                    "latest_filed_date": d["filed_date"],
                    "latest_form": d["form"],
                    "latest_doc_url": d["doc_url"],
                    "documents": [],
                }
            grouped[tkr]["documents"].append(d)
            if d["filed_date"] >= grouped[tkr]["latest_filed_date"]:
                grouped[tkr]["latest_filed_date"] = d["filed_date"]
                grouped[tkr]["latest_form"] = d["form"]
                grouped[tkr]["latest_doc_url"] = d["doc_url"]

        res = list(grouped.values())
        for g in res:
            g["documents"].sort(key=lambda x: (x["filed_date"], x["accession_number"]), reverse=True)
            g["doc_count"] = len(g["documents"])
        res.sort(key=lambda x: (x["latest_filed_date"], x["doc_count"], x["ticker"]), reverse=True)
        return res

    daily_grouped = _group_by_issuer([d for d in verified_docs if d["is_daily"]])
    weekly_grouped = _group_by_issuer([d for d in verified_docs if d["is_weekly"]])
    monthly_grouped = _group_by_issuer([d for d in verified_docs if d["is_monthly"]])

    return {
        "dedup_count": dup_count,
        "mapping_failed_count": mapping_failed_count,
        "verified_doc_count": len(verified_docs),
        "pending_docs": pending_docs,
        "daily": daily_grouped,
        "weekly": weekly_grouped,
        "monthly": monthly_grouped,
    }


def collect_sec_radar(session: requests.Session, timeout_sec: int = 10) -> Dict[str, Any]:
    """SEC Atom + EFTS 독립 수집 후 normalize_and_group_sec_filings로 통합."""
    fetched_at = datetime.now(UTC).isoformat()
    headers = {"User-Agent": SEC_USER_AGENT, "Accept-Encoding": "gzip, deflate"}
    cik_to_ticker: Dict[str, Dict[str, str]] = {}
    source_diagnostics: Dict[str, Dict[str, Any]] = {}
    raw_filings: List[Dict[str, Any]] = []

    # 1) SEC 공식 상장사 CIK-티커 매핑 로드
    try:
        r_map = session.get("https://www.sec.gov/files/company_tickers.json", headers=headers, timeout=timeout_sec)
        if r_map.status_code == 200:
            raw_map = r_map.json()
            for _, row in raw_map.items():
                cik_str = str(row.get("cik_str", "")).zfill(10)
                tkr = str(row.get("ticker", "")).strip().upper()
                if cik_str and tkr:
                    cik_to_ticker[cik_str] = {"ticker": tkr, "name": str(row.get("title", tkr))}
            source_diagnostics["SEC_CIK_MAP"] = {"status": "OBSERVED", "hits": len(cik_to_ticker)}
        else:
            source_diagnostics["SEC_CIK_MAP"] = {"status": "UNAVAILABLE", "reason": f"HTTP_{r_map.status_code}"}
    except Exception as exc:
        source_diagnostics["SEC_CIK_MAP"] = {"status": "UNAVAILABLE", "reason": type(exc).__name__}

    # 2) SEC Atom 실시간 피드 수집 (8-K, SC 13D, SC 13G)
    atom_hits = 0
    atom_ok = False
    for form_type in ("8-K", "SC 13D", "SC 13G"):
        try:
            url = (
                "https://www.sec.gov/cgi-bin/browse-edgar"
                f"?action=getcurrent&CIK=&type={urllib.parse.quote(form_type)}&company=&dateb=&owner=include&start=0&count=40&output=atom"
            )
            resp = session.get(url, headers=headers, timeout=timeout_sec)
            if resp.status_code == 200 and resp.text:
                atom_ok = True
                root = ET.fromstring(resp.text)
                ns = {"atom": "http://www.w3.org/2005/Atom"}
                for entry in root.findall("atom:entry", ns):
                    title_el = entry.find("atom:title", ns)
                    link_el = entry.find("atom:link", ns)
                    updated_el = entry.find("atom:updated", ns)
                    id_el = entry.find("atom:id", ns)
                    title_txt = title_el.text if title_el is not None else ""
                    href = link_el.attrib.get("href", "") if link_el is not None else ""
                    updated_txt = (updated_el.text or "")[:10] if updated_el is not None else ""
                    acc_match = re.search(r"accession-number=([0-9-]+)", id_el.text or "") if id_el is not None else None
                    acc_no = acc_match.group(1) if acc_match else href
                    cik_match = re.search(r"\((\d{10})\)", title_txt)
                    cik_found = cik_match.group(1) if cik_match else ""
                    is_subject = "(Subject)" in title_txt
                    raw_filings.append(
                        {
                            "accession_number": acc_no,
                            "source": "SEC_ATOM",
                            "form": form_type,
                            "filed_date": updated_txt,
                            "doc_url": href,
                            "title": title_txt,
                            "subject_cik": cik_found if is_subject else (cik_found if form_type == "8-K" else ""),
                            "submitter_cik": cik_found,
                        }
                    )
                    atom_hits += 1
        except Exception as exc:
            source_diagnostics[f"SEC_ATOM_{form_type}"] = {"status": "UNAVAILABLE", "reason": type(exc).__name__}

    source_diagnostics["SEC_ATOM"] = {
        "status": "OBSERVED" if atom_ok else "UNAVAILABLE",
        "hits": atom_hits,
    }

    any_source_ok = any(v.get("status") == "OBSERVED" for k, v in source_diagnostics.items() if k != "SEC_CIK_MAP")
    grouped = normalize_and_group_sec_filings(raw_filings, cik_to_ticker, NOW_UTC)

    if not any_source_ok:
        overall_status = "API_UNAVAILABLE"
        status_message = "API 수집 실패 — 건수 미확인 (SEC 수집원 응답 불가)"
    elif grouped["verified_doc_count"] == 0 and grouped["mapping_failed_count"] > 0:
        overall_status = "MAPPING_FAILED"
        status_message = f"검색 결과({grouped['mapping_failed_count']}건)는 있으나 대상 발행사/티커 매핑 실패"
    elif grouped["verified_doc_count"] == 0:
        overall_status = "OBSERVED_ZERO"
        status_message = "정상 수집 0건 (해당 기간 검증 통과 공시 없음)"
    else:
        overall_status = "OBSERVED"
        status_message = f"정상 수집 (검증 문서 {grouped['verified_doc_count']}건 / 중복 병합 {grouped['dedup_count']}건)"

    return {
        "overall_status": overall_status,
        "status_message": status_message,
        "fetched_at": fetched_at,
        "source_diagnostics": source_diagnostics,
        **grouped,
    }


# ==============================================================================
# 8. 30업종 x 8시장 매트릭스 · 업종 강/약세 · 일간/주간 국가별 독립 후보
# ==============================================================================
def analyze_sector_matrix_and_country_picks(
    snapshots: Dict[str, Dict[str, Any]],
    bench_snapshots: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    """
    - 30업종 x 8시장 매트릭스 (DIRECT/PROXY/UNAVAILABLE 및 중복 상장 canonical_id 집계 명시)
    - 업종 강세 TOP10 / 약세 BOTTOM10 (1개월 벤치마크 초과수익률 정렬 + 1D/5D/1M + 유효 시장 수 + 절대 상승 비율 + 벤치마크 초과 비율)
    - country_daily_picks(당일)와 country_weekly_picks(최근 5거래일) 완전 독립 계산
    """
    fetched_at = datetime.now(UTC).isoformat()
    matrix_rows: List[Dict[str, Any]] = []
    sector_summaries: List[Dict[str, Any]] = []
    country_candidates: Dict[str, List[Dict[str, Any]]] = {m: [] for m in MARKET_BENCHMARK_MAP}

    for sector_name, markets in SECTOR_30_MATRIX.items():
        cells: Dict[str, Any] = {}
        seen_canonical = set()
        valid_1m_excess: List[float] = []
        valid_5d_excess: List[float] = []
        valid_1d_excess: List[float] = []
        abs_up_1m_count = 0
        beat_bench_1m_count = 0

        for mkt, spec in markets.items():
            if spec is None:
                cells[mkt] = {"coverage": "UNAVAILABLE", "reason": "적절한 대표 상장사 부재"}
                continue
            tkr = spec["ticker"]
            snap = snapshots.get(tkr, {})
            if snap.get("status") != "OBSERVED":
                cells[mkt] = {
                    "ticker": tkr,
                    "name": spec["name"],
                    "coverage": spec["coverage"],
                    "proxy_reason": spec.get("proxy_reason"),
                    "status": "UNAVAILABLE",
                    "reason": snap.get("reason_code", "QUOTE_UNAVAILABLE"),
                }
                continue

            bench_tkr = MARKET_BENCHMARK_MAP.get(mkt, "")
            bench_snap = bench_snapshots.get(bench_tkr, {})
            rets = snap.get("returns", {})
            b_rets = bench_snap.get("returns", {})

            ex_1d = compute_aligned_excess_return(rets.get("1D"), b_rets.get("1D"), fetched_at)
            ex_5d = compute_aligned_excess_return(rets.get("5D"), b_rets.get("5D"), fetched_at)
            ex_1m = compute_aligned_excess_return(rets.get("1M"), b_rets.get("1M"), fetched_at)

            canonical = spec.get("canonical_id") or tkr
            is_dup_global = canonical in seen_canonical
            seen_canonical.add(canonical)

            if not is_dup_global and ex_1m.get("status") == "OBSERVED" and ex_1m.get("value") is not None:
                valid_1m_excess.append(float(ex_1m["value"]))
                if float(ex_1m["value"]) > 0:
                    beat_bench_1m_count += 1
                r1m_val = rets.get("1M", {}).get("value")
                if r1m_val is not None and float(r1m_val) > 0:
                    abs_up_1m_count += 1
            if not is_dup_global and ex_5d.get("status") == "OBSERVED" and ex_5d.get("value") is not None:
                valid_5d_excess.append(float(ex_5d["value"]))
            if not is_dup_global and ex_1d.get("status") == "OBSERVED" and ex_1d.get("value") is not None:
                valid_1d_excess.append(float(ex_1d["value"]))

            cell_obj = {
                "ticker": tkr,
                "name": spec["name"],
                "sector": sector_name,
                "market": mkt,
                "coverage": spec["coverage"],
                "proxy_reason": spec.get("proxy_reason"),
                "duplicate_in_global": is_dup_global,
                "status": "OBSERVED",
                "price": snap.get("display_price", {}).get("value"),
                "currency": snap.get("currency"),
                "observed_at": snap.get("display_price", {}).get("observed_at"),
                "price_session_type": snap.get("display_price", {}).get("price_session_type"),
                "ret_1d": rets.get("1D", {}).get("value"),
                "ret_5d": rets.get("5D", {}).get("value"),
                "ret_1m": rets.get("1M", {}).get("value"),
                "ret_wtd": rets.get("WTD", {}).get("value"),
                "excess_1d": ex_1d.get("value"),
                "excess_5d": ex_5d.get("value"),
                "excess_1m": ex_1m.get("value"),
                "avg_turnover_20d": snap.get("metrics", {}).get("avg_turnover_20d"),
            }
            cells[mkt] = cell_obj
            if mkt in country_candidates:
                country_candidates[mkt].append(cell_obj)

        matrix_rows.append({"sector": sector_name, "cells": cells})

        n_valid = len(valid_1m_excess)
        if n_valid > 0:
            avg_1m_ex = safe_round(sum(valid_1m_excess) / n_valid, 2)
            avg_5d_ex = safe_round(sum(valid_5d_excess) / len(valid_5d_excess), 2) if valid_5d_excess else None
            avg_1d_ex = safe_round(sum(valid_1d_excess) / len(valid_1d_excess), 2) if valid_1d_excess else None
            abs_up_ratio = safe_round(abs_up_1m_count / n_valid * 100.0, 1)
            beat_ratio = safe_round(beat_bench_1m_count / n_valid * 100.0, 1)
            regime_label = (
                "업종 전반 상승"
                if (abs_up_ratio is not None and abs_up_ratio >= 60.0 and (avg_1m_ex or 0) > 0)
                else ("시장 대비 상대강세" if (avg_1m_ex or 0) > 0 else "상대약세")
            )
            sector_summaries.append(
                {
                    "sector": sector_name,
                    "valid_markets": n_valid,
                    "avg_excess_1m": avg_1m_ex,
                    "avg_excess_5d": avg_5d_ex,
                    "avg_excess_1d": avg_1d_ex,
                    "abs_up_ratio_pct": abs_up_ratio,
                    "beat_bench_ratio_pct": beat_ratio,
                    "regime_label": regime_label,
                }
            )

    # 정렬 기준: 1개월 벤치마크 초과수익률(avg_excess_1m)
    sorted_sectors = sorted(
        sector_summaries,
        key=lambda x: (x["avg_excess_1m"] if x["avg_excess_1m"] is not None else -9999.0, x["sector"]),
        reverse=True,
    )
    # 유효 업종이 적을 경우 강세/약세 목록이 절대 겹치지 않도록 건수 조정
    half_k = min(10, len(sorted_sectors) // 2)
    sector_strong_top = sorted_sectors[:half_k]
    sector_weak_bottom = list(reversed(sorted_sectors[-half_k:])) if half_k > 0 else []

    sector_5d_map = {s["sector"]: s.get("avg_excess_5d") for s in sector_summaries}
    sector_1d_map = {s["sector"]: s.get("avg_excess_1d") for s in sector_summaries}

    # 국가별 일간(오늘) 후보와 주간(최근 5거래일) 후보를 독립 산출
    country_daily_picks: Dict[str, List[Dict[str, Any]]] = {}
    country_weekly_picks: Dict[str, List[Dict[str, Any]]] = {}

    for mkt, cands in country_candidates.items():
        # 1) 오늘(일간) 후보: 당일 벤치마크 초과수익률(60%) + 당일 업종 초과수익률(40%)
        daily_scored: List[Dict[str, Any]] = []
        for c in cands:
            if c.get("excess_1d") is None:
                continue
            sec_ex_1d = sector_1d_map.get(c["sector"], 0.0) or 0.0
            daily_score = safe_round(float(c["excess_1d"]) * 0.6 + float(sec_ex_1d) * 0.4, 2)
            daily_scored.append(
                {
                    **c,
                    "sector_excess_1d": sec_ex_1d,
                    "daily_relative_score": daily_score,
                    "selection_reason": f"당일 시장대비 {fmt_num(c['excess_1d'], '%p', signed=True)}, 업종대비 {fmt_num(float(c['excess_1d']) - sec_ex_1d, '%p', signed=True)}",
                }
            )
        daily_scored.sort(key=lambda x: (x["daily_relative_score"], x["ticker"]), reverse=True)
        country_daily_picks[mkt] = daily_scored[:3]

        # 2) 이번 주(최근 5거래일) 후보: 5거래일 벤치마크 초과수익률(50%) + 5거래일 업종 방향(30%) + 유동성 보너스(20%)
        weekly_scored: List[Dict[str, Any]] = []
        for c in cands:
            if c.get("excess_5d") is None:
                continue
            sec_ex_5d = sector_5d_map.get(c["sector"], 0.0) or 0.0
            liq_ok = (c.get("avg_turnover_20d") or 0) > 0
            liq_bonus = 0.5 if liq_ok else 0.0
            weekly_score = safe_round(float(c["excess_5d"]) * 0.5 + float(sec_ex_5d) * 0.3 + liq_bonus, 2)
            weekly_scored.append(
                {
                    **c,
                    "sector_excess_5d": sec_ex_5d,
                    "weekly_relative_score": weekly_score,
                    "selection_reason": f"5거래일 시장대비 {fmt_num(c['excess_5d'], '%p', signed=True)}, 업종5D {fmt_num(sec_ex_5d, '%p', signed=True)}",
                }
            )
        weekly_scored.sort(key=lambda x: (x["weekly_relative_score"], x["ticker"]), reverse=True)
        country_weekly_picks[mkt] = weekly_scored[:3]

    return {
        "matrix": matrix_rows,
        "sector_strong_top10": sector_strong_top,
        "sector_weak_bottom10": sector_weak_bottom,
        "country_daily_picks": country_daily_picks,
        "country_weekly_picks": country_weekly_picks,
    }


# ==============================================================================
# 9. 배당 워치리스트 분석 (COMMON_CORE 주간/월간 vs PREF_SPREAD 분리)
# ==============================================================================
def evaluate_dividend_watchlist(
    wl_info: Dict[str, Any],
    snapshots: Dict[str, Dict[str, Any]],
    bench_snapshots: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    fetched_at = datetime.now(UTC).isoformat()
    common_rows: List[Dict[str, Any]] = []
    pref_rows: List[Dict[str, Any]] = []

    for s in wl_info["stocks"]:
        tkr = s["ticker"]
        yf_tkr = s.get("yf_ticker") or (f"{tkr}.KS" if s.get("market") == "KR" else tkr)
        snap = snapshots.get(yf_tkr, {})
        mkt = s.get("market", "KR")
        bench_tkr = MARKET_BENCHMARK_MAP.get(mkt, "")
        bench_snap = bench_snapshots.get(bench_tkr, {})

        if s.get("track") == "PREF_SPREAD" or s.get("is_preferred"):
            # 우선주: 반드시 실제 parent_ticker 보통주와 직접 비교 (다른 우선주 대체 금지)
            parent_tkr = s.get("parent_ticker", "")
            parent_yf = f"{parent_tkr}.KS" if (mkt == "KR" and not parent_tkr.endswith((".KS", ".KQ"))) else parent_tkr
            p_snap = snapshots.get(parent_yf, {})

            pref_price = snap.get("display_price", {}).get("value")
            comm_price = p_snap.get("display_price", {}).get("value")
            pref_dy = snap.get("metrics", {}).get("div_yield", {}).get("value")
            comm_dy = p_snap.get("metrics", {}).get("div_yield", {}).get("value")

            if (
                snap.get("status") == "OBSERVED"
                and p_snap.get("status") == "OBSERVED"
                and pref_price is not None
                and comm_price is not None
                and comm_price > 0
                and snap.get("currency") == p_snap.get("currency")
            ):
                discount_pct = safe_round((1.0 - float(pref_price) / float(comm_price)) * 100.0, 2)
                yield_spread_pct = (
                    safe_round(float(pref_dy) - float(comm_dy), 2)
                    if (pref_dy is not None and comm_dy is not None)
                    else None
                )
                avg_vol = snap.get("metrics", {}).get("avg_vol_20d")
                liq_verified = avg_vol is not None and avg_vol >= 5000
                status = "OBSERVED"
                note = (
                    "보통주 대비 할인·배당 우위 관측(유동성·배당조건 추가 확인 필요 — 차익거래 단정 금지)"
                    if (discount_pct or 0) > 0
                    else "보통주 대비 할인 메리트 제한적"
                )
                if not liq_verified:
                    note += " [저유동성 주의]"
            else:
                discount_pct = None
                yield_spread_pct = None
                status = "UNAVAILABLE"
                note = "기준 보통주(parent_ticker) 시세 또는 통화 정합성 미확보 — 타 우선주 대체 금지"

            pref_rows.append(
                {
                    "ticker": tkr,
                    "name": s.get("name", tkr),
                    "parent_ticker": parent_tkr,
                    "parent_name": s.get("parent_name", parent_tkr),
                    "status": status,
                    "pref_price": pref_price,
                    "common_price": comm_price,
                    "discount_pct": discount_pct,
                    "pref_div_yield_pct": pref_dy,
                    "common_div_yield_pct": comm_dy,
                    "yield_spread_pct": yield_spread_pct,
                    "note": note,
                }
            )
            continue

        # COMMON_CORE 일반 배당주 트랙
        rets = snap.get("returns", {})
        b_rets = bench_snap.get("returns", {})
        ex_5d = compute_aligned_excess_return(rets.get("5D"), b_rets.get("5D"), fetched_at)
        metrics = snap.get("metrics", {})
        dy_obs = metrics.get("div_yield", {})
        dy_val = dy_obs.get("value")
        div_growth_status = metrics.get("div_growth_status", "UNVERIFIED")
        eval_profile = s.get("eval_profile", "GENERAL")

        # 배당성장 확인 여부: 단순히 양수 배당률만으로는 '배당성장 확인'이라 부르지 않음
        growth_verified = div_growth_status == "GROWING_VERIFIED"
        sustained_verified = div_growth_status in ("GROWING_VERIFIED", "MAINTAINED_VERIFIED")

        # 프로필별 월간 정량 점수 산출 (결측 시 데이터 충족률 명시)
        score_components: Dict[str, Optional[float]] = {
            "yield_score": None,
            "growth_score": None,
            "valuation_score": None,
            "quality_score": None,
        }
        available_parts = 0
        if dy_val is not None:
            score_components["yield_score"] = min(35.0, round(float(dy_val) * 5.0, 2))
            available_parts += 1
        if div_growth_status != "UNVERIFIED":
            score_components["growth_score"] = (
                25.0 if div_growth_status == "GROWING_VERIFIED" else (15.0 if div_growth_status == "MAINTAINED_VERIFIED" else 0.0)
            )
            available_parts += 1

        pe_use = metrics.get("trailing_pe")
        pbr_use = metrics.get("pbr")
        if eval_profile in ("FINANCIAL", "HOLDING"):
            if pbr_use is not None and pbr_use > 0:
                score_components["valuation_score"] = max(0.0, min(25.0, round((1.2 - min(pbr_use, 1.2)) * 25.0, 2)))
                available_parts += 1
        else:
            if pe_use is not None and pe_use > 0:
                score_components["valuation_score"] = max(0.0, min(25.0, round((20.0 - min(pe_use, 20.0)) * 1.5, 2)))
                available_parts += 1

        roe_use = metrics.get("roe_pct")
        if roe_use is not None:
            score_components["quality_score"] = max(0.0, min(15.0, round(min(max(roe_use, 0.0), 20.0) * 0.75, 2)))
            available_parts += 1

        completeness_pct = round(available_parts / 4.0 * 100.0, 1)
        monthly_score = (
            safe_round(sum(v for v in score_components.values() if v is not None), 2)
            if available_parts >= 2
            else None
        )

        common_rows.append(
            {
                "ticker": tkr,
                "yf_ticker": yf_tkr,
                "name": s.get("name", tkr),
                "market": mkt,
                "exchange": s.get("exchange", ""),
                "eval_profile": eval_profile,
                "status": snap.get("status", "UNAVAILABLE"),
                "price": snap.get("display_price", {}).get("value"),
                "currency": snap.get("currency"),
                "div_yield_pct": dy_val,
                "div_growth_status": div_growth_status,
                "growth_verified": growth_verified,
                "sustained_verified": sustained_verified,
                "trailing_pe": pe_use,
                "pbr": pbr_use,
                "roe_pct": roe_use,
                "ret_5d": rets.get("5D", {}).get("value"),
                "excess_5d": ex_5d.get("value"),
                "avg_vol_20d": metrics.get("avg_vol_20d"),
                "monthly_score": monthly_score,
                "data_completeness_pct": completeness_pct,
                "score_components": score_components,
            }
        )

    # 주간 TOP 5: 배당 지속성/성장 검증 통과 + 유동성 확보 후보 중 실제 5거래일 벤치마크 초과수익률 순
    weekly_eligible = [
        r
        for r in common_rows
        if r["status"] == "OBSERVED"
        and r["sustained_verified"]
        and (r["avg_vol_20d"] or 0) > 0
        and r["excess_5d"] is not None
    ]
    weekly_eligible.sort(key=lambda x: (x["excess_5d"], x["ticker"]), reverse=True)
    dividend_weekly_top5 = weekly_eligible[:5]

    # 월간 TOP 5: 배당성장·배당유지 이력 + 월간 정량 스코어 순 (배당삭감 감지 종목 제외)
    monthly_eligible = [
        r
        for r in common_rows
        if r["status"] == "OBSERVED"
        and r["div_growth_status"] != "CUT_DETECTED"
        and r["monthly_score"] is not None
    ]
    monthly_eligible.sort(key=lambda x: (x["monthly_score"], x["data_completeness_pct"], x["ticker"]), reverse=True)
    dividend_monthly_top5 = monthly_eligible[:5]

    return {
        "common_all": common_rows,
        "dividend_weekly_top5": dividend_weekly_top5,
        "dividend_monthly_top5": dividend_monthly_top5,
        "pref_spread_list": pref_rows,
    }


# ==============================================================================
# 10. 구루 4인 규칙 기반 판정 & 특징주 최종 감사표 (주목 / 제외 / 검증 대기)
# ==============================================================================
def evaluate_four_gurus_rules(
    ticker: str,
    name: str,
    snap: Dict[str, Any],
    dart_items: List[Dict[str, Any]],
) -> Dict[str, Any]:
    """
    버핏·멍거·단융핑·리루의 투자 원칙을 봇 자체의 정량 평가 규칙으로 산출.
    데이터가 없으면 PASS로 추정하지 않고 '근거 부족(INSUFFICIENT_DATA)'으로 분류.
    """
    m = snap.get("metrics", {})
    roe = m.get("roe_pct")
    pe = m.get("trailing_pe")
    pbr = m.get("pbr")
    dy = m.get("div_yield", {}).get("value")
    red_flags = [d for d in dart_items if d.get("title_signal") == "RED_FLAG"]

    # 1) 버핏 관점: ROE >= 12% & 적정 PER <= 18
    if roe is None or pe is None:
        buffett = {"verdict": "근거 부족", "rule": "ROE>=12% & PER<=18", "fields": ["roe_pct", "trailing_pe"]}
    elif roe >= 12.0 and 0 < pe <= 18.0:
        buffett = {"verdict": "통과", "rule": f"ROE {roe}%>=12% & PER {pe}<=18", "fields": ["roe_pct", "trailing_pe"]}
    else:
        buffett = {"verdict": "미충족", "rule": f"ROE {roe}% / PER {pe}", "fields": ["roe_pct", "trailing_pe"]}

    # 2) 멍거 관점: 희석/지배구조 Red Flag 0건 & ROE >= 10%
    if red_flags:
        munger = {"verdict": "미충족", "rule": f"위험공시 {len(red_flags)}건 탐지", "fields": ["dart_red_flags"]}
    elif roe is None:
        munger = {"verdict": "근거 부족", "rule": "무희석 & ROE>=10%", "fields": ["roe_pct", "dart_red_flags"]}
    elif roe >= 10.0:
        munger = {"verdict": "통과", "rule": f"무희석 & ROE {roe}%>=10%", "fields": ["roe_pct", "dart_red_flags"]}
    else:
        munger = {"verdict": "미충족", "rule": f"ROE {roe}%<10%", "fields": ["roe_pct"]}

    # 3) 단융핑 관점: 주주환원(배당수익률 >= 3% 또는 자사주/소각 후보 공시) & 희석 없음
    has_buyback_cand = any(d.get("event_type") == "SHARE_CANCELLATION" for d in dart_items)
    if red_flags:
        duan = {"verdict": "미충족", "rule": "희석화 공시 탐지", "fields": ["dart_red_flags"]}
    elif dy is None and not has_buyback_cand:
        duan = {"verdict": "근거 부족", "rule": "배당수익률>=3% 또는 소각공시", "fields": ["div_yield"]}
    elif (dy is not None and dy >= 3.0) or has_buyback_cand:
        duan = {"verdict": "통과", "rule": f"배당 {fmt_num(dy, '%')} / 소각후보={has_buyback_cand}", "fields": ["div_yield", "dart_items"]}
    else:
        duan = {"verdict": "미충족", "rule": f"배당 {fmt_num(dy, '%')}<3%", "fields": ["div_yield"]}

    # 4) 리루 관점: 하방 안전마진 (PBR <= 0.85 또는 PER <= 10)
    if pbr is None and pe is None:
        lilu = {"verdict": "근거 부족", "rule": "PBR<=0.85 또는 PER<=10", "fields": ["pbr", "trailing_pe"]}
    elif (pbr is not None and 0 < pbr <= 0.85) or (pe is not None and 0 < pe <= 10.0):
        lilu = {"verdict": "통과", "rule": f"PBR {fmt_num(pbr)} / PER {fmt_num(pe)}", "fields": ["pbr", "trailing_pe"]}
    else:
        lilu = {"verdict": "미충족", "rule": f"PBR {fmt_num(pbr)} / PER {fmt_num(pe)}", "fields": ["pbr", "trailing_pe"]}

    return {
        "ticker": ticker,
        "name": name,
        "buffett": buffett,
        "munger": munger,
        "duan": duan,
        "lilu": lilu,
    }


def build_spotlight_audit(
    dart_radar: Dict[str, Any],
    sec_radar: Dict[str, Any],
    snapshots: Dict[str, Dict[str, Any]],
) -> List[Dict[str, Any]]:
    """
    특징주 최종 감사표: 주목 / 제외 / 검증 대기 3분류.
    - 보유 종목을 후보 표에서 제외하는 것과 매도 지시를 혼동하지 않도록 명시.
    """
    audit_rows: List[Dict[str, Any]] = []

    # 1) DART 탐지 후보 점검
    seen_dart = set()
    for d in dart_radar.get("all_items", []):
        tkr = d["ticker"]
        if tkr in seen_dart:
            continue
        if d["title_signal"] not in ("CANDIDATE_POSITIVE", "CANDIDATE_SPECIAL", "RED_FLAG", "CAUTION"):
            continue
        seen_dart.add(tkr)

        yf_tkr = CORE_WATCH_UNIVERSE.get(tkr, {}).get("yf_ticker") or f"{tkr}.KS"
        snap = snapshots.get(yf_tkr, {})
        has_quote = snap.get("status") == "OBSERVED"

        if d["title_signal"] in ("RED_FLAG", "CAUTION"):
            bucket = "제외"
            reason = f"{d['evidence']} ({d['report_nm']})"
            counter = "실제 재무개선 여부 별도 확인 필요"
            next_check = "공시 원문 세부 조건 확인"
        elif d["verification_status"] == "TITLE_DETECTED_ONLY" or not has_quote:
            bucket = "검증 대기"
            reason = f"{d['evidence']} | 시세확보={has_quote}"
            counter = "제목만 탐지되어 실질 주주가치 제고 효과 미확정"
            next_check = "DART 원문(비율·금액·일정) 및 거래대금 확인"
        else:
            bucket = "주목"
            reason = f"{d['report_nm']} ({d['rcept_dt']})"
            counter = "단기 이벤트 소멸 리스크"
            next_check = "분할 진입가 및 배당기준일 점검"

        audit_rows.append(
            {
                "candidate_id": f"KR:{tkr}",
                "ticker": tkr,
                "name": d["corp_name"],
                "market": "KR",
                "portfolio_tag": d["portfolio_tag"],
                "bucket": bucket,
                "reason": reason,
                "counter_signal": counter,
                "next_check": next_check,
                "doc_id": d["rcept_no"],
                "evidence_fields": ["rcept_no", "report_nm", "verification_status"],
            }
        )

    # 2) SEC 검증 대기 항목 반영
    for p in sec_radar.get("pending_docs", [])[:5]:
        acc = p.get("accession_number", "UNKNOWN")
        audit_rows.append(
            {
                "candidate_id": f"US_PENDING:{acc}",
                "ticker": "UNMAPPED",
                "name": p.get("title", "SEC Filing")[:40],
                "market": "US",
                "portfolio_tag": "미매핑",
                "bucket": "검증 대기",
                "reason": f"SEC 검증 대기 ({p.get('pending_reason')})",
                "counter_signal": "대상 발행사·원문 링크 미확정",
                "next_check": "Subject CIK 및 원문 URL 확인",
                "doc_id": acc,
                "evidence_fields": ["accession_number", "pending_reason"],
            }
        )

    return audit_rows


# ==============================================================================
# 11. AI 해설 검증 가드 (원장 기반 참조 무결성 검증)
# ==============================================================================
def generate_verified_ai_commentary(
    ledger: Dict[str, Any],
    gemini_api_key: str,
    dry_run: bool,
) -> Dict[str, Any]:
    """
    AI는 표나 종목 수치를 다시 쓰지 않고 candidate_id, reason_code, evidence_fields만 반환.
    존재하지 않는 candidate_id, doc_id, 또는 UNAVAILABLE 필드를 인용한 항목은 Python이 즉시 폐기.
    """
    if dry_run or not gemini_api_key:
        return {
            "status": "SKIPPED_DRY_RUN" if dry_run else "SKIPPED_NO_API_KEY",
            "accepted_items": [],
            "discarded_items": [],
        }

    valid_candidates = {row["candidate_id"]: row for row in ledger.get("spotlight_audit", [])}
    if not valid_candidates:
        return {"status": "NO_CANDIDATES", "accepted_items": [], "discarded_items": []}

    try:
        from google import genai

        client = genai.Client(api_key=gemini_api_key)
        prompt = (
            "다음 검증된 감사 후보 원장 JSON만 근거로 각 후보에 대한 짧은 해석 메모를 JSON 배열로 반환하라.\n"
            "반드시 각 원소에 candidate_id, reason_code, evidence_fields(리스트), note(한 문장) 키만 포함하라.\n"
            "원장에 없는 수치나 공시를 절대 지어내지 마라.\n"
            f"원장 데이터: {json.dumps(list(valid_candidates.values()), ensure_ascii=False)}"
        )
        resp = client.models.generate_content(model="gemini-2.5-flash", contents=prompt)
        raw_txt = (resp.text or "").strip()
        json_match = re.search(r"\[.*\]", raw_txt, re.DOTALL)
        parsed = json.loads(json_match.group(0)) if json_match else []
    except Exception as exc:
        return {"status": f"AI_FALLBACK_ERROR:{type(exc).__name__}", "accepted_items": [], "discarded_items": []}

    accepted: List[Dict[str, Any]] = []
    discarded: List[Dict[str, Any]] = []

    for item in parsed if isinstance(parsed, list) else []:
        cid = str(item.get("candidate_id") or "")
        ev_fields = item.get("evidence_fields") or []
        if cid not in valid_candidates:
            discarded.append({"item": item, "discard_reason": "UNKNOWN_CANDIDATE_ID"})
            continue
        allowed_fields = set(valid_candidates[cid].get("evidence_fields", []))
        if not isinstance(ev_fields, list) or not set(ev_fields).issubset(allowed_fields):
            discarded.append({"item": item, "discard_reason": "UNVERIFIED_EVIDENCE_FIELDS"})
            continue
        accepted.append(item)

    return {
        "status": "VERIFIED",
        "accepted_items": accepted,
        "discarded_items": discarded,
    }


# ==============================================================================
# 12. Python 직접 렌더링 (Markdown & HTML 리포트)
# ==============================================================================
def render_markdown_report(ledger: Dict[str, Any]) -> str:
    meta = ledger["meta"]
    wl = ledger["watchlist_validation"]
    macro = ledger["macro"]
    dart = ledger["dart_radar"]
    sec = ledger["sec_radar"]
    sec_mat = ledger["sector_and_country"]
    div_res = ledger["dividend_analysis"]

    lines: List[str] = [
        f"# AI Berkshire 정밀 감사 리포트 ({meta['generated_at']})",
        "",
        "## 0. 실행 메타데이터 및 데이터 정합성 상태",
        f"- **Run ID:** `{meta['run_id']}` | **Commit:** `{meta['commit_sha']}` | **DRY_RUN:** `{meta['dry_run']}`",
        f"- **점수/수익률 버전:** `{meta['score_version']}` / `{meta['return_version']}`",
        f"- **워치리스트:** `{wl['filename']}` (Hash: `{wl['watchlist_hash']}`, Mode: `{wl['source_mode']}`, Valid: `{wl['header_valid']}`)",
        f"- **DART 수집 상태:** {dart['status']} (미확인 범위: {dart['unverified_range']})",
        f"- **SEC 수집 상태:** {sec['status_message']}",
        "",
        "## 1. 공식 FRED 거시지표 (가상 대체 수치 미사용 · STALE/UNAVAILABLE 구분)",
        f"- **거시 판단 상태:** `{macro['commentary_status']}` — {macro['commentary_note']}",
        "",
        "| 지표 코드 | 지표명 | 최신값 | 관측일 | 상태 | 1D | 1W | 1M | 6M |",
        "|---|---|---:|---|---|---:|---:|---:|---:|",
    ]
    for ind in macro["indicators"]:
        lat = ind["latest"]
        lines.append(
            f"| {ind['id']} | {ind['name']} | {fmt_num(lat['value'], '', 3)} | {lat['observed_at'] or 'N/A'} | {lat['status']} ({lat['reason_code']}) | "
            f"{fmt_num(ind['chg_1d'], '', 3, True)} | {fmt_num(ind['chg_1w'], '', 3, True)} | {fmt_num(ind['chg_1m'], '', 3, True)} | {fmt_num(ind['chg_6m'], '', 3, True)} |"
        )

    lines.extend(
        [
            "",
            "## 2. 코어·관찰 유니버스 점검 (기준 비중 표기 · 보유 상태 충돌 감시)",
            "| 티커 | 종목명 | 전략역할 | 실제보유 | 기준비중 | 현재가 | 1D(%) | 5D(%) | 1M(%) | 배당률(%) | 상태 |",
            "|---|---|---|---|---:|---:|---:|---:|---:|---:|---|",
        ]
    )
    for row in ledger["core_watch_rows"]:
        lines.append(
            f"| {row['ticker']} | {row['name']} | {row['strategy_role']} | {row['actual_held']} | {row['reference_weight_pct']}% | "
            f"{fmt_num(row['price'], '', 0)} | {fmt_num(row['ret_1d'], '%', 2, True)} | {fmt_num(row['ret_5d'], '%', 2, True)} | "
            f"{fmt_num(row['ret_1m'], '%', 2, True)} | {fmt_num(row['div_yield_pct'], '%')} | {row['status']} |"
        )

    if wl["holding_conflicts"]:
        lines.append("")
        lines.append("### ⚠️ 보유 상태 확인 필요 항목")
        for c in wl["holding_conflicts"]:
            lines.append(
                f"- `{c['ticker']}` {c['name']}: 워치리스트(`is_held={c['watchlist_is_held']}`) vs 마스터(`actual_held={c['master_actual_held']}`) → **{c['status']}**"
            )

    dart_title = (
        "## 3. DART 공시 레이더 (부분 수집 결과 — 전체 Top 5 아님)"
        if dart["coverage_status"] == "PARTIAL"
        else "## 3. DART 공시 레이더 (제목 탐지와 검증 가점 분리)"
    )
    lines.extend(
        [
            "",
            dart_title,
            "| 접수일 | 티커 | 기업명 | 구분 | 공시명 | 단계/발행주체 | 검증가점 | 근거 |",
            "|---|---|---|---|---|---|---:|---|",
        ]
    )
    for d in dart["weekly"][:15]:
        lines.append(
            f"| {d['rcept_dt']} | {d['ticker']} | {d['corp_name']} | {d['portfolio_tag']} | {d['report_nm']} | "
            f"{d['stage']} ({d['issuer_scope']}) | {d['catalyst_verified_score']} | {d['evidence']} |"
        )
    if not dart["weekly"]:
        lines.append("| - | - | - | - | 해당 기간 후보 공시 0건 또는 미수집 | - | 0 | - |")

    lines.extend(
        [
            "",
            "## 4. SEC EDGAR 기간별 발행사 이벤트 묶음 (일간 / 주간 / 월간)",
            f"- **일간(당일 ET) 발행사 수:** {len(sec['daily'])}개 | **주간(7일):** {len(sec['weekly'])}개 | **월간(30일):** {len(sec['monthly'])}개 | **검증 대기:** {len(sec['pending_docs'])}건",
            "| 티커 | 기업명 | 최신접수일 | 최신서식 | 묶음문서수 | 수집원 |",
            "|---|---|---|---|---:|---|",
        ]
    )
    for g in sec["weekly"][:10]:
        srcs = ",".join(g["documents"][0]["sources"]) if g["documents"] else "-"
        lines.append(
            f"| {g['ticker']} | {g['company_name']} | {g['latest_filed_date']} | {g['latest_form']} | {g['doc_count']} | {srcs} |"
        )
    if not sec["weekly"]:
        lines.append(f"| - | - | - | {sec['status_message']} | 0 | - |")

    lines.extend(
        [
            "",
            "## 5. 30업종 강세 TOP10 / 약세 BOTTOM10 (정렬 기준: 1개월 벤치마크 초과수익률)",
            "### 강세 업종 (1M 초과수익률 상위)",
            "| 업종 | 유효시장수 | 1M 초과수익 | 5D 초과수익 | 1D 초과수익 | 절대상승시장비율 | 벤치마크초과비율 | 국면판정 |",
            "|---|---:|---:|---:|---:|---:|---:|---|",
        ]
    )
    for s in sec_mat["sector_strong_top10"]:
        lines.append(
            f"| {s['sector']} | {s['valid_markets']} | {fmt_num(s['avg_excess_1m'], '%p', 2, True)} | {fmt_num(s['avg_excess_5d'], '%p', 2, True)} | "
            f"{fmt_num(s['avg_excess_1d'], '%p', 2, True)} | {fmt_num(s['abs_up_ratio_pct'], '%', 1)} | {fmt_num(s['beat_bench_ratio_pct'], '%', 1)} | {s['regime_label']} |"
        )

    lines.extend(
        [
            "",
            "### 약세 업종 (1M 초과수익률 하위)",
            "| 업종 | 유효시장수 | 1M 초과수익 | 5D 초과수익 | 1D 초과수익 | 절대상승시장비율 | 벤치마크초과비율 | 국면판정 |",
            "|---|---:|---:|---:|---:|---:|---:|---|",
        ]
    )
    for s in sec_mat["sector_weak_bottom10"]:
        lines.append(
            f"| {s['sector']} | {s['valid_markets']} | {fmt_num(s['avg_excess_1m'], '%p', 2, True)} | {fmt_num(s['avg_excess_5d'], '%p', 2, True)} | "
            f"{fmt_num(s['avg_excess_1d'], '%p', 2, True)} | {fmt_num(s['abs_up_ratio_pct'], '%', 1)} | {fmt_num(s['beat_bench_ratio_pct'], '%', 1)} | {s['regime_label']} |"
        )

    lines.extend(
        [
            "",
            "## 6. 배당 워치리스트 선별 (COMMON_CORE 주간/월간 vs PREF_SPREAD 분리)",
            "### 6-1. 주간 배당주 TOP 5 (배당지속성 검증 + 최근 5거래일 벤치마크 초과수익률 순)",
            "| 티커 | 종목명 | 시장 | 배당률(%) | 배당이력상태 | 5D 수익(%) | 5D 초과(%p) |",
            "|---|---|---|---:|---|---:|---:|",
        ]
    )
    for r in div_res["dividend_weekly_top5"]:
        lines.append(
            f"| {r['ticker']} | {r['name']} | {r['market']} | {fmt_num(r['div_yield_pct'], '%')} | {r['div_growth_status']} | "
            f"{fmt_num(r['ret_5d'], '%', 2, True)} | {fmt_num(r['excess_5d'], '%p', 2, True)} |"
        )

    lines.extend(
        [
            "",
            "### 6-2. 월간 배당주 TOP 5 (배당성장/유지 이력 + 프로필 밸류에이션 정량 스코어 순)",
            "| 티커 | 종목명 | 프로필 | 배당률(%) | 배당이력상태 | 월간점수 | 데이터충족률 |",
            "|---|---|---|---:|---|---:|---:|",
        ]
    )
    for r in div_res["dividend_monthly_top5"]:
        lines.append(
            f"| {r['ticker']} | {r['name']} | {r['eval_profile']} | {fmt_num(r['div_yield_pct'], '%')} | {r['div_growth_status']} | "
            f"{fmt_num(r['monthly_score'])} | {fmt_num(r['data_completeness_pct'], '%', 1)} |"
        )

    lines.extend(
        [
            "",
            "### 6-3. 우선주 스프레드 추적 (PREF_SPREAD — 일반 배당성장 랭킹과 분리)",
            "| 우선주 | 종목명 | 기준보통주 | 우선주가 | 보통주가 | 주가할인율(%) | 배당스프레드(%p) | 비고 |",
            "|---|---|---|---:|---:|---:|---:|---|",
        ]
    )
    for p in div_res["pref_spread_list"]:
        lines.append(
            f"| {p['ticker']} | {p['name']} | {p['parent_ticker']}({p['parent_name']}) | {fmt_num(p['pref_price'], '', 0)} | {fmt_num(p['common_price'], '', 0)} | "
            f"{fmt_num(p['discount_pct'], '%')} | {fmt_num(p['yield_spread_pct'], '%p', 2, True)} | {p['note']} |"
        )

    lines.extend(
        [
            "",
            "## 7. 특징주 최종 감사표 (주목 / 제외 / 검증 대기)",
            "| 후보ID | 종목명 | 분류 | 보유구분 | 근거 | 반대신호 | 추가확인항목 |",
            "|---|---|---|---|---|---|---|",
        ]
    )
    for a in ledger["spotlight_audit"][:20]:
        lines.append(
            f"| {a['candidate_id']} | {a['name']} | **{a['bucket']}** | {a['portfolio_tag']} | {a['reason']} | {a['counter_signal']} | {a['next_check']} |"
        )

    return "\n".join(lines)


def render_html_report(md_text: str, meta: Dict[str, Any]) -> str:
    escaped = (
        md_text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
    )
    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8" />
<title>AI Berkshire 감사 리포트 ({meta['run_id']})</title>
<style>
  body {{ font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; line-height: 1.55; color: #111827; max-width: 1120px; margin: 24px auto; padding: 0 20px; }}
  .badge {{ display: inline-block; padding: 3px 10px; border-radius: 999px; font-size: 12px; font-weight: 600; background: #eff6ff; color: #1d4ed8; border: 1px solid #bfdbfe; }}
  pre {{ white-space: pre-wrap; word-break: break-word; background: #f8fafc; padding: 18px; border-radius: 10px; border: 1px solid #e2e8f0; font-size: 13px; }}
</style>
</head>
<body>
  <div><span class="badge">Run ID: {meta['run_id']} | Score: {meta['score_version']} | DRY_RUN: {meta['dry_run']}</span></div>
  <pre>{escaped}</pre>
</body>
</html>
"""


# ==============================================================================
# 13. 메인 오케스트레이터 & 멱등성 배포 제어
# ==============================================================================
def run_pipeline(dry_run: bool = False) -> Dict[str, Any]:
    run_id = os.getenv("GITHUB_RUN_ID", "").strip() or NOW_KST.strftime("%Y%m%d_%H%M%S")
    commit_sha = get_git_commit_sha()
    logger = setup_logger(run_id)
    logger.info(f"🚀 AI Berkshire Pipeline 시작 (run_id={run_id}, commit={commit_sha}, dry_run={dry_run})")

    session = requests.Session()
    dart_api_key = os.getenv("DART_API_KEY", "").strip()
    gemini_api_key = os.getenv("GEMINI_API_KEY", "").strip()
    naver_email = os.getenv("NAVER_EMAIL", "pakjuny@naver.com").strip()
    naver_app_pass = os.getenv("NAVER_APP_PASS", "").strip()
    google_doc_id = os.getenv("GOOGLE_DOC_ID", "").strip()

    # 1) 워치리스트 검증
    wl_info = load_and_validate_watchlist("dividend_growth_watchlist.json")
    logger.info(f"[1/6] 워치리스트 로드 완료: mode={wl_info['source_mode']}, valid={wl_info['header_valid']}, count={wl_info['stats']['total']}")

    # 2) 공식 FRED 거시지표
    macro_data = collect_fred_macro(session)
    logger.info(f"[2/6] FRED 거시지표 완료: status={macro_data['commentary_status']}, degraded={macro_data['degraded_count']}")

    # 3) 수집 대상 전체 티커 목록 구성 (코어/관찰 + 10 ETF + 30x8 매트릭스 + 워치리스트 + 우선주 모회사)
    equity_targets: Dict[str, bool] = {}  # yf_ticker -> is_etf
    for etf in REGION_ETFS:
        equity_targets[etf["ticker"]] = True
    for meta in CORE_WATCH_UNIVERSE.values():
        equity_targets[meta["yf_ticker"]] = False
    for markets in SECTOR_30_MATRIX.values():
        for spec in markets.values():
            if spec and spec.get("ticker"):
                equity_targets[spec["ticker"]] = False
    for s in wl_info["stocks"]:
        mkt = s.get("market", "KR")
        tkr = s["ticker"]
        yf_tkr = s.get("yf_ticker") or (f"{tkr}.KS" if mkt == "KR" else tkr)
        equity_targets[yf_tkr] = False
        if s.get("is_preferred") or s.get("track") == "PREF_SPREAD":
            p_tkr = s.get("parent_ticker", "")
            if p_tkr:
                p_yf = f"{p_tkr}.KS" if (mkt == "KR" and not p_tkr.endswith((".KS", ".KQ"))) else p_tkr
                equity_targets[p_yf] = False

    snapshots: Dict[str, Dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        fut_map = {ex.submit(fetch_yf_equity_snapshot, tkr, is_etf): tkr for tkr, is_etf in equity_targets.items()}
        for fut in as_completed(fut_map):
            tkr = fut_map[fut]
            snapshots[tkr] = fut.result()

    bench_snapshots = {etf["ticker"]: snapshots.get(etf["ticker"], {}) for etf in REGION_ETFS}
    logger.info(f"[3/6] 시세·수익률 스냅샷 완료: 총 {len(snapshots)}개 티커")

    # 4) DART & SEC 레이더
    dart_radar = collect_dart_radar(session, dart_api_key)
    sec_radar = collect_sec_radar(session)
    logger.info(f"[4/6] 공시 레이더 완료: DART={dart_radar['coverage_status']}, SEC={sec_radar['overall_status']}")

    # 5) 30x8 업종 · 국가별 일간/주간 · 배당 워치리스트 · 코어/구루/특징주 감사
    sector_and_country = analyze_sector_matrix_and_country_picks(snapshots, bench_snapshots)
    dividend_analysis = evaluate_dividend_watchlist(wl_info, snapshots, bench_snapshots)

    core_watch_rows: List[Dict[str, Any]] = []
    guru_audits: List[Dict[str, Any]] = []
    for sc, meta in CORE_WATCH_UNIVERSE.items():
        snap = snapshots.get(meta["yf_ticker"], {})
        rets = snap.get("returns", {})
        sc_dart = [d for d in dart_radar.get("all_items", []) if d["ticker"] == sc]
        core_watch_rows.append(
            {
                "ticker": sc,
                "name": meta["name"],
                "strategy_role": meta["strategy_role"],
                "actual_held": meta["actual_held"],
                "account_scope": meta["account_scope"],
                "reference_weight_pct": meta["reference_weight_pct"],
                "target_band": meta["target_band"],
                "status": snap.get("status", "UNAVAILABLE"),
                "price": snap.get("display_price", {}).get("value"),
                "ret_1d": rets.get("1D", {}).get("value"),
                "ret_5d": rets.get("5D", {}).get("value"),
                "ret_1m": rets.get("1M", {}).get("value"),
                "div_yield_pct": snap.get("metrics", {}).get("div_yield", {}).get("value"),
            }
        )
        guru_audits.append(evaluate_four_gurus_rules(sc, meta["name"], snap, sc_dart))

    spotlight_audit = build_spotlight_audit(dart_radar, sec_radar, snapshots)

    data_asof = NOW_KST.strftime("%Y-%m-%d %H:%M:%S KST")
    meta_block = {
        "run_id": run_id,
        "commit_sha": commit_sha,
        "schema_version": SCHEMA_VERSION,
        "score_version": SCORE_VERSION,
        "return_version": RETURN_VERSION,
        "generated_at": data_asof,
        "data_asof": data_asof,
        "dry_run": dry_run,
        "watchlist_hash": wl_info["watchlist_hash"],
    }

    ledger: Dict[str, Any] = {
        "meta": meta_block,
        "watchlist_validation": wl_info,
        "macro": macro_data,
        "core_watch_rows": core_watch_rows,
        "dart_radar": dart_radar,
        "sec_radar": sec_radar,
        "sector_and_country": sector_and_country,
        "dividend_analysis": dividend_analysis,
        "guru_audits": guru_audits,
        "spotlight_audit": spotlight_audit,
    }

    ai_commentary = generate_verified_ai_commentary(ledger, gemini_api_key, dry_run=dry_run)
    ledger["ai_commentary"] = ai_commentary

    # 6) 원장·리포트 저장 및 DRY_RUN / 멱등성 배포 제어
    ledger_path = REPORTS_DIR / f"ledger_{run_id}.json"
    md_path = REPORTS_DIR / f"report_{run_id}.md"
    html_path = REPORTS_DIR / f"report_{run_id}.html"
    state_path = REPORTS_DIR / "latest_state.json"

    md_text = render_markdown_report(ledger)
    html_text = render_html_report(md_text, meta_block)

    ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2), encoding="utf-8")
    md_path.write_text(md_text, encoding="utf-8")
    html_path.write_text(html_text, encoding="utf-8")

    # 멱등성 키(동일 날짜·해시 재시도 시 중복 발송 방지)
    delivery_id = hashlib.sha256(f"{TODAY_KST_STR}:{wl_info['watchlist_hash']}:{commit_sha}".encode("utf-8")).hexdigest()[:16]
    prev_state: Dict[str, Any] = {}
    if state_path.exists():
        try:
            prev_state = json.loads(state_path.read_text(encoding="utf-8"))
        except Exception:
            prev_state = {}

    already_sent_same = prev_state.get("delivery_id") == delivery_id and prev_state.get("email_sent") is True
    already_docs_same = prev_state.get("delivery_id") == delivery_id and prev_state.get("docs_written") is True

    email_sent = False
    docs_written = False
    rank_state_updated = False

    if dry_run:
        logger.info("🛡️ DRY_RUN 활성화: 외부 메일 발송, Google Docs 쓰기, 랭킹 상태 갱신을 모두 생략합니다.")
    else:
        # 네이버 메일 발송
        if already_sent_same:
            email_sent = True
            logger.info(f"ℹ️ 동일 delivery_id({delivery_id}) 메일 이미 발송 완료 — 중복 발송 생략")
        elif naver_app_pass:
            try:
                msg = MIMEMultipart("alternative")
                msg["Subject"] = f"[AI Berkshire v8.0] 정밀 감사 리포트 ({TODAY_ISO} | Run {run_id})"
                msg["From"] = naver_email
                msg["To"] = naver_email
                msg.attach(MIMEText(md_text, "plain", "utf-8"))
                msg.attach(MIMEText(html_text, "html", "utf-8"))
                with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as srv:
                    srv.login(naver_email, naver_app_pass)
                    srv.sendmail(naver_email, [naver_email], msg.as_string())
                email_sent = True
                logger.info(f"✅ 네이버 메일 발송 완료 -> {naver_email}")
            except Exception as exc:
                logger.error(f"❌ 네이버 메일 발송 실패: {type(exc).__name__}")

        # Google Docs 동기화
        if already_docs_same:
            docs_written = True
        elif google_doc_id:
            try:
                from googleapiclient.discovery import build

                if os.getenv("GCP_SA_JSON"):
                    from google.oauth2 import service_account

                    creds = service_account.Credentials.from_service_account_info(
                        json.loads(os.environ["GCP_SA_JSON"]),
                        scopes=["https://www.googleapis.com/auth/documents"],
                    )
                    docs_svc = build("docs", "v1", credentials=creds)
                else:
                    docs_svc = build("docs", "v1")
                doc = docs_svc.documents().get(documentId=google_doc_id).execute()
                content_list = doc.get("body", {}).get("content") or []
                end_idx = content_list[-1].get("endIndex", 1) if content_list else 1
                reqs = []
                if end_idx > 2:
                    reqs.append({"deleteContentRange": {"range": {"startIndex": 1, "endIndex": end_idx - 1}}})
                reqs.append({"insertText": {"location": {"index": 1}, "text": md_text}})
                docs_svc.documents().batchUpdate(documentId=google_doc_id, body={"requests": reqs}).execute()
                docs_written = True
                logger.info("✅ Google Docs 동기화 완료")
            except Exception as exc:
                logger.error(f"❌ Google Docs 동기화 실패: {type(exc).__name__}")

        # 정식 랭킹 상태 갱신 (워치리스트 무결성 통과 시에만 허용)
        if wl_info["allow_rank_state_update"]:
            rank_path = REPORTS_DIR / "prev_dividend_rank.json"
            rank_payload = {
                "updated_at": data_asof,
                "run_id": run_id,
                "watchlist_hash": wl_info["watchlist_hash"],
                "weekly_top5": [r["ticker"] for r in dividend_analysis["dividend_weekly_top5"]],
                "monthly_top5": [r["ticker"] for r in dividend_analysis["dividend_monthly_top5"]],
            }
            rank_path.write_text(json.dumps(rank_payload, ensure_ascii=False, indent=2), encoding="utf-8")
            rank_state_updated = True

    state_payload = {
        "run_id": run_id,
        "delivery_id": delivery_id,
        "dry_run": dry_run,
        "data_validated": wl_info["header_valid"],
        "report_saved": True,
        "email_sent": email_sent,
        "docs_written": docs_written,
        "rank_state_updated": rank_state_updated,
        "artifacts": {
            "ledger": str(ledger_path),
            "markdown": str(md_path),
            "html": str(html_path),
        },
    }
    state_path.write_text(json.dumps(state_payload, ensure_ascii=False, indent=2), encoding="utf-8")
    logger.info(f"✅ 파이프라인 종료: {json.dumps(state_payload, ensure_ascii=False)}")
    return state_payload


def main() -> None:
    parser = argparse.ArgumentParser(description="AI Berkshire Global Audit Bot v8.0")
    parser.add_argument("--dry-run", action="store_true", help="외부 발송·Docs·랭킹상태 갱신을 차단하고 로컬 산출물만 생성")
    args = parser.parse_args()
    env_dry = os.getenv("DRY_RUN", "false").strip().lower() in ("1", "true", "yes")
    run_pipeline(dry_run=(args.dry_run or env_dry))


if __name__ == "__main__":
    main()
