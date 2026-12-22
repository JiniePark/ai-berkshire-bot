import os
import json
import time
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta

import numpy as np
import pandas as pd
import requests

try:
    import OpenDartReader as _odr
    OpenDartReader = _odr if callable(_odr) else getattr(_odr, "OpenDartReader")
except ImportError:
    from opendartreader import OpenDartReader


def load_config(path: str = "prob_engine/config.json") -> dict:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def init_dart():
    api_key = os.environ.get("DART_API_KEY", "").strip()
    if not api_key:
        raise ValueError("환경변수 DART_API_KEY가 설정되지 않았습니다.")
    return OpenDartReader(api_key)


def fetch_disclosures(dart, start_date: str, end_date: str) -> pd.DataFrame:
    """지정 기간의 상장사(6자리 종목코드) 전체 공시를 수집합니다."""
    cur = datetime.strptime(start_date, "%Y-%m-%d")
    end = datetime.strptime(end_date, "%Y-%m-%d")
    chunks = []

    while cur <= end:
        win_end = min(cur + timedelta(days=89), end)
        s_str = cur.strftime("%Y-%m-%d")
        e_str = win_end.strftime("%Y-%m-%d")
        try:
            df = dart.list(start=s_str, end=e_str)
            if df is not None and not df.empty:
                df["stock_code"] = df["stock_code"].fillna("").astype(str).str.strip()
                listed = df[df["stock_code"].str.len() == 6].copy()
                if not listed.empty:
                    chunks.append(listed)
        except Exception as e:
            print(f"[WARN] 공시 수집 지연 ({s_str}~{e_str}): {e}")
        cur = win_end + timedelta(days=1)
        time.sleep(0.3)

    if not chunks:
        return pd.DataFrame(columns=["rcept_no", "rcept_dt", "corp_name", "stock_code", "report_nm"])

    out = pd.concat(chunks, ignore_index=True)
    out = out.drop_duplicates(subset=["rcept_no"]).sort_values("rcept_dt")
    return out


def _fetch_naver_daily(code: str, start_date: str, end_date: str, is_index: bool = False) -> pd.DataFrame:
    """네이버 금융 차트 API(fchart)로 일봉/지수 OHLCV를 조회합니다."""
    s_dt = start_date.replace("-", "")
    e_dt = end_date.replace("-", "")
    symbol = "KOSPI" if is_index else str(code).zfill(6)
    url = (
        "https://fchart.stock.naver.com/sise.nhn"
        f"?symbol={symbol}&timeframe=day&startTime={s_dt}&endTime={e_dt}&requestType=0"
    )
    try:
        resp = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=15)
        resp.raise_for_status()
        root = ET.fromstring(resp.text)
        rows = []
        for item in root.findall(".//item"):
            data = (item.attrib.get("data") or "").split("|")
            if len(data) >= 6:
                raw_dt = data[0].strip()
                if len(raw_dt) != 8:
                    continue
                dt = f"{raw_dt[:4]}-{raw_dt[4:6]}-{raw_dt[6:8]}"
                rows.append({
                    "date": dt,
                    "Open": float(data[1]),
                    "High": float(data[2]),
                    "Low": float(data[3]),
                    "Close": float(data[4]),
                    "Volume": float(data[5]),
                })
        if not rows:
            return pd.DataFrame()
        df = pd.DataFrame(rows).sort_values("date").drop_duplicates("date")
        return df[(df["date"] >= start_date) & (df["date"] <= end_date)].reset_index(drop=True)
    except Exception as e:
        print(f"[WARN] 네이버 일봉 조회 실패 ({symbol}): {e}")
        return pd.DataFrame()


def fetch_market_regime(start_date: str, end_date: str, cfg: dict) -> pd.DataFrame:
    """KOSPI 지수 이격도를 기준으로 일별 시황 국면(BULL/NEUTRAL/BEAR)을 판정합니다."""
    mr_cfg = cfg["market_regime"]
    short_ma = mr_cfg["short_ma"]
    long_ma = mr_cfg["long_ma"]
    bull_gap = mr_cfg["bull_gap_pct"]
    bear_gap = mr_cfg["bear_gap_pct"]

    fetch_start = (datetime.strptime(start_date, "%Y-%m-%d") - timedelta(days=150)).strftime("%Y-%m-%d")
    df = _fetch_naver_daily("KOSPI", fetch_start, end_date, is_index=True)
    if df.empty:
        return pd.DataFrame(columns=["date", "regime"])

    df["ma_short"] = df["Close"].rolling(short_ma).mean()
    df["ma_long"] = df["Close"].rolling(long_ma).mean()
    df["gap_pct"] = ((df["ma_short"] - df["ma_long"]) / df["ma_long"]) * 100.0

    def _classify(g):
        if pd.isna(g):
            return "NEUTRAL"
        if g >= bull_gap:
            return "BULL"
        if g <= bear_gap:
            return "BEAR"
        return "NEUTRAL"

    df["regime"] = df["gap_pct"].apply(_classify)
    out = df[df["date"] >= start_date][["date", "regime"]].dropna()
    return out.reset_index(drop=True)


def fetch_ohlcv(stock_code: str, start_date: str, end_date: str) -> pd.DataFrame:
    """개별 종목 일봉(OHLCV)을 조회합니다."""
    return _fetch_naver_daily(stock_code, start_date, end_date, is_index=False)
