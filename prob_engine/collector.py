import os
import json
import time
import pandas as pd
import numpy as np
from datetime import datetime, timedelta

try:
    import OpenDartReader as _odr
    OpenDartReader = _odr if callable(_odr) else getattr(_odr, "OpenDartReader")
except ImportError:
    from opendartreader import OpenDartReader

import FinanceDataReader as fdr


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
        # API 부하 방지를 위해 최대 3개월(90일) 단위로 분할 조회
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


def fetch_market_regime(start_date: str, end_date: str, cfg: dict) -> pd.DataFrame:
    """KOSPI 지수 이격도를 기준으로 일별 시황 국면(BULL/NEUTRAL/BEAR)을 판정합니다."""
    mr_cfg = cfg["market_regime"]
    short_ma = mr_cfg["short_ma"]
    long_ma = mr_cfg["long_ma"]
    bull_gap = mr_cfg["bull_gap_pct"]
    bear_gap = mr_cfg["bear_gap_pct"]

    # 이동평균 계산을 위해 시작일보다 120일 앞당겨 조회
    fetch_start = (datetime.strptime(start_date, "%Y-%m-%d") - timedelta(days=120)).strftime("%Y-%m-%d")
    try:
        kospi = fdr.DataReader("KS11", fetch_start, end_date)
    except Exception as e:
        print(f"[WARN] KOSPI 지수 조회 실패, NEUTRAL 기본값 사용: {e}")
        return pd.DataFrame(columns=["date", "regime"])

    if kospi is None or kospi.empty:
        return pd.DataFrame(columns=["date", "regime"])

    df = kospi.reset_index()
    date_col = "Date" if "Date" in df.columns else df.columns[0]
    df["date"] = pd.to_datetime(df[date_col]).dt.strftime("%Y-%m-%d")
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
    return df[["date", "regime"]].dropna()


def fetch_ohlcv(stock_code: str, start_date: str, end_date: str) -> pd.DataFrame:
    """개별 종목 일봉(OHLCV)을 조회합니다."""
    try:
        df = fdr.DataReader(stock_code, start_date, end_date)
        if df is None or df.empty:
            return pd.DataFrame()
        df = df.reset_index()
        date_col = "Date" if "Date" in df.columns else df.columns[0]
        df["date"] = pd.to_datetime(df[date_col]).dt.strftime("%Y-%m-%d")
        return df[["date", "Open", "High", "Low", "Close", "Volume"]].sort_values("date")
    except Exception:
        return pd.DataFrame()
