import io
import os
import json
import time
import zipfile
import threading
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta

import pandas as pd
import requests

DART_LIST_URL = "https://opendart.fss.or.kr/api/list.json"
DART_CORP_CODE_URL = "https://opendart.fss.or.kr/api/corpCode.xml"
CORP_CACHE_PATH = "data/prob_ledger/corp_stock_map.json"


def load_config(path: str = "prob_engine/config.json") -> dict:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def get_dart_api_key() -> str:
    api_key = os.environ.get("DART_API_KEY", "").strip()
    if not api_key:
        raise ValueError("환경변수 DART_API_KEY가 설정되지 않았습니다.")
    return api_key


def _load_corp_stock_map(api_key: str) -> dict:
    """corp_code -> 6자리 stock_code 매핑을 캐시하거나 OpenDART에서 내려받습니다."""
    if os.path.exists(CORP_CACHE_PATH):
        try:
            with open(CORP_CACHE_PATH, "r", encoding="utf-8") as f:
                cached = json.load(f)
            if isinstance(cached, dict) and cached:
                print(f"[INFO] corp_code 캐시 로드 완료: {len(cached)}개 상장사", flush=True)
                return cached
        except Exception:
            pass

    print("[INFO] OpenDART corpCode.xml 다운로드 중...", flush=True)
    resp = requests.get(DART_CORP_CODE_URL, params={"crtfc_key": api_key}, timeout=60)
    resp.raise_for_status()

    mapping = {}
    with zipfile.ZipFile(io.BytesIO(resp.content)) as zf:
        xml_bytes = zf.read("CORPCODE.xml")
    root = ET.fromstring(xml_bytes)
    for item in root.findall("list"):
        corp_code = (item.findtext("corp_code") or "").strip()
        stock_code = (item.findtext("stock_code") or "").strip()
        if corp_code and len(stock_code) == 6:
            mapping[corp_code] = stock_code

    os.makedirs(os.path.dirname(CORP_CACHE_PATH), exist_ok=True)
    with open(CORP_CACHE_PATH, "w", encoding="utf-8") as f:
        json.dump(mapping, f, ensure_ascii=False)
    print(f"[INFO] corp_code 캐시 생성 완료: {len(mapping)}개 상장사", flush=True)
    return mapping


def _build_date_chunks(start_date: str, end_date: str, days_per_chunk: int = 14) -> list:
    cur = datetime.strptime(start_date, "%Y-%m-%d")
    end = datetime.strptime(end_date, "%Y-%m-%d")
    chunks = []
    while cur <= end:
        win_end = min(cur + timedelta(days=days_per_chunk - 1), end)
        chunks.append((cur.strftime("%Y%m%d"), win_end.strftime("%Y%m%d")))
        cur = win_end + timedelta(days=1)
    return chunks


def _fetch_chunk(
    api_key: str,
    bgn_de: str,
    end_de: str,
    pblntf_ty: str,
    corp_map: dict,
    rate_limited: threading.Event,
) -> tuple:
    if rate_limited.is_set():
        return (bgn_de, end_de, pblntf_ty, [], 0)

    session = requests.Session()
    rows = []
    page_no = 1
    total_page = 1
    calls = 0

    while page_no <= total_page:
        if rate_limited.is_set():
            break
        params = {
            "crtfc_key": api_key,
            "bgn_de": bgn_de,
            "end_de": end_de,
            "pblntf_ty": pblntf_ty,
            "page_no": page_no,
            "page_count": 100,
        }
        try:
            resp = session.get(DART_LIST_URL, params=params, timeout=15)
            resp.raise_for_status()
            payload = resp.json()
            calls += 1
        except Exception as e:
            print(f"[WARN] 조회 실패 ({pblntf_ty} {bgn_de}~{end_de} p.{page_no}): {e}", flush=True)
            break

        status = str(payload.get("status", ""))
        if status == "013":
            break
        if status == "020":
            print(f"[ERROR] OpenDART 일일 호출 한도 초과(020): {payload.get('message')}", flush=True)
            rate_limited.set()
            break
        if status != "000":
            print(f"[WARN] OpenDART 상태 ({pblntf_ty} {bgn_de}~{end_de}): {status} - {payload.get('message')}", flush=True)
            break

        total_page = int(payload.get("total_page", 1) or 1)
        for it in payload.get("list") or []:
            corp_code = str(it.get("corp_code", "")).strip()
            stock_code = str(it.get("stock_code", "")).strip() or corp_map.get(corp_code, "")
            if len(stock_code) == 6:
                rows.append({
                    "rcept_no": str(it.get("rcept_no", "")).strip(),
                    "rcept_dt": str(it.get("rcept_dt", "")).strip(),
                    "corp_name": str(it.get("corp_name", "")).strip(),
                    "stock_code": stock_code,
                    "report_nm": str(it.get("report_nm", "")).strip(),
                })
        page_no += 1
        time.sleep(0.05)

    return (bgn_de, end_de, pblntf_ty, rows, calls)


def fetch_disclosures(api_key: str, start_date: str, end_date: str, cfg: dict | None = None) -> pd.DataFrame:
    """OpenDART list.json을 유형 필터(B/D/I) + 14일 청크 + 병렬 호출로 고속 수집합니다."""
    corp_map = _load_corp_stock_map(api_key)
    pblntf_types = (cfg or {}).get("dart_pblntf_types", ["B", "D", "I"])
    chunks = _build_date_chunks(start_date, end_date, days_per_chunk=14)
    tasks = [(bgn, end, pt) for bgn, end in chunks for pt in pblntf_types]

    print(
        f"[INFO] 공시 수집 시작 | 구간={start_date}~{end_date} | 유형={pblntf_types} | 총 {len(tasks)}개 작업",
        flush=True,
    )

    rate_limited = threading.Event()
    all_rows = []
    total_calls = 0
    done = 0

    with ThreadPoolExecutor(max_workers=3) as executor:
        futures = [
            executor.submit(_fetch_chunk, api_key, bgn, end, pt, corp_map, rate_limited)
            for bgn, end, pt in tasks
        ]
        for fut in as_completed(futures):
            bgn, end, pt, rows, calls = fut.result()
            all_rows.extend(rows)
            total_calls += calls
            done += 1
            if done % 5 == 0 or done == len(tasks):
                print(
                    f"[PROGRESS] 공시 {done}/{len(tasks)} 완료 | 최근={pt} {bgn}~{end} | 누적={len(all_rows)}건 | API호출={total_calls}회",
                    flush=True,
                )

    cols = ["rcept_no", "rcept_dt", "corp_name", "stock_code", "report_nm"]
    if not all_rows:
        return pd.DataFrame(columns=cols)
    df = pd.DataFrame(all_rows).drop_duplicates(subset=["rcept_no"]).sort_values("rcept_dt")
    return df.reset_index(drop=True)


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
        resp = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=10)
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
    except Exception:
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
        print("[WARN] KOSPI 지수 조회 실패, NEUTRAL 기본값 사용", flush=True)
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
    print(f"[INFO] 시황 국면 산출 완료: {len(out)}거래일", flush=True)
    return out.reset_index(drop=True)


def fetch_ohlcv(stock_code: str, start_date: str, end_date: str) -> pd.DataFrame:
    """개별 종목 일봉(OHLCV)을 조회합니다."""
    return _fetch_naver_daily(stock_code, start_date, end_date, is_index=False)
