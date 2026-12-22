import io
import os
import re
import json
import time
import zipfile
import threading
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo

import pandas as pd
import requests

KST = ZoneInfo("Asia/Seoul")
DART_LIST_URL = "https://opendart.fss.or.kr/api/list.json"
DART_CORP_CODE_URL = "https://opendart.fss.or.kr/api/corpCode.xml"
CORP_CACHE_PATH = "data/prob_ledger/corp_stock_map.json"
HTTP_HEADERS = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

_NAVER_ITEM_RE = re.compile(r'data="(\d{8})\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)"')
_diag_lock = threading.Lock()
_diag_count = 0
_market_hint = {}  # stock_code -> "KS" or "KQ"


def _log_diag(msg: str):
    global _diag_count
    with _diag_lock:
        if _diag_count < 3:
            _diag_count += 1
            print(f"[DIAG {_diag_count}/3] {msg}", flush=True)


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
    allowed_cls: set,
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
            corp_cls = str(it.get("corp_cls", "")).strip()
            if allowed_cls and corp_cls and corp_cls not in allowed_cls:
                continue
            corp_code = str(it.get("corp_code", "")).strip()
            stock_code = str(it.get("stock_code", "")).strip() or corp_map.get(corp_code, "")
            if len(stock_code) == 6:
                if corp_cls in ("Y", "K"):
                    _market_hint[stock_code] = "KS" if corp_cls == "Y" else "KQ"
                rows.append({
                    "rcept_no": str(it.get("rcept_no", "")).strip(),
                    "rcept_dt": str(it.get("rcept_dt", "")).strip(),
                    "corp_name": str(it.get("corp_name", "")).strip(),
                    "stock_code": stock_code,
                    "corp_cls": corp_cls,
                    "report_nm": str(it.get("report_nm", "")).strip(),
                })
        page_no += 1
        time.sleep(0.05)

    return (bgn_de, end_de, pblntf_ty, rows, calls)


def fetch_disclosures(api_key: str, start_date: str, end_date: str, cfg: dict | None = None) -> pd.DataFrame:
    """OpenDART list.json을 유형 필터(B/D/I) + 시장 필터(Y/K) + 14일 병렬 수집합니다."""
    corp_map = _load_corp_stock_map(api_key)
    pblntf_types = (cfg or {}).get("dart_pblntf_types", ["B", "D", "I"])
    allowed_cls = set((cfg or {}).get("allowed_corp_cls", ["Y", "K"]))
    chunks = _build_date_chunks(start_date, end_date, days_per_chunk=14)
    tasks = [(bgn, end, pt) for bgn, end in chunks for pt in pblntf_types]

    print(
        f"[INFO] 공시 수집 시작 | 구간={start_date}~{end_date} | 유형={pblntf_types} | 시장={sorted(allowed_cls)} | 총 {len(tasks)}개 작업",
        flush=True,
    )

    rate_limited = threading.Event()
    all_rows = []
    total_calls = 0
    done = 0

    with ThreadPoolExecutor(max_workers=3) as executor:
        futures = [
            executor.submit(_fetch_chunk, api_key, bgn, end, pt, corp_map, allowed_cls, rate_limited)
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

    cols = ["rcept_no", "rcept_dt", "corp_name", "stock_code", "corp_cls", "report_nm"]
    if not all_rows:
        return pd.DataFrame(columns=cols)
    df = pd.DataFrame(all_rows).drop_duplicates(subset=["rcept_no"]).sort_values(["rcept_dt", "rcept_no"])
    return df.reset_index(drop=True)


def _calc_bar_count(start_date: str) -> int:
    try:
        s_dt = datetime.strptime(start_date, "%Y-%m-%d").replace(tzinfo=KST)
        cal_days = max(1, (datetime.now(KST) - s_dt).days)
        return min(1500, int(cal_days * 0.85) + 40)
    except Exception:
        return 400


def _fetch_naver_daily(code: str, start_date: str, end_date: str, is_index: bool = False) -> pd.DataFrame:
    """네이버 fchart(requestType=0, count 지정)에서 바이트 디코딩 + 정규식으로 안전하게 파싱합니다."""
    symbol = "KOSPI" if is_index else str(code).zfill(6)
    count = _calc_bar_count(start_date)
    url = f"https://fchart.stock.naver.com/sise.nhn?symbol={symbol}&timeframe=day&count={count}&requestType=0"
    try:
        resp = requests.get(url, headers=HTTP_HEADERS, timeout=10)
        if resp.status_code != 200:
            _log_diag(f"Naver HTTP {resp.status_code} ({symbol}) | body={resp.text[:150]!r}")
            return pd.DataFrame()
        raw_text = resp.content.decode("euc-kr", errors="ignore")
        matches = _NAVER_ITEM_RE.findall(raw_text)
        if not matches:
            _log_diag(f"Naver 빈 응답/형식 불일치 ({symbol}) | len={len(resp.content)} | head={raw_text[:150]!r}")
            return pd.DataFrame()
        rows = []
        for raw_dt, o, h, l, c, v in matches:
            close_v = float(c)
            if close_v <= 0:
                continue
            rows.append({
                "date": f"{raw_dt[:4]}-{raw_dt[4:6]}-{raw_dt[6:8]}",
                "Open": float(o),
                "High": float(h),
                "Low": float(l),
                "Close": close_v,
                "Volume": float(v),
            })
        if not rows:
            return pd.DataFrame()
        df = pd.DataFrame(rows).sort_values("date").drop_duplicates("date")
        return df[(df["date"] >= start_date) & (df["date"] <= end_date)].reset_index(drop=True)
    except Exception as e:
        _log_diag(f"Naver 예외 ({symbol}): {type(e).__name__}: {e}")
        return pd.DataFrame()


def _fetch_yahoo_daily(code: str, start_date: str, end_date: str, is_index: bool = False) -> pd.DataFrame:
    """네이버 실패 시 야후 파이낸스 v8 차트 JSON으로 폴백 조회합니다."""
    if is_index:
        candidates = ["^KS11"]
    else:
        c6 = str(code).zfill(6)
        hint = _market_hint.get(c6)
        if hint == "KS":
            candidates = [f"{c6}.KS", f"{c6}.KQ"]
        elif hint == "KQ":
            candidates = [f"{c6}.KQ", f"{c6}.KS"]
        else:
            candidates = [f"{c6}.KS", f"{c6}.KQ"]

    p1 = int(datetime.strptime(start_date, "%Y-%m-%d").replace(tzinfo=KST).timestamp())
    p2 = int((datetime.strptime(end_date, "%Y-%m-%d") + timedelta(days=2)).replace(tzinfo=KST).timestamp())

    for ticker in candidates:
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{ticker}?period1={p1}&period2={p2}&interval=1d"
        try:
            resp = requests.get(url, headers=HTTP_HEADERS, timeout=10)
            if resp.status_code != 200:
                continue
            data = resp.json()
            result = (data.get("chart") or {}).get("result") or []
            if not result:
                continue
            ts_list = result[0].get("timestamp") or []
            quote = ((result[0].get("indicators") or {}).get("quote") or [{}])[0]
            opens, highs, lows, closes, vols = (
                quote.get("open") or [],
                quote.get("high") or [],
                quote.get("low") or [],
                quote.get("close") or [],
                quote.get("volume") or [],
            )
            rows = []
            for i, ts in enumerate(ts_list):
                c = closes[i] if i < len(closes) else None
                if c is None or c <= 0:
                    continue
                dt_str = datetime.fromtimestamp(ts, tz=KST).strftime("%Y-%m-%d")
                rows.append({
                    "date": dt_str,
                    "Open": float(opens[i] if i < len(opens) and opens[i] is not None else c),
                    "High": float(highs[i] if i < len(highs) and highs[i] is not None else c),
                    "Low": float(lows[i] if i < len(lows) and lows[i] is not None else c),
                    "Close": float(c),
                    "Volume": float(vols[i] if i < len(vols) and vols[i] is not None else 0.0),
                })
            if rows:
                df = pd.DataFrame(rows).sort_values("date").drop_duplicates("date")
                return df[(df["date"] >= start_date) & (df["date"] <= end_date)].reset_index(drop=True)
        except Exception as e:
            _log_diag(f"Yahoo 예외 ({ticker}): {type(e).__name__}: {e}")
            continue
    return pd.DataFrame()


def fetch_market_regime(start_date: str, end_date: str, cfg: dict) -> pd.DataFrame:
    """KOSPI 지수 이격도를 기준으로 일별 시황 국면(BULL/NEUTRAL/BEAR)을 판정합니다."""
    mr_cfg = cfg["market_regime"]
    short_ma = mr_cfg["short_ma"]
    long_ma = mr_cfg["long_ma"]
    bull_gap = mr_cfg["bull_gap_pct"]
    bear_gap = mr_cfg["bear_gap_pct"]

    fetch_start = (datetime.strptime(start_date, "%Y-%m-%d") - timedelta(days=150)).strftime("%Y-%m-%d")
    source = "Naver"
    df = _fetch_naver_daily("KOSPI", fetch_start, end_date, is_index=True)
    if df.empty:
        source = "Yahoo"
        df = _fetch_yahoo_daily("KOSPI", fetch_start, end_date, is_index=True)
    if df.empty:
        print("[WARN] KOSPI 지수 조회 실패 (Naver/Yahoo 모두 실패), NEUTRAL 기본값 사용", flush=True)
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
    print(f"[INFO] 시황 국면 산출 완료 ({source}): {len(out)}거래일", flush=True)
    return out.reset_index(drop=True)


def fetch_ohlcv(stock_code: str, start_date: str, end_date: str) -> pd.DataFrame:
    """네이버 우선 조회 후 실패 시 야후 파이낸스로 자동 폴백합니다."""
    df = _fetch_naver_daily(stock_code, start_date, end_date, is_index=False)
    if not df.empty:
        return df
    return _fetch_yahoo_daily(stock_code, start_date, end_date, is_index=False)
