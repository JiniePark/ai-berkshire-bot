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
DART_FIN_URL = "https://opendart.fss.or.kr/api/fnlttSinglAcnt.json"
CORP_CACHE_PATH = "data/prob_ledger/corp_stock_map.json"
FIN_CACHE_PATH = "data/prob_ledger/financial_cache.json"
HTTP_HEADERS = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

_NAVER_ITEM_RE = re.compile(r'data="(\d{8})\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)\|([0-9.]+)"')
_diag_lock = threading.Lock()
_diag_count = 0
_market_hint = {}  # stock_code -> "KS" or "KQ"

_FIN_SECTOR_KEYWORDS = (
    "증권", "생명", "화재", "보험", "은행", "금융지주", "금융",
    "캐피탈", "카드", "자산운용", "저축은행", "손해보험", "리츠",
)

_REPRT_LABELS = {
    "11011": "사업보고서(연간)",
    "11014": "3분기보고서(누적)",
    "11012": "반기보고서(누적)",
    "11013": "1분기보고서(누적)",
}


def _log_diag(msg: str):
    global _diag_count
    with _diag_lock:
        if _diag_count < 3:
            _diag_count += 1
            print(f"[DIAG {_diag_count}/3] {msg}", flush=True)


def load_config(path: str = "prob_engine/config.json") -> dict:
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def get_dart_api_key(required: bool = True) -> str:
    api_key = os.environ.get("DART_API_KEY", "").strip()
    if required and not api_key:
        raise ValueError("환경변수 DART_API_KEY가 설정되지 않았습니다.")
    return api_key


def load_corp_stock_map(api_key: str) -> dict:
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

    if not api_key:
        return {}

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
    corp_map = load_corp_stock_map(api_key)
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
        return min(1500, int(cal_days * 0.85) + 60)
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
    """KOSPI 지수 20·60일선 이격도 및 상세 시황 근거를 산출합니다."""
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
        return pd.DataFrame(columns=["date", "regime", "kospi_close", "ma20", "ma60", "gap_pct"])

    df["ma20"] = df["Close"].rolling(short_ma).mean()
    df["ma60"] = df["Close"].rolling(long_ma).mean()
    df["gap_pct"] = ((df["ma20"] - df["ma60"]) / df["ma60"]) * 100.0
    df["kospi_close"] = df["Close"].round(2)

    def _classify(g):
        if pd.isna(g):
            return "NEUTRAL"
        if g >= bull_gap:
            return "BULL"
        if g <= bear_gap:
            return "BEAR"
        return "NEUTRAL"

    df["regime"] = df["gap_pct"].apply(_classify)
    df["ma20"] = df["ma20"].round(2)
    df["ma60"] = df["ma60"].round(2)
    df["gap_pct"] = df["gap_pct"].round(2)

    out = df[df["date"] >= start_date][["date", "regime", "kospi_close", "ma20", "ma60", "gap_pct"]].dropna(subset=["regime"])
    print(f"[INFO] 시황 국면 산출 완료 ({source}): {len(out)}거래일", flush=True)
    return out.reset_index(drop=True)


def fetch_ohlcv(stock_code: str, start_date: str, end_date: str) -> pd.DataFrame:
    """네이버 우선 조회 후 실패 시 야후 파이낸스로 자동 폴백합니다."""
    df = _fetch_naver_daily(stock_code, start_date, end_date, is_index=False)
    if not df.empty:
        return df
    return _fetch_yahoo_daily(stock_code, start_date, end_date, is_index=False)


def _parse_amount(val) -> float | None:
    if val is None:
        return None
    s = str(val).strip().replace(",", "")
    if not s or s == "-":
        return None
    neg = False
    if s.startswith("(") and s.endswith(")"):
        neg = True
        s = s[1:-1]
    try:
        num = float(s)
        return -num if neg else num
    except ValueError:
        return None


def _candidate_reports(end_date: str) -> list:
    y = int(end_date[:4])
    m = int(end_date[5:7])
    if m >= 11:
        return [(y, "11014"), (y, "11012"), (y - 1, "11011"), (y - 2, "11011")]
    if m >= 8:
        return [(y, "11012"), (y, "11013"), (y - 1, "11011"), (y - 2, "11011")]
    if m >= 5:
        return [(y, "11013"), (y - 1, "11011"), (y - 2, "11011")]
    return [(y - 1, "11011"), (y - 1, "11014"), (y - 2, "11011")]


def _pick_account(rows: list, sj_div: str, exact_names: tuple, contains_names: tuple = ()) -> dict | None:
    sub = [r for r in rows if str(r.get("sj_div", "")).upper() == sj_div]
    for nm in exact_names:
        for r in sub:
            if str(r.get("account_nm", "")).strip() == nm:
                return r
    for nm in contains_names:
        for r in sub:
            if nm in str(r.get("account_nm", "")).strip():
                return r
    return None


def _is_financial_corp(corp_name: str, rev_row: dict | None, debt_ratio: float | None) -> bool:
    nm = str(corp_name or "")
    if any(k in nm for k in _FIN_SECTOR_KEYWORDS):
        return True
    if rev_row and "영업수익" in str(rev_row.get("account_nm", "")) and (debt_ratio or 0) > 250:
        return True
    return False


def _calc_yoy_info(curr: float | None, prev: float | None) -> tuple:
    if curr is None or prev is None or prev == 0:
        return (None, "")
    if prev < 0 and curr > 0:
        return (None, "흑자전환")
    if prev > 0 and curr < 0:
        return (None, "적자전환")
    pct = round(((curr - prev) / abs(prev)) * 100.0, 1)
    return (pct, f"{pct:+.1f}%")


def _evaluate_fin_grade(info: dict, ff_cfg: dict) -> tuple:
    equity = info.get("equity")
    opm = info.get("opm_pct")
    ni = info.get("net_income")
    debt_r = info.get("debt_ratio_pct")
    is_fin = info.get("is_financial_sector", False)

    strong_opm = ff_cfg.get("strong_opm_pct", 5.0)
    strong_debt = ff_cfg.get("strong_max_debt_pct", 100.0)
    caution_debt = ff_cfg.get("caution_max_debt_pct", 200.0)

    if equity is not None and equity <= 0:
        return ("주의(자본잠식)", "자본총계 0 이하")

    reasons = []
    if is_fin:
        if (opm is None or opm >= 0) and (ni is not None and ni > 0):
            return ("금융업(흑자)", "금융업 특성상 부채비율 기준 제외")
        if ni is not None and ni < 0:
            return ("주의(금융적자)", "순이익 적자")
        return ("금융업(미확인)", "금융업 특성상 부채비율 기준 제외")

    if opm is not None and opm < 0:
        reasons.append(f"영업적자(OPM {opm:.1f}%)")
    if ni is not None and ni < 0:
        reasons.append("순손실")
    if debt_r is not None and debt_r > caution_debt:
        reasons.append(f"고부채({debt_r:.0f}%)")
    if reasons:
        return ("주의", ", ".join(reasons))

    if (
        opm is not None and opm >= strong_opm
        and (ni is None or ni > 0)
        and (debt_r is not None and debt_r <= strong_debt)
    ):
        return ("우량", f"OPM {opm:.1f}% / 부채 {debt_r:.0f}%")

    if opm is None and ni is None and debt_r is None:
        return ("미확인", "재무데이터 없음")

    return ("보통", "흑자·적정부채 범위")


def _fetch_single_financial(
    api_key: str,
    corp_code: str,
    stock_code: str,
    corp_name: str,
    end_date: str,
    ff_cfg: dict,
    rate_limited: threading.Event,
) -> dict | None:
    if rate_limited.is_set() or not corp_code:
        return None

    session = requests.Session()
    for year, reprt_code in _candidate_reports(end_date):
        if rate_limited.is_set():
            return None
        params = {
            "crtfc_key": api_key,
            "corp_code": corp_code,
            "bsns_year": str(year),
            "reprt_code": reprt_code,
        }
        try:
            resp = session.get(DART_FIN_URL, params=params, timeout=12)
            resp.raise_for_status()
            payload = resp.json()
        except Exception:
            continue

        status = str(payload.get("status", ""))
        if status == "020":
            print(f"[ERROR] OpenDART 재무 조회 한도 초과(020): {payload.get('message')}", flush=True)
            rate_limited.set()
            return None
        if status != "000":
            continue

        all_rows = payload.get("list") or []
        if not all_rows:
            continue

        fs_div = "CFS"
        rows = [r for r in all_rows if str(r.get("fs_div", "")).upper() == "CFS"]
        if not rows:
            fs_div = "OFS"
            rows = [r for r in all_rows if str(r.get("fs_div", "")).upper() == "OFS"]
        if not rows:
            continue

        bs_assets = _pick_account(rows, "BS", ("자산총계",), ("자산총계",))
        bs_debt = _pick_account(rows, "BS", ("부채총계",), ("부채총계",))
        bs_equity = _pick_account(rows, "BS", ("자본총계",), ("자본총계",))

        is_rev = _pick_account(
            rows, "IS",
            ("매출액", "영업수익", "수익(매출액)"),
            ("매출액", "영업수익"),
        )
        is_op = _pick_account(
            rows, "IS",
            ("영업이익", "영업이익(손실)"),
            ("영업이익",),
        )
        is_ni = _pick_account(
            rows, "IS",
            ("당기순이익", "당기순이익(손실)", "연결당기순이익"),
            ("당기순이익",),
        )

        # 누적 금액 우선(분기/반기/3분기 보고서용), 없으면 당기 금액 사용
        is_cumulative = reprt_code in ("11012", "11013", "11014")
        def _is_amt(row, curr=True):
            if not row:
                return None
            if is_cumulative:
                k_add = "thstrm_add_amount" if curr else "frmtrm_add_amount"
                v = _parse_amount(row.get(k_add))
                if v is not None:
                    return v
            return _parse_amount(row.get("thstrm_amount" if curr else "frmtrm_amount"))

        assets = _parse_amount(bs_assets.get("thstrm_amount")) if bs_assets else None
        debt = _parse_amount(bs_debt.get("thstrm_amount")) if bs_debt else None
        equity = _parse_amount(bs_equity.get("thstrm_amount")) if bs_equity else None

        rev_c, rev_p = _is_amt(is_rev, True), _is_amt(is_rev, False)
        op_c, op_p = _is_amt(is_op, True), _is_amt(is_op, False)
        ni_c = _is_amt(is_ni, True)

        opm_pct = round((op_c / rev_c) * 100.0, 1) if (op_c is not None and rev_c and rev_c > 0) else None
        net_m_pct = round((ni_c / rev_c) * 100.0, 1) if (ni_c is not None and rev_c and rev_c > 0) else None
        debt_ratio_pct = round((debt / equity) * 100.0, 1) if (debt is not None and equity and equity > 0) else None

        # 분기 누적 보고서면 연환산 ROE 표시
        ann_factor = {"11011": 1.0, "11014": 4.0 / 3.0, "11012": 2.0, "11013": 4.0}[reprt_code]
        roe_pct = round(((ni_c * ann_factor) / equity) * 100.0, 1) if (ni_c is not None and equity and equity > 0) else None

        rev_yoy_pct, rev_yoy_label = _calc_yoy_info(rev_c, rev_p)
        op_yoy_pct, op_yoy_label = _calc_yoy_info(op_c, op_p)
        is_fin = _is_financial_corp(corp_name, is_rev, debt_ratio_pct)

        info = {
            "stock_code": stock_code,
            "corp_name": corp_name,
            "basis": f"{year}.{_REPRT_LABELS[reprt_code]}({'연결' if fs_div == 'CFS' else '별도'})",
            "fs_div": fs_div,
            "revenue_eok": round(rev_c / 1e8, 1) if rev_c is not None else None,
            "op_income_eok": round(op_c / 1e8, 1) if op_c is not None else None,
            "net_income_eok": round(ni_c / 1e8, 1) if ni_c is not None else None,
            "equity": equity,
            "opm_pct": opm_pct,
            "net_margin_pct": net_m_pct,
            "rev_yoy_pct": rev_yoy_pct,
            "rev_yoy_label": rev_yoy_label,
            "op_yoy_pct": op_yoy_pct,
            "op_yoy_label": op_yoy_label,
            "debt_ratio_pct": debt_ratio_pct,
            "roe_pct": roe_pct,
            "roe_annualized": is_cumulative,
            "is_financial_sector": is_fin,
            "fetched_at": end_date,
        }
        grade, reason = _evaluate_fin_grade(info, ff_cfg)
        info["fin_grade"] = grade
        info["fin_reason"] = reason
        # 불필요한 원시값 제거로 캐시 경량화
        info.pop("equity", None)
        return info

    return {
        "stock_code": stock_code,
        "corp_name": corp_name,
        "basis": "미확인",
        "fs_div": "",
        "revenue_eok": None,
        "op_income_eok": None,
        "net_income_eok": None,
        "opm_pct": None,
        "net_margin_pct": None,
        "rev_yoy_pct": None,
        "rev_yoy_label": "",
        "op_yoy_pct": None,
        "op_yoy_label": "",
        "debt_ratio_pct": None,
        "roe_pct": None,
        "roe_annualized": False,
        "is_financial_sector": False,
        "fin_grade": "미확인",
        "fin_reason": "OpenDART 재무계정 응답 없음",
        "fetched_at": end_date,
    }


def fetch_financials_map(api_key: str, code_name_pairs: list, end_date: str, cfg: dict) -> dict:
    """최종 후보 종목만 OpenDART fnlttSinglAcnt.json으로 조회(7일 JSON 캐시 적용)."""
    if not code_name_pairs:
        return {}

    cache = {}
    if os.path.exists(FIN_CACHE_PATH):
        try:
            with open(FIN_CACHE_PATH, "r", encoding="utf-8") as f:
                cache = json.load(f)
        except Exception:
            cache = {}

    cache_days = int(cfg.get("targeting_rules", {}).get("financial_cache_days", 7))
    ff_cfg = cfg.get("financial_filters", {})
    end_dt_obj = datetime.strptime(end_date, "%Y-%m-%d")

    result = {}
    to_fetch = []
    seen = set()
    for code, name in code_name_pairs:
        c6 = str(code).zfill(6)
        if c6 in seen:
            continue
        seen.add(c6)
        cached = cache.get(c6)
        if cached and cached.get("fetched_at"):
            try:
                age = (end_dt_obj - datetime.strptime(cached["fetched_at"], "%Y-%m-%d")).days
                if 0 <= age <= cache_days and cached.get("fin_grade") != "미확인":
                    result[c6] = cached
                    continue
            except Exception:
                pass
        to_fetch.append((c6, name))

    if not api_key or not to_fetch:
        print(f"[INFO] 재무 캐시 재사용: {len(result)}종목 | 신규 조회: 0종목", flush=True)
        return result

    corp_map = load_corp_stock_map(api_key)
    stock_to_corp = {v: k for k, v in corp_map.items()}
    print(f"[INFO] OpenDART 재무 조회 시작 | 캐시히트={len(result)} | 신규조회={len(to_fetch)}종목", flush=True)

    rate_limited = threading.Event()
    with ThreadPoolExecutor(max_workers=4) as executor:
        futures = {
            executor.submit(
                _fetch_single_financial,
                api_key,
                stock_to_corp.get(c6, ""),
                c6,
                name,
                end_date,
                ff_cfg,
                rate_limited,
            ): c6
            for c6, name in to_fetch
        }
        for fut in as_completed(futures):
            c6 = futures[fut]
            try:
                info = fut.result()
                if info:
                    result[c6] = info
                    cache[c6] = info
            except Exception as e:
                print(f"[WARN] 재무 조회 예외 ({c6}): {e}", flush=True)

    os.makedirs(os.path.dirname(FIN_CACHE_PATH), exist_ok=True)
    with open(FIN_CACHE_PATH, "w", encoding="utf-8") as f:
        json.dump(cache, f, ensure_ascii=False, indent=2)

    print(f"[INFO] OpenDART 재무 조회 완료: 총 {len(result)}종목 확보", flush=True)
    return result
