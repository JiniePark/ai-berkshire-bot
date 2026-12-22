import io
import os
import re
import threading
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from html.parser import HTMLParser
from zoneinfo import ZoneInfo

import numpy as np
import pandas as pd
import requests

KST = ZoneInfo("Asia/Seoul")
DART_DOCUMENT_URL = "https://opendart.fss.or.kr/api/document.xml"
DART_VIEWER_BASE = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
DETAIL_PATH = "data/prob_ledger/event_details.csv"
DETAIL_COLS = [
    "rcept_no",
    "event_date",
    "stock_code",
    "signal_type",
    "amount_krw",
    "ratio_pct",
    "currency",
    "purpose",
    "meta_text",
    "detail_grade",
    "parse_status",
    "parsed_at",
]

_NUM_RE = re.compile(r"[-+]?\d{1,3}(?:,\d{3})+(?:\.\d+)?|[-+]?\d+(?:\.\d+)?")
_KOR_UNIT_TOKEN_RE = re.compile(
    r"(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d+))?\s*(조|억|만)(?!기|족|료|큼|약|일|년|월)"
)
_BAEKMAN_RE = re.compile(r"(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d+))?\s*백만\s*원?")
_CHEONMAN_RE = re.compile(r"(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d+))?\s*천만\s*원?")
_CHEONWON_RE = re.compile(r"(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d+))?\s*천\s*원")
_KRW_CONV_RE = re.compile(
    r"(?:원화환산|한화환산|한화|원화)[^0-9]{0,14}"
    r"(\d{1,3}(?:,\d{3})+|\d+)(?:\.(\d+))?\s*(조|억|천만|백만|만|천)?\s*원?"
)
_FX_RE = re.compile(r"\b(?:USD|US\$|EUR|JPY|CNY|RMB|GBP|HKD|SGD|AUD|CAD)\b|달러|미화|유로|엔화|위안", re.IGNORECASE)
_DATE_RE = re.compile(r"(20\d{2})\s*[-./년]\s*(\d{1,2})\s*[-./월]\s*(\d{1,2})")
_XML_ENC_RE = re.compile(br'encoding=["\']([A-Za-z0-9_\-]+)["\']', re.IGNORECASE)
_XML_STATUS_RE = re.compile(r"<status>\s*([^<\s]+)\s*</status>", re.IGNORECASE)
_XML_MSG_RE = re.compile(r"<message>\s*(.*?)\s*</message>", re.IGNORECASE | re.DOTALL)
_UNIT_MAP = {"조": 1e12, "억": 1e8, "천만": 1e7, "백만": 1e6, "만": 1e4, "천": 1e3}
_UNIT_RANK = {"조": 3, "억": 2, "만": 1}

_SKIP_VALS = {"", "-", "--", "—", "해당없음", "미해당", "없음", "n/a", "N/A", "0", "0.0", "0.00"}
_PCT_EXCLUDE_LABELS = ("정정전", "계약상대방", "직전", "전전기", "전기")
_AMT_EXCLUDE_LABELS = ("정정전", "조건부", "계약상대방", "1주당", "액면가", "직전", "전전기", "전기")
_COMMON_EXCLUDE = ("정정전", "기타주", "우선주", "종류주", "전전기", "전기")


class _DartTableParser(HTMLParser):
    """DART XML(<TR>/<TE>/<TU>) 및 HTML(<TR>/<TD>/<TH>) 테이블 행 추출기."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows: list[list[str]] = []
        self._cur_row: list[str] | None = None
        self._cur_cell: list[str] | None = None
        self._ignore_depth = 0

    def handle_starttag(self, tag: str, attrs):
        t = tag.lower()
        if t in ("script", "style"):
            self._ignore_depth += 1
            return
        if self._ignore_depth > 0:
            return
        if t == "tr":
            self._flush_cell()
            self._flush_row()
            self._cur_row = []
        elif t in ("td", "th", "te", "tu"):
            self._flush_cell()
            if self._cur_row is None:
                self._cur_row = []
            self._cur_cell = []
        elif t in ("br", "p") and self._cur_cell is not None:
            self._cur_cell.append(" ")

    def handle_endtag(self, tag: str):
        t = tag.lower()
        if t in ("script", "style") and self._ignore_depth > 0:
            self._ignore_depth -= 1
            return
        if self._ignore_depth > 0:
            return
        if t in ("td", "th", "te", "tu"):
            self._flush_cell()
        elif t == "tr":
            self._flush_cell()
            self._flush_row()

    def handle_data(self, data: str):
        if self._ignore_depth == 0 and self._cur_cell is not None:
            self._cur_cell.append(data)

    def _flush_cell(self):
        if self._cur_cell is not None:
            txt = re.sub(r"[\s\xa0\u3000]+", " ", "".join(self._cur_cell)).strip()
            if self._cur_row is not None:
                self._cur_row.append(txt)
            self._cur_cell = None

    def _flush_row(self):
        if self._cur_row and any(c for c in self._cur_row):
            self.rows.append(self._cur_row)
        self._cur_row = None

    def finalize(self):
        self._flush_cell()
        self._flush_row()


def _norm_label(text: str) -> str:
    s = str(text or "").lower()
    s = s.replace("·", "").replace("ㆍ", "").replace("•", "")
    return re.sub(r"[\s\xa0\u3000]+", "", s)


def _strip_tags_text(raw: str) -> str:
    cleaned = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", raw, flags=re.IGNORECASE | re.DOTALL)
    cleaned = re.sub(r"<[^>]+>", " ", cleaned)
    return re.sub(r"[\s\xa0\u3000]+", " ", cleaned).strip()


def _decode_bytes(raw: bytes) -> str:
    head = raw[:512]
    enc_m = _XML_ENC_RE.search(head)
    candidates = []
    if enc_m:
        enc_name = enc_m.group(1).decode("ascii", errors="ignore").lower()
        candidates.append("cp949" if enc_name in ("euc-kr", "ks_c_5601-1987") else enc_name)
    candidates.extend(["utf-8", "cp949", "euc-kr"])
    for enc in candidates:
        try:
            return raw.decode(enc)
        except Exception:
            continue
    return raw.decode("utf-8", errors="ignore")


def _extract_main_xml_text(zip_bytes: bytes, rcept_no: str) -> str:
    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as zf:
        infos = [info for info in zf.infolist() if info.filename.lower().endswith((".xml", ".htm", ".html"))]
        if not infos:
            infos = zf.infolist()
        if not infos:
            return ""

        def _score(info):
            base = os.path.basename(info.filename.replace("\\", "/"))
            stem = os.path.splitext(base)[0]
            if stem == rcept_no:
                prio = 3
            elif rcept_no in base and "_" not in base:
                prio = 2
            elif rcept_no in base:
                prio = 1
            else:
                prio = 0
            # 본문({rcept_no}.xml) 우선, 동일 우선순위면 크기 큰 파일 선택
            return (prio, info.file_size)

        infos.sort(key=_score, reverse=True)
        return _decode_bytes(zf.read(infos[0].filename))


def _detect_unit_mult(text: str, default: int = 1) -> tuple[int, bool]:
    """(배수, 라벨에 명시적 단위가 있었는지 여부) 반환."""
    s = _norm_label(text)
    if "(억원)" in s or "단위:억원" in s or "단위억원" in s or "금액(억원)" in s:
        return 100_000_000, True
    if "(백만원)" in s or "단위:백만원" in s or "단위백만원" in s or "금액(백만원)" in s:
        return 1_000_000, True
    if "(천만원)" in s or "단위:천만원" in s or "단위천만원" in s:
        return 10_000_000, True
    if "(천원)" in s or "단위:천원" in s or "단위천원" in s or "금액(천원)" in s:
        return 1_000, True
    if "(만원)" in s or "단위:만원" in s or "단위만원" in s:
        return 10_000, True
    if "(원)" in s or "단위:원" in s or "단위원" in s:
        return 1, True
    return default, False


def _parse_kor_compound_units(text: str) -> float | None:
    """연속된 내림차순 한글 금액(예: '금 1억 5,000만원', '1조 2,345억')을 정확히 합산."""
    matches = list(_KOR_UNIT_TOKEN_RE.finditer(text))
    if not matches:
        return None
    total = 0.0
    prev_rank = 99
    prev_end = -1
    used = 0
    for m in matches:
        rank = _UNIT_RANK[m.group(3)]
        if used > 0 and (rank >= prev_rank or (m.start() - prev_end) > 12):
            break
        num_s = m.group(1).replace(",", "") + (f".{m.group(2)}" if m.group(2) else "")
        total += float(num_s) * _UNIT_MAP[m.group(3)]
        prev_rank = rank
        prev_end = m.end()
        used += 1
    return total if total > 0 else None


def _parse_amount_with_currency(
    val: str,
    mult: int = 1,
    label_has_unit: bool = False,
) -> tuple[float | None, str]:
    """(원화 금액, 통화태그['KRW'|'FX'|'']) 반환."""
    s = str(val or "").strip()
    if s in _SKIP_VALS:
        return None, ""

    # 1) 외화 문자열 내 '원화환산 ... 원' 우선 추출
    conv_m = _KRW_CONV_RE.search(s)
    if conv_m:
        num_s = conv_m.group(1).replace(",", "") + (f".{conv_m.group(2)}" if conv_m.group(2) else "")
        u = conv_m.group(3)
        amt = float(num_s) * (_UNIT_MAP[u] if u else 1.0)
        if amt > 0:
            return amt, "KRW"

    # 2) 외화 표기가 있고 명확한 원화 단위가 없으면 오파싱 방지
    has_fx = bool(_FX_RE.search(s))
    has_krw_marker = bool(re.search(r"\d\s*(?:조|억|천만|백만|만|천)?\s*원", s))
    if has_fx and not has_krw_marker:
        return None, "FX"

    # 외화와 원화 병기 시 괄호 등 원화 부분 우선 검사
    target = s
    if has_fx and has_krw_marker:
        m_sub = re.search(r"(\d[\d,.\s]*(?:조|억|천만|백만|만|천)?\s*원)", s)
        if m_sub:
            target = m_sub.group(1)

    # 3) 명시적 백만/천만/천원 단위 체크 (조/억보다 앞설 수 있는 경우 대응)
    bm = _BAEKMAN_RE.search(target)
    if bm and "조" not in target and "억" not in target:
        num_s = bm.group(1).replace(",", "") + (f".{bm.group(2)}" if bm.group(2) else "")
        v = float(num_s) * 1_000_000
        return (v, "KRW") if v > 0 else (None, "")

    cm = _CHEONMAN_RE.search(target)
    if cm and "조" not in target and "억" not in target:
        num_s = cm.group(1).replace(",", "") + (f".{cm.group(2)}" if cm.group(2) else "")
        v = float(num_s) * 10_000_000
        return (v, "KRW") if v > 0 else (None, "")

    kw = _CHEONWON_RE.search(target)
    if kw and "조" not in target and "억" not in target and "만" not in target:
        num_s = kw.group(1).replace(",", "") + (f".{kw.group(2)}" if kw.group(2) else "")
        v = float(num_s) * 1_000
        return (v, "KRW") if v > 0 else (None, "")

    # 4) 내림차순 한글 복합 금액 (빈 매칭 버그 제거)
    kor_v = _parse_kor_compound_units(target)
    if kor_v is not None:
        return kor_v, "KRW"

    # 5) 일반 숫자 + 배수 적용 (단, 라벨 단위 없을 때 doc_unit 과대곱셈 차단)
    m = _NUM_RE.search(target)
    if not m:
        return None, ""
    v = float(m.group(0).replace(",", ""))
    if v <= 0:
        return None, ""

    eff_mult = mult
    if not label_has_unit and eff_mult >= 1_000_000 and (v >= 1_000_000_000 or v * eff_mult > 2e14):
        eff_mult = 1
    elif label_has_unit and v * eff_mult > 5e14:
        return None, ""
    return v * eff_mult, "KRW"


def _parse_number(val: str, mult: int = 1, is_pct: bool = False) -> float | None:
    s = str(val or "").strip()
    if s in _SKIP_VALS:
        return None
    if is_pct:
        s_clean = s.replace("%", "").replace(",", "")
        m = _NUM_RE.search(s_clean)
        if not m:
            return None
        v = float(m.group(0))
        if abs(v) > 10000:
            return None
        return v
    # 주식수/일반 정수 파싱 (한글 단위도 안전 처리)
    if "조" in s or "억" in s or "만" in s:
        kor_v = _parse_kor_compound_units(s)
        if kor_v is not None:
            return kor_v
    m = _NUM_RE.search(s)
    if not m:
        return None
    v = float(m.group(0).replace(",", ""))
    return (v * mult) if v > 0 else None


def _row_pairs(rows: list[list[str]]) -> list[tuple[str, str]]:
    """테이블 행에서 (라벨, 값) 후보 쌍 추출 (보통주/기타주 3열 구조 포함)."""
    pairs = []
    for row in rows:
        n = len(row)
        for i in range(n - 1):
            lbl = row[i]
            val = row[i + 1]
            if not lbl or len(lbl) > 65:
                continue
            nv = _norm_label(val)
            if nv in ("보통주", "보통주식") and i + 2 < n:
                pairs.append((f"{lbl}_보통주", row[i + 2]))
            elif nv in ("기타주", "기타주식", "종류주식", "우선주") and i + 2 < n:
                pairs.append((f"{lbl}_기타주", row[i + 2]))
            else:
                pairs.append((lbl, val))
    return pairs


def _find_value_str(
    pairs: list[tuple[str, str]],
    include_kws: tuple[str, ...],
    exclude_kws: tuple[str, ...] = (),
    require_regex: re.Pattern | None = None,
) -> tuple[str | None, str | None]:
    norm_inc = [_norm_label(k) for k in include_kws]
    norm_exc = [_norm_label(k) for k in exclude_kws]
    for k_pat in norm_inc:
        for lbl, val in pairs:
            nl = _norm_label(lbl)
            if k_pat in nl and not any(ex in nl for ex in norm_exc):
                v = (val or "").strip()
                if not v or v in _SKIP_VALS:
                    continue
                if require_regex and not require_regex.search(v):
                    continue
                return lbl, v
    return None, None


def _find_amount(
    pairs: list[tuple[str, str]],
    include_kws: tuple[str, ...],
    exclude_kws: tuple[str, ...] = (),
    doc_unit_mult: int = 1,
) -> tuple[float | None, str]:
    norm_inc = [_norm_label(k) for k in include_kws]
    norm_exc = [_norm_label(k) for k in exclude_kws]
    seen_fx = False
    for k_pat in norm_inc:
        for lbl, val in pairs:
            nl = _norm_label(lbl)
            if k_pat in nl and not any(ex in nl for ex in norm_exc):
                mult, has_lbl_unit = _detect_unit_mult(lbl, default=doc_unit_mult)
                amt, ccy = _parse_amount_with_currency(val, mult=mult, label_has_unit=has_lbl_unit)
                if amt is not None:
                    return amt, ccy
                if ccy == "FX":
                    seen_fx = True
    return None, ("FX" if seen_fx else "")


def _find_number(
    pairs: list[tuple[str, str]],
    include_kws: tuple[str, ...],
    exclude_kws: tuple[str, ...] = (),
    doc_unit_mult: int = 1,
    is_pct: bool = False,
) -> float | None:
    norm_inc = [_norm_label(k) for k in include_kws]
    norm_exc = [_norm_label(k) for k in exclude_kws]
    for k_pat in norm_inc:
        for lbl, val in pairs:
            nl = _norm_label(lbl)
            if k_pat in nl and not any(ex in nl for ex in norm_exc):
                mult = 1 if is_pct else _detect_unit_mult(lbl, default=doc_unit_mult)[0]
                num = _parse_number(val, mult=mult, is_pct=is_pct)
                if num is not None:
                    return num
    return None


def _find_period(
    pairs: list[tuple[str, str]],
    include_kws: tuple[str, ...],
    allow_maturity: bool = False,
) -> str:
    # 1) 단일 셀에 시작~종료 2개 날짜가 함께 기재된 경우 우선
    _, combined_v = _find_value_str(pairs, include_kws, ("정정전",), require_regex=_DATE_RE)
    if combined_v:
        dates = _DATE_RE.findall(combined_v)
        if len(dates) >= 2:
            s, e = dates[0], dates[-1]
            return f"{s[0]}.{int(s[1]):02d}~{e[0]}.{int(e[1]):02d}"

    # 2) 시작일 / 종료일 분리 행 검색 (날짜 패턴 필수 → '시작일' 라벨 오매칭 차단)
    _, start_v = _find_value_str(pairs, include_kws + ("시작일", "착공일"), ("정정전",), require_regex=_DATE_RE)
    end_kws = ("종료일", "완료예정일", "만기일") if allow_maturity else ("종료일", "완료예정일")
    _, end_v = _find_value_str(pairs, end_kws, ("정정전",), require_regex=_DATE_RE)

    s_m = _DATE_RE.search(start_v or "")
    e_m = _DATE_RE.search(end_v or "")
    if s_m and e_m:
        return f"{s_m.group(1)}.{int(s_m.group(2)):02d}~{e_m.group(1)}.{int(e_m.group(2)):02d}"
    if s_m:
        return f"{s_m.group(1)}.{int(s_m.group(2)):02d}.{int(s_m.group(3)):02d}"
    return ""


def _extract_fund_purposes(pairs: list[tuple[str, str]], doc_unit: int) -> tuple[str, float | None]:
    """자금조달 목적별 금액이 실제로 > 0 인 항목만 추려 목적 문자열 및 합계 반환."""
    purpose_kws = [
        ("시설", ("시설자금",)),
        ("영업양수", ("영업양수자금",)),
        ("운영", ("운영자금",)),
        ("채무상환", ("채무상환자금",)),
        ("타법인취득", ("타법인증권취득자금", "타법인취득자금")),
        ("기타", ("기타자금",)),
    ]
    found = []
    total = 0.0
    for short_name, kws in purpose_kws:
        amt, ccy = _find_amount(pairs, kws, ("정정전", "합계", "총계"), doc_unit_mult=doc_unit)
        if amt is not None and amt > 0:
            found.append(f"{short_name}:{format_krw_short(amt)}")
            total += amt
    return ", ".join(found), (total if total > 0 else None)


def format_krw_short(val) -> str:
    if val is None or pd.isna(val):
        return "-"
    v = float(val)
    if v >= 1e12:
        return f"{v / 1e12:.2f}조"
    if v >= 1e8:
        return f"{v / 1e8:,.1f}억"
    if v >= 1e4:
        return f"{v / 1e4:,.0f}만"
    return f"{v:,.0f}원"


def _evaluate_grade(
    signal_type: str,
    report_nm: str,
    amount_krw: float | None,
    ratio_pct: float | None,
    purpose: str,
    meta_text: str,
    cfg: dict,
) -> str:
    dp = cfg.get("detail_parser", {})
    hi = dp.get("high_rules", {})
    lo = dp.get("low_rules", {})
    wr = dp.get("warn_rules", {})
    amt_eok = (amount_krw / 1e8) if (amount_krw is not None and amount_krw > 0) else None
    nm = _norm_label(report_nm)

    if signal_type == "ORDER_WIN":
        if "자율공시" in nm:
            return "LOW"
        if ratio_pct is not None and ratio_pct > 0:
            if ratio_pct >= float(hi.get("ORDER_WIN_min_ratio_pct", 10.0)):
                return "HIGH"
            if ratio_pct < float(lo.get("ORDER_WIN_max_ratio_pct", 5.0)):
                return "LOW"
            return "NORMAL"
        return "NORMAL" if amount_krw else "UNKNOWN"

    if signal_type == "CAPEX":
        if ratio_pct is not None and ratio_pct > 0:
            if ratio_pct >= float(hi.get("CAPEX_min_ratio_pct", 10.0)):
                return "HIGH"
            if ratio_pct < float(lo.get("CAPEX_max_ratio_pct", 3.0)):
                return "LOW"
            return "NORMAL"
        return "NORMAL" if amount_krw else "UNKNOWN"

    if signal_type == "BUYBACK_BURN":
        # 시총 왜곡 방지를 위해 ratio_pct(발행주식 대비 %)를 절대금액보다 우선 판정
        if ratio_pct is not None and ratio_pct > 0:
            if ratio_pct >= float(hi.get("BUYBACK_BURN_min_ratio_pct", 1.0)):
                return "HIGH"
            if ratio_pct < float(lo.get("BUYBACK_BURN_max_ratio_pct", 0.3)):
                return "LOW"
            return "NORMAL"
        if amt_eok is not None:
            if amt_eok >= float(hi.get("BUYBACK_BURN_min_amount_eok", 30.0)):
                return "HIGH"
            if amt_eok < float(lo.get("BUYBACK_BURN_max_amount_eok", 5.0)):
                return "LOW"
            return "NORMAL"
        return "UNKNOWN"

    if signal_type == "DIVIDEND":
        if ratio_pct is not None and ratio_pct > 0:
            is_interim = ("분기배당" in meta_text) or ("중간배당" in meta_text) or ("분기" in nm) or ("중간" in nm)
            th = float(
                hi.get("DIVIDEND_quarterly_min_ratio_pct", 1.0)
                if is_interim
                else hi.get("DIVIDEND_min_ratio_pct", 4.0)
            )
            if ratio_pct >= th:
                return "HIGH"
            return "NORMAL"
        return "NORMAL" if amount_krw else "UNKNOWN"

    if signal_type == "ACTIVIST_5PCT":
        p_norm = _norm_label(purpose + " " + meta_text)
        if "공개매수" in nm or "경영권영향있음" in p_norm or "경영참여있음" in p_norm:
            return "HIGH"
        if "단순투자" in p_norm:
            return "LOW"
        return "NORMAL" if (amount_krw or ratio_pct or purpose or meta_text) else "UNKNOWN"

    if signal_type == "DILUTION_RISK":
        if "전환청구권행사" in nm or "전환청구" in meta_text:
            conv_th = float(wr.get("CONV_warn_min_ratio_pct", 2.0))
            if ratio_pct is not None and ratio_pct >= conv_th:
                return "WARN_DILUTION"
            return "NORMAL" if (amount_krw or ratio_pct) else "UNKNOWN"
        dil_th = float(wr.get("DILUTION_warn_min_ratio_pct", 5.0))
        has_bad_purpose = any(k in purpose for k in ("운영:", "채무상환:"))
        if has_bad_purpose and (ratio_pct is None or ratio_pct >= dil_th):
            return "WARN_DILUTION"
        if ratio_pct is not None and ratio_pct >= dil_th * 2:
            return "WARN_DILUTION"
        return "NORMAL" if (amount_krw or purpose or ratio_pct) else "UNKNOWN"

    if signal_type == "GOVERNANCE_RISK":
        return "WARN_GOV"

    return "UNKNOWN"


def extract_disclosure_detail(report_nm: str, signal_type: str, doc_text: str, cfg: dict) -> dict:
    parser = _DartTableParser()
    parser.feed(doc_text)
    parser.finalize()
    pairs = _row_pairs(parser.rows)
    plain_head = _strip_tags_text(doc_text[:6000])
    plain_all = _strip_tags_text(doc_text)
    doc_unit, _ = _detect_unit_mult(plain_head, default=1)
    nm_norm = _norm_label(report_nm)

    amount_krw = None
    currency = ""
    ratio_pct = None
    purpose = ""
    meta_parts: list[str] = []

    if signal_type == "ORDER_WIN":
        amount_krw, currency = _find_amount(
            pairs,
            ("계약금액총액", "확정계약금액", "계약금액"),
            _AMT_EXCLUDE_LABELS,
            doc_unit_mult=doc_unit,
        )
        ratio_pct = _find_number(
            pairs,
            ("매출액대비", "최근매출액대비"),
            _PCT_EXCLUDE_LABELS,
            is_pct=True,
        )
        _, counterparty = _find_value_str(pairs, ("계약상대방", "상대방"), ("최근매출액", "주요사업", "정정전"))
        if counterparty:
            meta_parts.append(f"상대:{counterparty[:20]}")
        period = _find_period(pairs, ("계약기간",), allow_maturity=False)
        if period:
            meta_parts.append(period)
        if "자율공시" in nm_norm:
            meta_parts.append("자율공시")
        if currency == "FX":
            meta_parts.append("외화미환산")

    elif signal_type == "CAPEX":
        amount_krw, currency = _find_amount(
            pairs,
            ("투자금액", "신규시설투자금액", "예정금액"),
            _AMT_EXCLUDE_LABELS,
            doc_unit_mult=doc_unit,
        )
        ratio_pct = _find_number(
            pairs,
            ("자기자본대비",),
            _PCT_EXCLUDE_LABELS,
            is_pct=True,
        )
        period = _find_period(pairs, ("투자기간",), allow_maturity=False)
        if period:
            meta_parts.append(period)
        _, target = _find_value_str(pairs, ("투자대상", "투자내역", "투자목적"), ("정정전",))
        if target:
            meta_parts.append(target[:24])
        if currency == "FX":
            meta_parts.append("외화미환산")

    elif signal_type == "BUYBACK_BURN":
        if "소각" in nm_norm:
            meta_parts.append("소각")
            amount_krw, currency = _find_amount(
                pairs,
                ("소각예정금액", "소각금액", "취득예정금액"),
                _AMT_EXCLUDE_LABELS,
                doc_unit_mult=doc_unit,
            )
            shares = _find_number(
                pairs,
                ("소각할주식수_보통주", "소각할주식의수_보통주", "소각할주식수", "소각할주식의수"),
                _COMMON_EXCLUDE,
                doc_unit_mult=1,
            )
            total_shares = _find_number(
                pairs,
                ("발행주식총수_보통주", "발행주식의총수_보통주", "발행주식총수", "발행주식의총수"),
                ("소각할", "취득예정", "정정전", "기타주", "우선주", "종류주"),
                doc_unit_mult=1,
            )
        elif "신탁" in nm_norm:
            meta_parts.append("신탁취득")
            amount_krw, currency = _find_amount(
                pairs,
                ("계약금액", "취득예정금액"),
                _AMT_EXCLUDE_LABELS,
                doc_unit_mult=doc_unit,
            )
            shares = None
            total_shares = None
        else:
            meta_parts.append("직접취득")
            amount_krw, currency = _find_amount(
                pairs,
                ("취득예정금액", "취득금액"),
                _AMT_EXCLUDE_LABELS,
                doc_unit_mult=doc_unit,
            )
            shares = _find_number(
                pairs,
                ("취득예정주식_보통주", "취득예정주식수_보통주", "취득예정주식", "취득예정주식수"),
                _COMMON_EXCLUDE,
                doc_unit_mult=1,
            )
            total_shares = _find_number(
                pairs,
                ("발행주식총수_보통주", "발행주식의총수_보통주", "발행주식총수", "발행주식의총수"),
                ("취득예정", "소각할", "정정전", "기타주", "우선주", "종류주"),
                doc_unit_mult=1,
            )
        if shares and total_shares and total_shares > 0:
            calc_ratio = round((shares / total_shares) * 100.0, 2)
            if 0 < calc_ratio <= 100:
                ratio_pct = calc_ratio
                meta_parts.append(f"{int(shares):,}주")
        elif shares:
            meta_parts.append(f"{int(shares):,}주")
        period = _find_period(pairs, ("취득예상기간", "계약기간", "소각예정일"), allow_maturity=False)
        if period:
            meta_parts.append(period)

    elif signal_type == "DIVIDEND":
        amount_krw, currency = _find_amount(
            pairs,
            ("배당금총액", "현금배당총액", "배당총액"),
            _COMMON_EXCLUDE,
            doc_unit_mult=doc_unit,
        )
        ratio_pct = _find_number(
            pairs,
            ("시가배당율_보통주", "시가배당률_보통주", "시가배당율", "시가배당률"),
            _COMMON_EXCLUDE,
            is_pct=True,
        )
        dps = _find_number(
            pairs,
            ("1주당배당금_보통주", "주당배당금_보통주", "1주당배당금", "주당배당금"),
            _COMMON_EXCLUDE + ("액면", "차등"),
            doc_unit_mult=1,
        )
        if dps is not None:
            meta_parts.append(f"DPS:{int(dps):,}원")
        _, div_kind = _find_value_str(pairs, ("배당구분", "배당종류"), ("정정전",))
        if div_kind:
            if "분기" in div_kind:
                meta_parts.append("분기배당")
            elif "중간" in div_kind:
                meta_parts.append("중간배당")
            elif "결산" in div_kind:
                meta_parts.append("결산배당")
        _, rec_dt = _find_value_str(pairs, ("배당기준일",), ("정정전",), require_regex=_DATE_RE)
        if rec_dt:
            dm = _DATE_RE.search(rec_dt)
            if dm:
                meta_parts.append(f"기준:{dm.group(1)}.{int(dm.group(2)):02d}.{int(dm.group(3)):02d}")

    elif signal_type == "ACTIVIST_5PCT":
        if "공개매수" in nm_norm:
            meta_parts.append("공개매수")
            amount_krw, currency = _find_amount(
                pairs,
                ("공개매수예정금액", "매수예정금액", "총예정금액"),
                _AMT_EXCLUDE_LABELS,
                doc_unit_mult=doc_unit,
            )
            tender_px = _find_number(
                pairs,
                ("공개매수가격", "1주당매수가격", "매수가격"),
                ("정정전",),
                doc_unit_mult=1,
            )
            if tender_px:
                meta_parts.append(f"매수가:{int(tender_px):,}원")
            ratio_pct = _find_number(
                pairs,
                ("공개매수예정비율", "취득예정비율", "예정지분율"),
                _PCT_EXCLUDE_LABELS,
                is_pct=True,
            )
            period = _find_period(pairs, ("공개매수기간",), allow_maturity=False)
            if period:
                meta_parts.append(period)
        else:
            ratio_pct = _find_number(
                pairs,
                ("이번보고비율", "주식등의보유비율", "보유비율", "지분율"),
                ("직전", "증감", "변동", "정정전"),
                is_pct=True,
            )
            delta_rt = _find_number(
                pairs,
                ("직전보고서대비증감", "증감비율", "변동비율"),
                ("정정전",),
                is_pct=True,
            )
            if delta_rt is not None:
                meta_parts.append(f"증감:{delta_rt:+.2f}%p")
            # 서식 기본 안내문구 오염 방지: 라벨 기반 보유목적 행만 우선 추출
            _, hold_purp = _find_value_str(pairs, ("보유목적",), ("정정전", "변경전"))
            if hold_purp:
                hp = _norm_label(hold_purp)
                if ("경영권영향" in hp or "경영권에영향" in hp or "경영참여" in hp) and not any(
                    neg in hp for neg in ("없음", "미해당", "아님", "제외")
                ):
                    purpose = "경영권영향있음"
                elif "단순투자" in hp and "일반투자" not in hp and "경영" not in hp:
                    purpose = "단순투자"
                elif "일반투자" in hp:
                    purpose = "일반투자"
                else:
                    purpose = hold_purp[:24]
            _, reporter = _find_value_str(pairs, ("보고자", "성명(명칭)", "제출인"), ("정정전", "대리인"))
            if reporter:
                meta_parts.append(f"보고:{reporter[:16]}")

    elif signal_type == "DILUTION_RISK":
        if "전환청구권행사" in nm_norm:
            meta_parts.append("전환청구")
            shares = _find_number(
                pairs,
                ("전환청구주식수", "전환할주식수", "신주발행주식수", "일누계"),
                ("정정전", "미전환", "발행주식총수"),
                doc_unit_mult=1,
            )
            ratio_pct = _find_number(
                pairs,
                ("발행주식총수대비", "주식총수대비"),
                ("정정전", "미전환"),
                is_pct=True,
            )
            conv_px = _find_number(pairs, ("전환가액", "행사가액"), ("정정전", "조정", "최저"), doc_unit_mult=1)
            if conv_px:
                meta_parts.append(f"전환가:{int(conv_px):,}원")
            if shares:
                meta_parts.append(f"{int(shares):,}주")
                if conv_px:
                    amount_krw = shares * conv_px
                    currency = "KRW"
        else:
            purpose, sum_amt = _extract_fund_purposes(pairs, doc_unit=doc_unit)
            amount_krw, currency = _find_amount(
                pairs,
                ("사채의권면총액", "권면총액", "발행총액", "자금조달총액", "증자금액"),
                _AMT_EXCLUDE_LABELS,
                doc_unit_mult=doc_unit,
            )
            if amount_krw is None and sum_amt is not None:
                amount_krw, currency = sum_amt, "KRW"
            ratio_pct = _find_number(
                pairs,
                ("주식총수대비비율", "발행주식총수대비", "증자비율", "희석비율"),
                _PCT_EXCLUDE_LABELS,
                is_pct=True,
            )
            if ratio_pct is None:
                new_sh = _find_number(
                    pairs,
                    ("신주의종류와수_보통주", "신주의수_보통주", "전환에따라발행할주식수", "행사할주식수"),
                    ("정정전", "기타주", "우선주", "종류주"),
                    doc_unit_mult=1,
                )
                tot_sh = _find_number(
                    pairs,
                    ("증자전발행주식총수_보통주", "증자전발행주식총수", "발행주식총수_보통주", "발행주식총수"),
                    ("신주", "전환", "정정전", "기타주", "우선주"),
                    doc_unit_mult=1,
                )
                if new_sh and tot_sh and tot_sh > 0:
                    ratio_pct = round((new_sh / tot_sh) * 100.0, 2)
            # 조달방식·리픽싱·미상환 잔액 플래그
            if "제3자배정" in plain_all[:12000]:
                meta_parts.append("제3자배정")
            elif "주주배정" in plain_all[:12000]:
                meta_parts.append("주주배정")
            if "사모" in plain_all[:12000]:
                meta_parts.append("사모")
            if "전환가액조정" in _norm_label(plain_all[:25000]) or "시가하락" in _norm_label(plain_all[:25000]):
                refix_m = re.search(r"(?:최저|하한)[^0-9]{0,20}(\d{2,3}(?:\.\d+)?)\s*%", plain_all)
                meta_parts.append(f"리픽싱({refix_m.group(1)}%)" if refix_m else "리픽싱있음")
            if "미상환" in plain_all[-15000:]:
                meta_parts.append("미상환잔액기재")

    elif signal_type == "GOVERNANCE_RISK":
        period = _find_period(pairs, ("영업정지기간", "정지기간", "회생"), allow_maturity=False)
        if period:
            meta_parts.append(period)
        ratio_pct = _find_number(
            pairs,
            ("최근매출액대비", "매출액대비", "감자비율"),
            _PCT_EXCLUDE_LABELS,
            is_pct=True,
        )
        _, reason = _find_value_str(pairs, ("사유", "조치내용", "위반내용"), ("정정전",))
        if reason:
            purpose = reason[:32]

    meta_text = " | ".join([p for p in meta_parts if p])[:140]
    grade = _evaluate_grade(signal_type, report_nm, amount_krw, ratio_pct, purpose, meta_text, cfg)
    has_any = any([amount_krw is not None, ratio_pct is not None, bool(purpose), bool(meta_text)])
    status = "OK" if has_any else "NO_DATA"

    return {
        "amount_krw": round(amount_krw, 0) if amount_krw is not None else np.nan,
        "ratio_pct": round(ratio_pct, 2) if ratio_pct is not None else np.nan,
        "currency": currency,
        "purpose": purpose[:120],
        "meta_text": meta_text,
        "detail_grade": grade,
        "parse_status": status,
    }


def fetch_document_xml(
    session: requests.Session,
    api_key: str,
    rcept_no: str,
    max_retries: int = 2,
    backoff_sec: float = 1.0,
) -> tuple[str, str]:
    """(본문 XML 텍스트, 상태['OK'|'RATE_LIMIT'|'NOT_FOUND'|'ERR']) 반환."""
    params = {"crtfc_key": api_key, "rcept_no": rcept_no}
    for attempt in range(max_retries + 1):
        try:
            resp = session.get(DART_DOCUMENT_URL, params=params, timeout=25)
            if resp.status_code == 429:
                if attempt < max_retries:
                    time.sleep(backoff_sec * (attempt + 1))
                    continue
                return "", "RATE_LIMIT"
            resp.raise_for_status()
            content = resp.content or b""
            # 정상 응답은 ZIP(PK\x03\x04); XML 에러 페이지는 텍스트로 반환됨
            if content[:2] != b"PK":
                err_txt = _decode_bytes(content)
                st_m = _XML_STATUS_RE.search(err_txt)
                msg_m = _XML_MSG_RE.search(err_txt)
                st_code = st_m.group(1) if st_m else "UNKNOWN"
                if st_code == "020":
                    print(f"[ERROR] OpenDART 일일 호출 한도 초과(020): {msg_m.group(1) if msg_m else ''}", flush=True)
                    return "", "RATE_LIMIT"
                if st_code in ("013", "014"):
                    return "", "NOT_FOUND"
                if attempt < max_retries:
                    time.sleep(backoff_sec * (attempt + 1))
                    continue
                return "", f"API_{st_code}"
            return _extract_main_xml_text(content, rcept_no), "OK"
        except Exception:
            if attempt < max_retries:
                time.sleep(backoff_sec * (attempt + 1))
                continue
            return "", "ERR"
    return "", "ERR"


def load_details() -> pd.DataFrame:
    if not os.path.exists(DETAIL_PATH):
        return pd.DataFrame(columns=DETAIL_COLS)
    df = pd.read_csv(DETAIL_PATH, dtype={"rcept_no": str, "stock_code": str})
    for c in DETAIL_COLS:
        if c not in df.columns:
            df[c] = "" if c not in ("amount_krw", "ratio_pct") else np.nan
    df = df[DETAIL_COLS].copy()
    df["rcept_no"] = df["rcept_no"].astype(str).str.strip()
    df["stock_code"] = df["stock_code"].astype(str).str.strip().str.zfill(6)
    df["amount_krw"] = pd.to_numeric(df["amount_krw"], errors="coerce")
    df["ratio_pct"] = pd.to_numeric(df["ratio_pct"], errors="coerce")
    for c in ("event_date", "signal_type", "currency", "purpose", "meta_text", "detail_grade", "parse_status", "parsed_at"):
        df[c] = df[c].fillna("").astype(str)
    return df.drop_duplicates(subset=["rcept_no"], keep="last").reset_index(drop=True)


def save_details(details: pd.DataFrame):
    os.makedirs(os.path.dirname(DETAIL_PATH), exist_ok=True)
    out = details[DETAIL_COLS].copy()
    out = out.sort_values(["event_date", "rcept_no"]).drop_duplicates(subset=["rcept_no"], keep="last")
    out.to_csv(DETAIL_PATH, index=False, encoding="utf-8-sig")


def update_details(
    ledger: pd.DataFrame,
    details: pd.DataFrame,
    api_key: str,
    cfg: dict,
    max_fetch: int | None = None,
    prioritize_recent: bool = True,
) -> tuple[pd.DataFrame, bool]:
    """미파싱(또는 일시 오류 재시도 대상) 공시의 DART 원문을 병렬 파싱해 캐시 갱신."""
    dp = cfg.get("detail_parser", {})
    if not dp.get("enabled", True) or ledger.empty:
        return details, False

    limit = int(max_fetch if max_fetch is not None else dp.get("daily_max_fetch", 40))
    if limit <= 0:
        return details, False

    done_ids = set()
    if not details.empty:
        # RATE_LIMIT·ERR·API_* 일시 오류는 다음 실행 시 자동 재시도 가능하게 제외
        terminal = details["parse_status"].isin(["OK", "NO_DATA", "NOT_FOUND"])
        done_ids = set(details.loc[terminal, "rcept_no"].astype(str))

    cand = ledger[~ledger["rcept_no"].astype(str).isin(done_ids)].copy()
    if cand.empty:
        print("[DETAIL] 미파싱 신규 공시 없음.", flush=True)
        return details, False

    cand = cand.sort_values(["event_date", "rcept_no"], ascending=not prioritize_recent).head(limit)
    sleep_sec = float(dp.get("request_sleep_sec", 0.25))
    max_workers = max(1, int(dp.get("max_workers", 3)))
    max_retries = int(dp.get("max_retries", 2))
    backoff_sec = float(dp.get("retry_backoff_sec", 1.0))

    print(
        f"[DETAIL] 원문 파싱 시작: 대상 {len(cand)}건 (workers={max_workers}, sleep={sleep_sec}s)",
        flush=True,
    )

    rate_limited = threading.Event()
    local_tls = threading.local()

    def _get_session() -> requests.Session:
        sess = getattr(local_tls, "session", None)
        if sess is None:
            sess = requests.Session()
            sess.headers.update({"User-Agent": "Mozilla/5.0"})
            local_tls.session = sess
        return sess

    def _job(row_dict: dict) -> dict | None:
        if rate_limited.is_set():
            return None
        rno = str(row_dict["rcept_no"]).strip()
        sess = _get_session()
        xml_txt, st = fetch_document_xml(sess, api_key, rno, max_retries=max_retries, backoff_sec=backoff_sec)
        time.sleep(sleep_sec)
        now_s = datetime.now(KST).strftime("%Y-%m-%d %H:%M")

        if st == "RATE_LIMIT":
            rate_limited.set()
            return None
        if st != "OK":
            return {
                "rcept_no": rno,
                "event_date": str(row_dict["event_date"]),
                "stock_code": str(row_dict["stock_code"]).zfill(6),
                "signal_type": str(row_dict["signal_type"]),
                "amount_krw": np.nan,
                "ratio_pct": np.nan,
                "currency": "",
                "purpose": "",
                "meta_text": "",
                "detail_grade": "UNKNOWN",
                "parse_status": st,
                "parsed_at": now_s,
            }

        ext = extract_disclosure_detail(str(row_dict["report_nm"]), str(row_dict["signal_type"]), xml_txt, cfg)
        return {
            "rcept_no": rno,
            "event_date": str(row_dict["event_date"]),
            "stock_code": str(row_dict["stock_code"]).zfill(6),
            "signal_type": str(row_dict["signal_type"]),
            "amount_krw": ext["amount_krw"],
            "ratio_pct": ext["ratio_pct"],
            "currency": ext["currency"],
            "purpose": ext["purpose"],
            "meta_text": ext["meta_text"],
            "detail_grade": ext["detail_grade"],
            "parse_status": ext["parse_status"],
            "parsed_at": now_s,
        }

    records = cand[["rcept_no", "event_date", "stock_code", "signal_type", "report_nm"]].to_dict("records")
    new_rows = []
    done_cnt = 0
    ok_cnt = 0

    with ThreadPoolExecutor(max_workers=max_workers) as executor:
        futures = [executor.submit(_job, rec) for rec in records]
        for fut in as_completed(futures):
            res = fut.result()
            done_cnt += 1
            if res is not None:
                new_rows.append(res)
                if res["parse_status"] == "OK":
                    ok_cnt += 1
            if done_cnt % 25 == 0 or done_cnt == len(records):
                print(f"[DETAIL] 진행 {done_cnt}/{len(records)} (OK={ok_cnt})", flush=True)

    if not new_rows:
        return details, False

    new_df = pd.DataFrame(new_rows, columns=DETAIL_COLS)
    merged = new_df if details.empty else pd.concat([details, new_df], ignore_index=True)
    merged = merged.drop_duplicates(subset=["rcept_no"], keep="last").reset_index(drop=True)
    print(f"[DETAIL] 완료: 신규/갱신 {len(new_rows)}건 (OK={ok_cnt}, 누적={len(merged)}건)", flush=True)
    return merged, True


def format_detail_summary(detail_row: dict | None) -> str:
    if not detail_row:
        return "-"
    parts = []
    amt = detail_row.get("amount_krw")
    ratio = detail_row.get("ratio_pct")
    ccy = str(detail_row.get("currency") or "")
    purp = str(detail_row.get("purpose") or "").strip()
    meta = str(detail_row.get("meta_text") or "").strip()

    if amt is not None and not pd.isna(amt) and float(amt) > 0:
        parts.append(format_krw_short(amt))
    elif ccy == "FX":
        parts.append("외화(원문확인)")
    if ratio is not None and not pd.isna(ratio):
        parts.append(f"{float(ratio):.1f}%")
    if purp:
        parts.append(purp[:28])
    if meta:
        parts.append(meta[:36])
    return " / ".join(parts) if parts else "-"


def enrich_targets_with_details(items: list[dict], ledger: pd.DataFrame, details: pd.DataFrame) -> list[dict]:
    """타겟 리스트에 rcept_no·report_nm·DART 링크·원문 핵심·detail_grade 결합 (구 scorer 호환)."""
    detail_map = {}
    if not details.empty:
        for rec in details.to_dict("records"):
            detail_map[str(rec["rcept_no"])] = rec

    key_to_ledger = {}
    rno_to_nm = {}
    if not ledger.empty:
        for rec in ledger[["rcept_no", "event_date", "stock_code", "signal_type", "report_nm"]].to_dict("records"):
            rno = str(rec["rcept_no"]).strip()
            rno_to_nm[rno] = str(rec["report_nm"])
            k = (str(rec["event_date"]), str(rec["stock_code"]).zfill(6), str(rec["signal_type"]))
            key_to_ledger[k] = (rno, str(rec["report_nm"]))

    enriched = []
    for x in items:
        item = dict(x)
        rno = str(item.get("rcept_no") or "").strip()
        rep_nm = str(item.get("report_nm") or "").strip()
        if not rno:
            k = (str(item.get("event_date", "")), str(item.get("stock_code", "")).zfill(6), str(item.get("signal_type", "")))
            found = key_to_ledger.get(k)
            if found:
                rno, rep_nm = found
        elif not rep_nm:
            rep_nm = rno_to_nm.get(rno, "")

        drow = detail_map.get(rno)
        item["rcept_no"] = rno
        item["report_nm"] = rep_nm
        item["dart_url"] = f"{DART_VIEWER_BASE}{rno}" if rno else ""
        item["detail_grade"] = str(drow.get("detail_grade") or "PENDING") if drow else "PENDING"
        item["detail_summary"] = format_detail_summary(drow)
        enriched.append(item)
    return enriched
