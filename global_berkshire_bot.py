import os, io, re, json, time, math, zipfile, smtplib, requests
import yfinance as yf
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart
from googleapiclient.discovery import build
from google import genai

# ==============================================================================
# 1. 환경변수 및 사용자 설정 (GitHub Secrets에서 자동 로드)
# ==============================================================================
DART_API_KEY   = os.environ.get("DART_API_KEY", "").strip()
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()
GOOGLE_DOC_ID  = os.environ.get("GOOGLE_DOC_ID", "").strip()

# 네이버 메일 발송 설정 (pakjuny@naver.com 전용)
NAVER_EMAIL    = os.environ.get("NAVER_EMAIL", "pakjuny@naver.com").strip()
NAVER_APP_PASS = os.environ.get("NAVER_APP_PASS", "").strip()
RECEIVER_EMAIL = "pakjuny@naver.com"

# 무인 서버(GitHub Actions)용 구글 서비스 계정 JSON (미설정 시 Google Docs 단계 자동 생략)
GCP_SA_JSON    = os.environ.get("GCP_SA_JSON", "").strip()

# ==============================================================================
# 2. API 엔드포인트 및 시간 설정 (복사·붙여넣기 줄바꿈 방지 분리 표기)
# ==============================================================================
DART_API_BASE  = "https://" + "opendart.fss.or.kr/api"
DART_VIEW_BASE = "https://" + "dart.fss.or.kr/dsaf001/main.do?rcpNo="
NAVER_M_BASE   = "https://" + "m.stock.naver.com/api/stock"
SEC_SUB_BASE   = "https://" + "data.sec.gov/submissions"
SEC_ARCH_BASE  = "https://" + "www.sec.gov/Archives/edgar/data"

SEC_HEADERS = {"User-Agent": "GlobalBerkshireAudit/2.3 (pakjuny@naver.com)", "Accept-Encoding": "gzip, deflate"}
KST = timezone(timedelta(hours=9))
NOW_DT = datetime.now(KST)
NOW_KST = NOW_DT.strftime("%Y-%m-%d %H:%M:%S KST")
TODAY_STR = NOW_DT.strftime("%Y%m%d")
BGN_STR = (NOW_DT - timedelta(days=90)).strftime("%Y%m%d")
TODAY_DASH = NOW_DT.strftime("%Y-%m-%d")

# ==============================================================================
# 3. 한·미·일·대만 통합 추적 유니버스 (절대금액 배제 · 상대비중/트랙 기준)
# ==============================================================================
GLOBAL_UNIVERSE = {
    # [한국 코어 보유군: 합계 100.0%]
    "016590": {"name": "신대양제지", "market": "KR", "role": "코어 보유 (현행 28.8% | 목표 25~29%)", "track": "공개매수/소각잠재"},
    "111710": {"name": "남화산업",   "market": "KR", "role": "코어 1순위 (현행 29.7% | 목표 24~30%)", "track": "고배당+소액상폐"},
    "028100": {"name": "동아지질",   "market": "KR", "role": "코어 2순위 (현행 23.7% | 목표 21~24%)", "track": "PEF회수+소각실행"},
    "007700": {"name": "F&F홀딩스",  "market": "KR", "role": "코어 3순위 (현행 17.8% | 목표 18~20%)", "track": "매도청구+배당성장"},

    # [한국 신규 관찰군: 목표 밴드 각 0~5%]
    "078000": {"name": "텔코웨어",   "market": "KR", "role": "신규 관찰 (목표 밴드 0~5%)", "track": "배당성장+자사주상폐"},
    "051370": {"name": "KJ정밀",     "market": "KR", "role": "신규 관찰 (목표 밴드 0~5%)", "track": "자산가치+배당성장"},
    "015360": {"name": "INVENI",     "market": "KR", "role": "신규 관찰 (목표 밴드 0~5%)", "track": "지주밸류업+배당성장"},
    "036530": {"name": "SNT홀딩스",  "market": "KR", "role": "신규 관찰 (목표 밴드 0~5%)", "track": "고배당성장+자사주소각"},

    # [글로벌(미국·일본·대만) 확장 컨설팅군]
    "BRK-B":   {"name": "버크셔 해서웨이 B", "market": "US", "role": "글로벌 관찰 (목표 0~10%)", "track": "자본배분+현금창출", "cik": "0001067983"},
    "KO":      {"name": "코카콜라",          "market": "US", "role": "글로벌 관찰 (목표 0~5%)",  "track": "배당왕+해자",      "cik": "0000021344"},
    "8058.T":  {"name": "미쓰비시상사",      "market": "JP", "role": "일본 관찰 (목표 0~5%)",    "track": "버핏일본+주주환원"},
    "2330.TW": {"name": "TSMC",              "market": "TW", "role": "대만 관찰 (목표 0~5%)",    "track": "독점해자+배당성장"},
}

session = requests.Session()
TRIGGER_WORDS = ("배당", "공개매수", "소각", "자기주식", "단기차입금", "대량보유", "최대주주", "기업가치제고", "교환사채", "유상증자", "분할")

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

# ==============================================================================
# 4. 실시간 데이터 수집 모듈 (한국 OpenDART + 미국 SEC EDGAR + 일본·대만)
# ==============================================================================
def get_corp_map():
    res = session.get(f"{DART_API_BASE}/corpCode.xml", params={"crtfc_key": DART_API_KEY}, timeout=25)
    with zipfile.ZipFile(io.BytesIO(res.content)) as zf:
        root = ET.fromstring(zf.read("CORPCODE.xml"))
    return {
        (x.findtext("stock_code") or "").strip(): (x.findtext("corp_code") or "").strip()
        for x in root.findall("list") if len((x.findtext("stock_code") or "").strip()) == 6
    }

def fetch_kr_stock(code, meta, corp_map):
    cur_price = 0
    try:
        pr = session.get(f"{NAVER_M_BASE}/{code}/basic", headers={"User-Agent": "Mozilla/5.0"}, timeout=10).json()
        cur_price = int(str(pr.get("closePrice", "0")).replace(",", ""))
    except Exception:
        pass

    cc = corp_map.get(code, "")
    disclosures, today_alerts = [], []
    if cc:
        try:
            dl = session.get(f"{DART_API_BASE}/list.json", params={
                "crtfc_key": DART_API_KEY, "corp_code": cc, "bgn_de": BGN_STR, "end_de": TODAY_STR, "page_count": 25
            }, timeout=15).json()
            if isinstance(dl, dict) and dl.get("status") == "000":
                for d in (dl.get("list") or []):
                    rdt = (d.get("rcept_dt") or "").strip()
                    rnm = (d.get("report_nm") or "").strip()
                    rno = (d.get("rcept_no") or "").strip()
                    item = {
                        "date": rdt,
                        "title": rnm,
                        "doc_id": rno,
                        "is_today": (rdt == TODAY_STR),
                        "is_trigger": any(w in rnm for w in TRIGGER_WORDS),
                        "url": f"{DART_VIEW_BASE}{rno}"
                    }
                    disclosures.append(item)
                    if rdt == TODAY_STR:
                        today_alerts.append(item)
        except Exception as e:
            print(f"[경고] {meta['name']}({code}) DART 조회 예외: {e}")

    return {
        "ticker": code, "name": meta["name"], "market": "KR",
        "role": meta["role"], "track": meta["track"],
        "currency": "KRW", "current_price": cur_price,
        "today_disclosures_count": len(today_alerts),
        "today_disclosures": today_alerts,
        "recent_90d_disclosures": disclosures[:8]
    }

def fetch_global_stock(ticker, meta):
    info_summary = {}
    try:
        tk = yf.Ticker(ticker)
        inf = tk.info or {}
        price = inf.get("currentPrice") or inf.get("regularMarketPrice")
        div_rate = inf.get("dividendRate")
        raw_dy = inf.get("dividendYield")

        if price and div_rate:
            norm_dy = safe_round((float(div_rate) / float(price)) * 100, 2)
        elif raw_dy is not None:
            f_dy = float(raw_dy)
            norm_dy = safe_round(f_dy * 100, 2) if f_dy < 0.3 else safe_round(f_dy, 2)
        else:
            norm_dy = None

        raw_payout = inf.get("payoutRatio")
        raw_roe = inf.get("returnOnEquity")

        info_summary = {
            "currency": inf.get("currency", "USD"),
            "current_price": safe_round(price, 2),
            "trailing_pe": safe_round(inf.get("trailingPE"), 2),
            "price_to_book": safe_round(inf.get("priceToBook"), 2),
            "dividend_yield_pct": norm_dy,
            "payout_ratio_pct": safe_round(float(raw_payout) * 100, 1) if raw_payout is not None else None,
            "roe_pct": safe_round(float(raw_roe) * 100, 1) if raw_roe is not None else None,
            "debt_to_equity": safe_round(inf.get("debtToEquity"), 1),
            "free_cashflow": inf.get("freeCashflow"),
        }
    except Exception as e:
        info_summary["error"] = str(e)

    disclosures, today_alerts = [], []
    if meta["market"] == "US" and meta.get("cik"):
        cik_padded = str(meta["cik"]).zfill(10)
        try:
            time.sleep(0.35)
            sec_resp = session.get(f"{SEC_SUB_BASE}/CIK{cik_padded}.json", headers=SEC_HEADERS, timeout=15)
            if sec_resp.status_code == 200 and sec_resp.text.strip().startswith("{"):
                sec_data = sec_resp.json()
                recent = sec_data.get("filings", {}).get("recent", {})
                for fm, dt, acc, pdoc in zip(
                    (recent.get("form") or [])[:25],
                    (recent.get("filingDate") or [])[:25],
                    (recent.get("accessionNumber") or [])[:25],
                    (recent.get("primaryDocument") or [])[:25]
                ):
                    if fm in ("10-K", "10-Q", "8-K", "SC 13D", "SC 13D/A", "SC 13G", "DEF 14A"):
                        acc_clean = acc.replace("-", "")
                        item = {
                            "date": dt, "title": f"SEC Form {fm}", "doc_id": acc,
                            "is_today": (dt == TODAY_DASH),
                            "url": f"{SEC_ARCH_BASE}/{int(cik_padded)}/{acc_clean}/{pdoc}"
                        }
                        disclosures.append(item)
                        if dt == TODAY_DASH:
                            today_alerts.append(item)
        except Exception as e:
            print(f"[안내] {meta['name']}({ticker}) SEC 폴백 전환: {e}")

    if not disclosures:
        try:
            for n in (yf.Ticker(ticker).news or [])[:6]:
                c = n.get("content") if isinstance(n.get("content"), dict) else n
                pub_dt = str(c.get("pubDate") or "")[:10]
                if not pub_dt and c.get("providerPublishTime"):
                    pub_dt = datetime.fromtimestamp(c["providerPublishTime"], tz=KST).strftime("%Y-%m-%d")
                title = c.get("title", "")
                canon = c.get("canonicalUrl")
                link = canon.get("url", "") if isinstance(canon, dict) else c.get("link", "")
                item = {"date": pub_dt, "title": title, "doc_id": "YF_NEWS", "is_today": (pub_dt == TODAY_DASH), "url": link}
                disclosures.append(item)
                if pub_dt == TODAY_DASH:
                    today_alerts.append(item)
        except Exception:
            pass

    return {
        "ticker": ticker, "name": meta["name"], "market": meta["market"],
        "role": meta["role"], "track": meta["track"],
        "valuation_and_fundamentals": info_summary,
        "today_disclosures_count": len(today_alerts),
        "today_disclosures": today_alerts,
        "recent_disclosures_or_filings": disclosures[:6]
    }

# ==============================================================================
# 5. Google Docs(노트북 동기화) + 네이버 메일(pakjuny@naver.com) 발송 모듈
# ==============================================================================
def update_google_doc(doc_id, text):
    if not doc_id or not GCP_SA_JSON:
        print("ℹ️ Google Docs 서비스 계정 미설정 — Google Docs 동기화 건너뜀 (네이버 메일 발송 진행)")
        return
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
        print("✅ [Google Docs 덮어쓰기 완료]")
    except Exception as e:
        print(f"⚠️ [Google Docs 동기화 예외 - 이메일 발송 계속 진행]: {e}")

def send_naver_email(subject, body_text):
    if not NAVER_APP_PASS:
        raise ValueError("NAVER_APP_PASS 시크릿이 등록되지 않았습니다.")
    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = NAVER_EMAIL
    msg["To"] = RECEIVER_EMAIL
    msg.attach(MIMEText(body_text, "plain", "utf-8"))

    with smtplib.SMTP_SSL("smtp.naver.com", 465, timeout=20) as server:
        server.login(NAVER_EMAIL, NAVER_APP_PASS)
        server.sendmail(NAVER_EMAIL, [RECEIVER_EMAIL], msg.as_string())
    print(f"✅ [네이버 메일 발송 완료] 수신처: {RECEIVER_EMAIL}")

# ==============================================================================
# 6. 메인 실행 파이프라인 (최신 Gemini 모델 자동 폴백 탑재)
# ==============================================================================
def generate_report_with_fallback(client, prompt):
    candidate_models = ["gemini-3.8-flash", "gemini-3.0-flash", "gemini-2.5-flash"]
    last_err = None
    for m_name in candidate_models:
        try:
            print(f"🤖 모델 호출 시도: {m_name}")
            resp = client.models.generate_content(model=m_name, contents=prompt)
            if resp and getattr(resp, "text", None):
                return resp.text, m_name
        except Exception as e:
            print(f"⚠️ {m_name} 호출 실패 ({e}) -> 다음 모델로 전환")
            last_err = e
    raise RuntimeError(f"모든 Gemini 모델 호출 실패: {last_err}")

def main():
    if not DART_API_KEY or not GEMINI_API_KEY:
        raise ValueError("GitHub Secrets에 DART_API_KEY와 GEMINI_API_KEY를 먼저 등록하세요.")

    print(f"⏳ [1/3] 한·미·일·대만 실시간 공시·시세 수집 시작 ({NOW_KST})...")
    corp_map = get_corp_map()
    all_records = []
    for tkr, meta in GLOBAL_UNIVERSE.items():
        if meta["market"] == "KR":
            all_records.append(fetch_kr_stock(tkr, meta, corp_map))
        else:
            all_records.append(fetch_global_stock(tkr, meta))
        time.sleep(0.15)

    print("🧠 [2/3] AI 버크셔 4인 거장 + '깐깐한 김이사' 오늘의 공시 & 관찰종목 감사 중...")
    client = genai.Client(api_key=GEMINI_API_KEY)
    prompt = f"""
너는 가치투자 대가 4인(워렌 버핏, 찰리 멍거, 단융핑, 리루)의 'AI 버크셔(investment-team)' 위원회이자,
증거기반 특수상황 감사관('깐깐한 김이사')이다.
[절대 원칙]:
1. 절대 투자금액(원화/외화 평가액·주수)은 일절 표기하지 말고, 오직 상대 비중(%)·멀티플(PER/PBR)·배당률(%)·기대수익률(%) 기준으로만 작성하라.
2. 아래 원장에 없는 재무/공시 수치는 절대 추정하지 말고 '원문 미확인(N/A)'으로 표기하라.

[기준 시각]: {NOW_KST}
[실시간 통합 원장]:
{json.dumps(all_records, ensure_ascii=False, indent=2)}

아래 4개 섹션 구조로 정교하고 간결하게 브리핑을 작성하라:
1. **[🚨 오늘의 공시 & 긴급 모니터링 요약]**: `today_disclosures_count >= 1`인 종목 또는 최근 90일 내 핵심 트리거/Red Flag(배당·공개매수·자사주소각·EB·유상증자)가 포착된 주요 관찰 종목을 최상단에 집중 브리핑하라. (오늘 신규 공시가 없으면 "금일 신규 공시 없음 — 기존 핵심 트리거 추적 유지" 명시)
2. **[국내 코어 4종목 & 신규 관찰 4종목 실시간 점검표]**: 현재가, 목표 비중 밴드 대비 리밸런싱 필요 여부, 최신 DART 공시(접수번호 `doc_id` 포함) 및 Red Flag 점검.
3. **[해외(미국·일본·대만) 확장 종목 실시간 밸류에이션 & 4인 거장 코멘트]**: 실시간 PER, PBR, 배당률, ROE, SEC EDGAR 공시 근거 및 2030년 체제 전환 관점 의견.
4. **[자기감사(Self-Audit) 출처 부록]**: 인용된 모든 공시·데이터의 `doc_id` 출처 및 N/A 항목 명시.
"""
    report_text, used_model = generate_report_with_fallback(client, prompt)
    final_report = f"# 📊 [12시간 정기 브리핑] AI 버크셔 한·미·일·대만 공시·포트폴리오 감사\n- **갱신 시각:** {NOW_KST} (분석 모델: `{used_model}`)\n\n" + report_text

    print("☁️ [3/3] Google Docs 동기화 및 네이버 메일(pakjuny@naver.com) 발송 실행...")
    update_google_doc(GOOGLE_DOC_ID, final_report)
    send_naver_email(f"[AI 버크셔 공시브리핑] {NOW_DT.strftime('%m/%d %H:%M')} 주요 관찰종목 점검", final_report)
    print("\n" + "=" * 60 + "\n" + final_report)

if __name__ == "__main__":
    main()
