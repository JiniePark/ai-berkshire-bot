import os, json, tempfile, unittest
from unittest.mock import patch
from datetime import datetime, timedelta
import pandas as pd
import global_berkshire_bot as bot

class TestBerkshireBotV8(unittest.TestCase):
    def setUp(self):
        self.tmp_dir = tempfile.TemporaryDirectory()
        bot.REPORT_DIR = os.path.join(self.tmp_dir.name, "reports")
        bot.CACHE_DIR = os.path.join(self.tmp_dir.name, ".cache")
        os.makedirs(bot.REPORT_DIR, exist_ok=True)
        os.makedirs(bot.CACHE_DIR, exist_ok=True)

    def tearDown(self):
        self.tmp_dir.cleanup()

    def test_01_dart_title_vs_verified_catalyst_zero_points_on_trust_termination_and_subsidiary(self):
        # 신탁계약 해지, 자회사 공시, 내용 미확인 정정, 단순 대량보유는 긍정 가점 0.0점이어야 함
        c1 = bot.classify_dart_event("자기주식취득 신탁계약 해지 결정", body_verified=False)
        self.assertEqual(c1["event_type"], "BUYBACK_TRUST_TERMINATION")
        self.assertEqual(c1["verified_catalyst_pts"], 0.0)

        c2 = bot.classify_dart_event("자회사의 주요경영사항(자기주식 소각 결정)", body_verified=False)
        self.assertEqual(c2["issuer_scope"], "SUBSIDIARY")
        self.assertEqual(c2["verified_catalyst_pts"], 0.0)

        c3 = bot.classify_dart_event("[기재정정]주식소각결정", body_verified=False)
        self.assertTrue(c3["is_amendment"])
        self.assertEqual(c3["verified_catalyst_pts"], 0.0)

        c4 = bot.classify_dart_event("주식등의대량보유상황보고서(일반)", body_verified=False)
        self.assertEqual(c4["verified_catalyst_pts"], 0.0)

        # 제목만 탐지된 소각 공시도 원문 검증 전까지는 verified_catalyst_pts == 0.0
        c5_unver = bot.classify_dart_event("주식소각결정", body_verified=False)
        self.assertEqual(c5_unver["verification_status"], "TITLE_DETECTED")
        self.assertEqual(c5_unver["verified_catalyst_pts"], 0.0)

        # 원문 검증 완료 시에만 가점 부여
        c5_ver = bot.classify_dart_event("주식소각결정", body_verified=True, verified_positive=True, materiality="발행주식수 3.2% 소각")
        self.assertEqual(c5_ver["verification_status"], "CONTENT_VERIFIED")
        self.assertEqual(c5_ver["verified_catalyst_pts"], 4.0)

    def test_02_sec_window_filtering_before_grouping_preserves_daily_8k_and_monthly_tender(self):
        # 동일 종목(ACME)에 20일 전 공개매수(SC TO-T)와 오늘 8-K 자사주 매입이 모두 있을 때:
        # 기간 필터를 먼저 적용하므로 daily/weekly에는 오늘 8-K가 보존되고, monthly에는 더 높은 가중치의 SC TO-T가 선별됨
        sec_map = {"ACME": {"cik": "0000123456", "title": "ACME Corp"}}
        raw_docs = [
            {
                "source": "SEC_EFTS", "accession": "0000123456-26-000001", "form": "SC TO-T",
                "filed_at": bot.US_D30_DASH, "filer_cik": "0000999999", "subject_cik": "0000123456",
                "all_ciks": ["0000999999", "0000123456"], "raw_tickers": ["ACME"], "doc_url": "",
            },
            {
                "source": "SEC_EFTS", "accession": "0000123456-26-000099", "form": "8-K",
                "filed_at": bot.US_TODAY_DASH, "filer_cik": "0000123456", "subject_cik": "0000123456",
                "all_ciks": ["0000123456"], "raw_tickers": ["ACME"], "doc_url": "",
            },
        ]
        diag = {"EFTS_TENDER": {"status": "OK", "hits": 2}}
        fake_price = lambda tkr, ccy: {
            "price": 50.0, "per": 10.0, "pbr": 0.8, "roe_pct": 14.0, "div_yield_pct": 2.5,
            "ret_5d_trading_pct": 1.5, "ret_1m_cal_pct": 4.0, "ret_6m_cal_pct": 12.0,
        }
        res = bot.process_sec_documents(raw_docs, diag, sec_map, price_fetcher=fake_price)
        self.assertEqual(res["status"], "VERIFIED_OK")
        self.assertEqual(len(res["daily_top5"]), 1)
        self.assertEqual(res["daily_top5"][0]["form"], "8-K")
        self.assertEqual(res["daily_top5"][0]["filed_at"], bot.US_TODAY_DASH)
        self.assertEqual(res["monthly_top5"][0]["form"], "SC TO-T")
        self.assertEqual(res["monthly_top5"][0]["target_cik"], "0000123456")

    def test_03_sec_api_unavailable_never_reports_verified_zero(self):
        sec_map = {"ACME": {"cik": "0000123456", "title": "ACME Corp"}}
        diag = {"EFTS_TENDER": {"status": "HTTP_503", "hits": 0}, "ATOM_SC_TO-T": {"status": "ERR_Timeout", "hits": 0}}
        res = bot.process_sec_documents([], diag, sec_map)
        self.assertEqual(res["status"], "API_UNAVAILABLE")

    def test_04_macro_stale_cache_and_unavailable_never_fabricates_proxy(self):
        # 캐시에 10일 전 HY 스프레드가 있는 상태에서 실시간 실패 시 -> STALE + 실제 observed_at 유지, 가상 수치 없음
        old_date = (bot.NOW_DT.replace(tzinfo=None) - timedelta(days=10)).strftime("%Y-%m-%d")
        bot._save_macro_cache({
            "BAMLH0A0HYM2": {
                "name": "하이일드 스프레드", "series_id": "BAMLH0A0HYM2", "source": "FRED",
                "observed_at": old_date, "fetched_at": "OLD", "age_days": 10, "status": "OBSERVED",
                "reason_code": "OK", "unit": "%p", "latest": 3.45, "d1": 0.02, "w1": -0.05, "m1": -0.10, "m6": -0.30,
            }
        })
        with patch.object(bot, "fetch_fred_csv", return_value=(pd.DataFrame(), "HTTP_500")), \
             patch.object(bot, "fetch_treasury_csv_series", return_value=(pd.DataFrame(), "TREASURY_UNAVAILABLE")):
            items = bot.collect_fred_macro()
        hy = next(x for x in items if x["series_id"] == "BAMLH0A0HYM2")
        self.assertEqual(hy["status"], "STALE")
        self.assertEqual(hy["latest"], 3.45)
        self.assertIn("CACHE_FALLBACK", hy["reason_code"])

        dgs10 = next(x for x in items if x["series_id"] == "DGS10")
        self.assertEqual(dgs10["status"], "UNAVAILABLE")
        self.assertIsNone(dgs10["latest"])

    def test_05_short_price_history_returns_none_not_oldest_price(self):
        # 20거래일만 있는 신규/단기 시계열 -> 1M/6M/52W는 None 반환, 5D만 계산
        dates = pd.bdate_range(end=bot.NOW_DT.strftime("%Y-%m-%d"), periods=20)
        s = pd.Series([100.0 + i for i in range(20)], index=dates)
        m = bot.compute_series_returns(s, currency="USD")
        self.assertIsNotNone(m["ret_5d_trading_pct"])
        self.assertIsNone(m["ret_1m_cal_pct"])
        self.assertIsNone(m["ret_6m_cal_pct"])
        self.assertIsNone(m["dd_52w_pct"])

    def test_06_sector_deduplication_and_no_overlap_when_valid_sectors_under_20(self):
        # SMIC(688981.SS와 0981.HK)가 동일 issuer_group="SMIC_GROUP"이므로 반도체 업종 유효 시장은 1개로 중복 제거되어야 함
        dates = pd.bdate_range(end=bot.NOW_DT.strftime("%Y-%m-%d"), periods=200)
        up_s = pd.Series([100.0 * (1.001 ** i) for i in range(200)], index=dates)
        flat_s = pd.Series([100.0 for _ in range(200)], index=dates)
        override = {
            "^KS11": flat_s, "^GSPC": flat_s, "000300.SS": flat_s, "^N225": flat_s,
            "^TWII": flat_s, "^HSI": flat_s, "VNM": flat_s, "^BSESN": flat_s,
            "688981.SS": up_s, "0981.HK": up_s,
        }
        _, _, top_s, bot_s, _, _ = bot.collect_country_sector_leaders(series_override=override)
        # 유효 업종이 1개(반도체)뿐이므로 top/bottom 겹침이 0건이어야 함
        top_names = {x["sector"] for x in top_s}
        bot_names = {x["sector"] for x in bot_s}
        self.assertEqual(len(top_names & bot_names), 0)

    def test_07_watchlist_audit_detects_header_mismatch_and_separates_pref_spread(self):
        wl_path = os.path.join(self.tmp_dir.name, "wl_test.json")
        with open(wl_path, "w", encoding="utf-8") as f:
            json.dump({
                "schema_version": "test-1.0",
                "total_tickers": 99,
                "unique_parent_groups": 88,
                "l2_overlap_count": 5,
                "stocks": [
                    {"ticker": "015360", "name": "INVENI", "market": "KR", "exchange": "KOSPI", "is_held": True, "layer": "L1+L2", "parent_ticker": "015360", "eval_profile": "HOLDCO_ASSET"},
                    {"ticker": "011785", "name": "금호석유우", "market": "KR", "exchange": "KOSPI", "is_held": False, "is_preferred": True, "parent_ticker": "011780", "parent_name": "금호석유", "track": "PREF_SPREAD"},
                ]
            }, f, ensure_ascii=False)
        old_cands = list(bot.WATCHLIST_CANDIDATES)
        bot.WATCHLIST_CANDIDATES = [wl_path]
        try:
            stocks, audit = bot.load_watchlist_with_audit()
            self.assertFalse(audit["is_fallback"])
            self.assertEqual(audit["input_count"], 2)
            self.assertEqual(audit["preferred_input_count"], 1)
            self.assertTrue(any("total_tickers" in m for m in audit["header_mismatches"]))
            self.assertTrue(any("unique_parent_groups" in m for m in audit["header_mismatches"]))
        finally:
            bot.WATCHLIST_CANDIDATES = old_cands

    def test_08_ai_hallucinated_ticker_or_doc_id_is_rejected_and_replaced_with_fallback(self):
        fake_ai_output = {
            "SEC0": {"candidate_ids": [], "doc_ids": [], "reason_code": "MACRO_OK", "evidence_fields": ["latest"], "summary": "정상 검증된 거시 요약."},
            "SEC1": {"candidate_ids": ["999999"], "doc_ids": [], "reason_code": "FAKE_TICKER", "evidence_fields": ["price"], "summary": "존재하지 않는 999999 언급."},
            "SEC2": {"candidate_ids": ["015360"], "doc_ids": ["20269999999999"], "reason_code": "FAKE_DOC", "evidence_fields": ["doc_id"], "summary": "존재하지 않는 공시번호 언급."},
        }
        secs, diag = bot.validate_ai_commentary_payload(fake_ai_output, valid_tickers={"015360"}, valid_doc_ids={"20260101000001"})
        self.assertIn("SEC0", diag["accepted"])
        self.assertTrue(any(r.startswith("SEC1:UNREGISTERED_REF") for r in diag["rejected"]))
        self.assertTrue(any(r.startswith("SEC2:UNREGISTERED_REF") for r in diag["rejected"]))
        self.assertNotIn("999999", secs["SEC1"])

    def test_09_dry_run_and_idempotency_prevent_duplicate_sends(self):
        dummy_payload = {
            "watchlist_audit": {"is_fallback": False, "rankable_common_count": 1, "input_sha256": "a"*64, "input_sha256_short": "a"*16},
            "core_and_watch_8": [{} for _ in bot.CORE_WATCH_UNIVERSE],
            "dividend_common_top30": [{"rank": 1, "ticker": "015360", "name": "INVENI", "score_28": 18.0}],
            "new_radar": {"us": {"source_diagnostics": {}}, "kr": {"coverage_status": "COMPLETE"}},
            "ai_validation": {},
        }
        sent_calls = {"email": 0, "docs": 0}
        def _fake_email(subj, md, html):
            sent_calls["email"] += 1
            return "SENT"
        def _fake_docs(md):
            sent_calls["docs"] += 1
            return "SENT"

        # 1) DRY_RUN=True -> 외부 전송 0회, 로컬 파일만 저장
        bot.DRY_RUN = True
        st_dry, paths = bot.execute_delivery_and_state_control("# md", "<html></html>", dummy_payload, email_sender=_fake_email, docs_writer=_fake_docs)
        self.assertEqual(sent_calls["email"], 0)
        self.assertEqual(sent_calls["docs"], 0)
        self.assertFalse(st_dry["rank_state_updated"])
        self.assertTrue(os.path.exists(paths["json"]))

        # 2) DRY_RUN=False 첫 실행 -> 각 1회 발송 및 랭킹 상태 갱신
        bot.DRY_RUN = False
        st_live1, _ = bot.execute_delivery_and_state_control("# md", "<html></html>", dummy_payload, email_sender=_fake_email, docs_writer=_fake_docs)
        self.assertEqual(sent_calls["email"], 1)
        self.assertEqual(sent_calls["docs"], 1)
        self.assertTrue(st_live1["email_sent"])
        self.assertTrue(st_live1["rank_state_updated"])

        # 3) 동일 실행 키 재시도 -> 중복 발송 차단(여전히 1회 유지)
        st_live2, _ = bot.execute_delivery_and_state_control("# md", "<html></html>", dummy_payload, email_sender=_fake_email, docs_writer=_fake_docs)
        self.assertEqual(sent_calls["email"], 1)
        self.assertEqual(sent_calls["docs"], 1)
        self.assertEqual(st_live2["email_channel_state"], "SKIPPED_SENT")

if __name__ == "__main__":
    unittest.main()
