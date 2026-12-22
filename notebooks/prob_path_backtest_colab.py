# %% [1] 환경 세팅 (Google Colab에서 실행)
# Private 저장소는 Colab 왼쪽 열쇠(Secrets)에 GITHUB_TOKEN 등록 후 실행하세요.
import os
import subprocess
import sys

REPO_SLUG = "JiniePark/ai-berkshire-bot"
REPO_DIR = "/content/ai-berkshire-bot"

try:
    from google.colab import userdata
    gh_token = userdata.get("GITHUB_TOKEN")
except Exception:
    gh_token = None

if not os.path.exists(REPO_DIR):
    clone_url = (
        f"https://{gh_token}@github.com/{REPO_SLUG}.git"
        if gh_token
        else f"https://github.com/{REPO_SLUG}.git"
    )
    subprocess.run(["git", "clone", "--depth", "1", clone_url, REPO_DIR], check=True)
else:
    subprocess.run(["git", "-C", REPO_DIR, "pull", "--ff-only"], check=True)

os.chdir(REPO_DIR)
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

print("작업 경로:", os.getcwd())

# %% [2] 백테스트 실행 (원장 + event_details 자동 조인)
import numpy as np
import pandas as pd
import matplotlib.pyplot as plt

from prob_engine.backtest_path import run_backtest

summary, trades_df, grid_df = run_backtest(
    entry_modes=["T0_CLOSE", "T1_OPEN", "T1_OPEN_GAP_FILTER"],
    tie_mode="conservative",          # "optimistic"으로 바꿔 민감도 비교 가능
    signal_filter=None,               # 특정 시그널만 예: ["ORDER_WIN", "BUYBACK_BURN"]
    split_date="2026-07-01",
    cooldown_days=20,                 # 동일 종목 20일 내 중복 진입 방지
    save_outputs=True,
)

print("=== 메타 정보 ===")
print(summary["meta"])
print("\n=== 진입 방식 비교 ===")
display(pd.DataFrame(summary["by_entry_mode"]).T)
print("\n=== 시그널 유형별 성과 (T1_OPEN_GAP_FILTER) ===")
display(pd.DataFrame(summary["by_signal"]).T)
print("\n=== 원문 등급 필터 전후 비교 ===")
display(pd.DataFrame(summary["by_grade"]).T)
print("\n=== Walk-Forward (IS vs OOS) ===")
display(pd.DataFrame(summary["walk_forward"]).T)

# %% [3] TP × SL 세후 기대값 히트맵 (matplotlib 전용)
hm = grid_df[grid_df["entry_mode"] == "T1_OPEN_GAP_FILTER"]
if not hm.empty:
    piv = hm.pivot(index="tp_pct", columns="sl_pct", values="expectancy").sort_index(ascending=False)
    fig, ax = plt.subplots(figsize=(8, 5))
    im = ax.imshow(piv.values, cmap="RdYlGn", vmin=-5, vmax=5, aspect="auto")
    ax.set_xticks(range(len(piv.columns)))
    ax.set_xticklabels([f"{int(c)}%" for c in piv.columns])
    ax.set_yticks(range(len(piv.index)))
    ax.set_yticklabels([f"+{int(r)}%" for r in piv.index])
    ax.set_xlabel("Stop Loss (%)")
    ax.set_ylabel("Take Profit (%)")
    ax.set_title("Net Expectancy (%) Heatmap | T1_OPEN_GAP_FILTER (conservative)")
    for i in range(piv.shape[0]):
        for j in range(piv.shape[1]):
            v = piv.values[i, j]
            ax.text(j, i, f"{v:+.2f}%" if pd.notna(v) else "-", ha="center", va="center", fontsize=9)
    plt.colorbar(im, ax=ax, label="Net Expectancy (%)")
    plt.tight_layout()
    plt.show()

# %% [4] 진입 시점별 기대값 & 원문 등급 비교 차트
fig, axes = plt.subplots(1, 2, figsize=(12, 4))

entry_df = pd.DataFrame(summary["by_entry_mode"]).T
if not entry_df.empty:
    axes[0].bar(entry_df.index, entry_df["expectancy"], color=["#9e9e9e", "#4285f4", "#0f9d58"])
    axes[0].axhline(0, color="#333", linewidth=0.8)
    axes[0].set_title("Expectancy by Entry Mode (T0 Lookahead vs T1)")
    axes[0].set_ylabel("Net Expectancy (%)")
    axes[0].tick_params(axis="x", rotation=15)

grade_df = pd.DataFrame(summary["by_grade"]).T
if not grade_df.empty:
    axes[1].bar(grade_df.index, grade_df["expectancy"], color="#37474f")
    axes[1].axhline(0, color="#333", linewidth=0.8)
    axes[1].set_title("Expectancy by DART Detail Grade")
    axes[1].set_ylabel("Net Expectancy (%)")
    axes[1].tick_params(axis="x", rotation=20)

plt.tight_layout()
plt.show()

# %% [5] 동일비중 누적 단리 수익곡선 (T1_OPEN_GAP_FILTER, 순수 리스크 시그널 제외 옵션)
focus = trades_df[
    (trades_df["entry_mode"] == "T1_OPEN_GAP_FILTER")
    & (~trades_df["signal_type"].isin(["GOVERNANCE_RISK", "DILUTION_RISK"]))
].sort_values("exit_date").copy()

if not focus.empty:
    focus["cum_avg_ret"] = focus["net_ret_pct"].expanding().mean()
    fig, ax = plt.subplots(figsize=(10, 4))
    ax.plot(pd.to_datetime(focus["exit_date"]), focus["cum_avg_ret"], color="#0b57d0", linewidth=1.8)
    ax.axhline(0, color="#c5221f", linestyle="--", linewidth=0.9)
    ax.set_title(f"Expanding Mean Net Return per Trade (n={len(focus)}, excl. risk alerts)")
    ax.set_ylabel("Mean Net Return (%)")
    plt.tight_layout()
    plt.show()

# %% [6] 결과 HTML/CSV 로컬 다운로드
from google.colab import files
for path in [
    "reports/prob/backtest_summary.html",
    "reports/prob/backtest_grid.csv",
    "reports/prob/backtest_trades.csv",
]:
    if os.path.exists(path):
        files.download(path)
