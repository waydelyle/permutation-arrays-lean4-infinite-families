#!/usr/bin/env python3
"""
Generate 3 compact, publication-grade diagnostic PNG figures (each <= 150,000 bytes).
All figures are self-contained with relative paths and zero typographic em/en dashes.
"""

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
from matplotlib.gridspec import GridSpec
import numpy as np
from PIL import Image


FIG_DIR = Path(__file__).resolve().parent

# Exact verified metrics from the 8 archived .u16 witnesses (50,549 rows, 218,453,437 pairs, 0 violations)
WITNESSES = [
    {"n": 124, "q": 11, "r": 3, "M": 1331, "gain_prior": 2, "prior_src": "v1.0.0", "gain_t1": 587, "pairs": 885115, "c_nm1": 805382, "c_n": 79733},
    {"n": 172, "q": 13, "r": 3, "M": 2196, "gain_prior": 3, "prior_src": "v1.0.0", "gain_t1": 828, "pairs": 2410110, "c_nm1": 2225931, "c_n": 184179},
    {"n": 259, "q": 16, "r": 3, "M": 4093, "gain_prior": 4, "prior_src": "v1.0.0", "gain_t1": 985, "pairs": 8374278, "c_nm1": 7853154, "c_n": 521124},
    {"n": 292, "q": 17, "r": 3, "M": 4909, "gain_prior": 4, "prior_src": "v1.0.0", "gain_t1": 3157, "pairs": 12046686, "c_nm1": 11340786, "c_n": 705900},
    {"n": 364, "q": 19, "r": 3, "M": 6853, "gain_prior": 4, "prior_src": "v1.0.0", "gain_t1": 4305, "pairs": 23478378, "c_nm1": 22246491, "c_n": 1231887},
    {"n": 365, "q": 19, "r": 4, "M": 6853, "gain_prior": 1, "prior_src": "TM", "gain_t1": 3203, "pairs": 23478378, "c_nm1": 22247282, "c_n": 1231096},
    {"n": 532, "q": 23, "r": 3, "M": 12157, "gain_prior": 4, "prior_src": "v1.0.0", "gain_t1": 4192, "pairs": 73890246, "c_nm1": 70684377, "c_n": 3205869},
    {"n": 533, "q": 23, "r": 4, "M": 12157, "gain_prior": 1, "prior_src": "TM", "gain_t1": 5761, "pairs": 73890246, "c_nm1": 70685617, "c_n": 3204629},
]

# Global publication styling
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    "font.size": 9.5,
    "axes.titlesize": 11,
    "axes.titleweight": "bold",
    "axes.labelsize": 10,
    "axes.labelweight": "bold",
    "axes.edgecolor": "#334155",
    "axes.linewidth": 0.9,
    "xtick.color": "#1E293B",
    "ytick.color": "#1E293B",
    "text.color": "#0F172A",
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.facecolor": "white",
    "savefig.dpi": 180,
})

# Colorblind-safe publication palette
C_NAVY = "#1E3A5F"
C_BLUE = "#2563EB"
C_SKY = "#60A5FA"
C_TEAL = "#0F766E"
C_EMERALD = "#059669"
C_CORAL = "#D95F02"
C_RED = "#C2410C"
C_ROSE = "#DC6B5A"
C_PURPLE = "#7C3AED"
C_AMBER = "#D97706"
C_GOLD = "#F59E0B"
C_SLATE = "#94A3B8"
C_GRID = "#E2E8F0"


def assert_no_typographic_dashes(fig, script_path: Path):
    """Fail immediately if any em dash (U+2014) or en dash (U+2013) appears."""
    src = script_path.read_text(encoding="utf-8")
    for ch, name in [("\u2014", "em dash U+2014"), ("\u2013", "en dash U+2013")]:
        assert ch not in src, f"Forbidden {name} found in script source!"
    for txt in fig.findobj(matplotlib.text.Text):
        s = txt.get_text()
        for ch, name in [("\u2014", "em dash U+2014"), ("\u2013", "en dash U+2013")]:
            assert ch not in s, f"Forbidden {name} found in figure text: {s!r}"


def save_compact_png(fig, out_path: Path, dpi: int = 180, max_bytes: int = 150_000):
    """Save figure and optimize as a crisp 256-color indexed PNG under max_bytes."""
    assert_no_typographic_dashes(fig, Path(__file__))
    fig.savefig(out_path, dpi=dpi, bbox_inches="tight", pad_inches=0.15)
    plt.close(fig)

    img = Image.open(out_path).convert("RGB")
    q_img = img.quantize(colors=256, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
    q_img.save(out_path, format="PNG", optimize=True, compress_level=9)

    size = out_path.stat().st_size
    if size > max_bytes:
        # Step down gently if ever needed while preserving crisp typography
        scale = (max_bytes / size) ** 0.5 * 0.94
        new_w = max(800, int(img.width * scale))
        new_h = max(400, int(img.height * scale))
        img_resized = img.resize((new_w, new_h), Image.Resampling.LANCZOS)
        q_img = img_resized.quantize(colors=128, method=Image.Quantize.FASTOCTREE, dither=Image.Dither.NONE)
        q_img.save(out_path, format="PNG", optimize=True, compress_level=9)
        size = out_path.stat().st_size

    assert size <= max_bytes, f"{out_path.name} is {size} bytes (> {max_bytes})"
    print(f"Saved {out_path.name}: {size:,} bytes")


def style_axes(ax, grid_axis="y"):
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.grid(True, axis=grid_axis, color=C_GRID, linestyle="-", linewidth=0.7, zorder=0)
    ax.set_axisbelow(True)


# ---------------------------------------------------------------------------
# Figure 1: Infinite Prime-Power Families & 1-Swap Frame Ceilings
# ---------------------------------------------------------------------------
def make_fig1():
    fig = plt.figure(figsize=(14.2, 6.3))
    gs = GridSpec(1, 2, width_ratios=[1.02, 1.32], wspace=0.25, figure=fig)

    # --- Panel A: Grouped bar chart of additive constant +m ---
    axA = fig.add_subplot(gs[0, 0])
    style_axes(axA, grid_axis="y")

    r_labels = ["r = 2\n(q >= 13)", "r = 3\n(q >= 16)", "r = 4\n(q >= 17)"]
    x = np.arange(len(r_labels))
    w = 0.25

    tm_vals = [6, 6, 12]
    prior_vals = [12, 9, 0]  # N/A for r = 4
    new_vals = [12, 13, 13]

    b1 = axA.bar(x - w, tm_vals, width=w, color=C_SLATE, edgecolor="#475569", linewidth=0.7,
                 label="truth-mines (ee7d55d04a)", zorder=3)
    b2 = axA.bar(x[:2], prior_vals[:2], width=w, color=C_SKY, edgecolor="#1D4ED8", linewidth=0.7,
                 label="Prior baseline v1.0.0 (unformalized)", zorder=3)
    axA.bar(x[2], 0.35, width=w, color="white", edgecolor="#94A3B8", linestyle="--",
            linewidth=0.9, zorder=3)
    axA.text(x[2], 0.72, "N/A", ha="center", va="bottom", fontsize=8.4,
             fontweight="bold", color="#64748B")

    b3 = axA.bar(x + w, new_vals, width=w, color=C_TEAL, edgecolor="#134E4A", linewidth=0.8,
                 label="This work (Lean 4.36.0)", zorder=3)

    for bar, val in zip(b1, tm_vals):
        axA.text(bar.get_x() + bar.get_width() / 2, val + 0.30, f"+{val}",
                 ha="center", va="bottom", fontsize=8.8, fontweight="bold", color="#475569")
    for idx, (bar, val) in enumerate(zip(b2, prior_vals[:2])):
        y_pos = val + 0.36 if idx == 0 else val + 0.30
        axA.text(bar.get_x() + bar.get_width() / 2, y_pos, f"+{val}",
                 ha="center", va="bottom", fontsize=8.8, fontweight="bold", color="#1E40AF")
    for bar, val in zip(b3, new_vals):
        axA.text(bar.get_x() + bar.get_width() / 2, val + 0.36, f"+{val}",
                 ha="center", va="bottom", fontsize=9.1, fontweight="bold", color="#0F5132")

    # 1-swap Frame.exchange ceilings (PA.Obstruction.frameCap) for r = 2 (+12) and r = 3 (+13)
    for idx, cap in [(0, 12), (1, 13)]:
        axA.hlines(cap, idx - 0.42, idx + 0.42, colors=C_RED, linestyles="--",
                   linewidth=1.8, zorder=5)
        axA.plot([idx - 0.42, idx + 0.42], [cap, cap], "D", color=C_RED,
                 markersize=4.6, zorder=6)

    axA.annotate("1-swap Frame ceiling: +12\n(frameCap / pairCap, achieved)",
                 xy=(0.0 - 0.25, 12.05), xytext=(0.18, 14.65),
                 ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=C_RED,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7ED", ec=C_RED, lw=0.85),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=1.15, shrinkA=2, shrinkB=4))

    axA.annotate("1-swap Frame ceiling: +13\n(frameCap / tripleCap, achieved)",
                 xy=(1.0 - 0.05, 13.05), xytext=(1.74, 15.15),
                 ha="center", va="bottom", fontsize=7.6, fontweight="bold", color=C_RED,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7ED", ec=C_RED, lw=0.85),
                 arrowprops=dict(arrowstyle="->", color=C_RED, lw=1.15, shrinkA=2, shrinkB=4))

    ceil_handle = plt.Line2D([0], [0], color=C_RED, linestyle="--", marker="D",
                             markersize=4.5, linewidth=1.6, label="1-swap Frame ceiling (frameCap)")

    axA.set_xticks(x)
    axA.set_xticklabels(r_labels, fontsize=9.4, fontweight="bold")
    axA.set_ylabel("Additive constant +m above q(q^2 - 1)")
    axA.set_ylim(0, 17.8)
    axA.set_yticks([0, 3, 6, 9, 12, 13, 15])
    axA.set_xlim(-0.62, 2.62)
    axA.set_title("(A) Infinite Prime-Power Gains & 1-Swap Frame Ceilings", pad=10, loc="left")

    handles, labels = axA.get_legend_handles_labels()
    handles.append(ceil_handle)
    labels.append("1-swap Frame ceiling (frameCap)")
    axA.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, -0.17),
               ncol=2, fontsize=7.6, frameon=True, facecolor="white", edgecolor="#CBD5E1")

    # --- Panel B: Staircase across prime powers q = 7..32 ---
    axB = fig.add_subplot(gs[0, 1])
    style_axes(axB, grid_axis="both")

    q_vals = [7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32]
    xi = np.arange(len(q_vals))
    q_to_x = {q: i for i, q in enumerate(q_vals)}

    y_r2 = np.array([6, 6, 6, 6, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], dtype=float)
    y_r3 = np.array([6, 6, 6, 11, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], dtype=float)
    y_r4 = np.array([12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13], dtype=float)

    y_r2_plot = y_r2 - 0.12
    y_r3_plot = y_r3 + 0.00
    y_r4_plot = y_r4 + 0.12

    axB.step(xi, y_r3_plot, where="post", color=C_TEAL, linewidth=2.3, zorder=4,
             label="r = 3: This work (q=11:+11, q=13:+12, q>=16:+13)")
    axB.plot(xi, y_r3_plot, "o", color=C_TEAL, markersize=5.4, zorder=5)

    axB.step(xi, y_r4_plot, where="post", color=C_CORAL, linewidth=2.2, zorder=4,
             label="r = 4: TM (+12) -> This work (q>=17:+13)")
    axB.plot(xi, y_r4_plot, "s", color=C_CORAL, markersize=4.9, zorder=5)

    axB.step(xi, y_r2_plot, where="post", color=C_PURPLE, linewidth=2.1, zorder=3,
             label="r = 2: TM (+6) -> This work (q>=13:+12)")
    axB.plot(xi, y_r2_plot, "D", color=C_PURPLE, markersize=4.7, zorder=4)

    axB.plot([q_to_x[8], q_to_x[11] - 0.16], [8, 11], "D", mfc="white", mec=C_PURPLE,
             mew=1.5, markersize=6.0, zorder=6, label="Prior v1.0.0 finite witnesses (r=2: q=8,11; r=3: q=7)")
    axB.plot([q_to_x[7]], [7], "^", mfc="white", mec=C_TEAL, mew=1.5, markersize=6.3, zorder=6)

    axB.axhline(13, color="#CBD5E1", linestyle=":", linewidth=1.0, zorder=1)
    axB.axhline(12, color="#CBD5E1", linestyle=":", linewidth=1.0, zorder=1)

    axB.annotate("r=3, q=11: +11\n(M = 1,331)",
                 xy=(q_to_x[11] - 0.05, 11.0), xytext=(q_to_x[8] + 0.05, 10.35),
                 ha="center", va="center", fontsize=8.0, fontweight="bold", color=C_TEAL,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#F0FDFA", ec=C_TEAL, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.1, shrinkB=5))

    axB.annotate("r=3, q=13: +12\n(M = 2,196)",
                 xy=(q_to_x[13], 12.0), xytext=(q_to_x[17] - 0.1, 9.25),
                 ha="center", va="center", fontsize=8.0, fontweight="bold", color=C_TEAL,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#F0FDFA", ec=C_TEAL, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.1, shrinkB=5))

    axB.annotate("r=2, q>=13: +12\n(1-swap Frame cap)",
                 xy=(q_to_x[13] + 0.12, 11.88), xytext=(q_to_x[23] + 0.2, 10.55),
                 ha="center", va="center", fontsize=8.0, fontweight="bold", color=C_PURPLE,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#F5F3FF", ec=C_PURPLE, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_PURPLE, lw=1.1, shrinkB=5))

    axB.annotate("r=3, q>=16: +13\n(1-swap Frame cap)",
                 xy=(q_to_x[16], 13.02), xytext=(q_to_x[11] + 0.4, 14.35),
                 ha="center", va="center", fontsize=8.1, fontweight="bold", color=C_TEAL,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#F0FDFA", ec=C_TEAL, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.1, shrinkB=4))

    axB.annotate("r=4, q>=17: +13\n(beats TM +12)",
                 xy=(q_to_x[17], 13.14), xytext=(q_to_x[23] + 0.5, 14.35),
                 ha="center", va="center", fontsize=8.1, fontweight="bold", color=C_CORAL,
                 bbox=dict(boxstyle="round,pad=0.22", fc="#FFF7ED", ec=C_CORAL, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_CORAL, lw=1.1, shrinkB=4))

    axB.text(q_to_x[8], 8.35, "q=8:+8", ha="center", va="bottom", fontsize=7.4, color=C_PURPLE)
    axB.text(q_to_x[7] + 0.16, 7.30, "q=7:+7", ha="left", va="bottom", fontsize=7.4, color=C_TEAL)

    axB.set_xticks(xi)
    proper_pp = {8, 9, 16, 25, 27, 32}
    axB.set_xticklabels([f"{q}*" if q in proper_pp else str(q) for q in q_vals], fontsize=8.8)
    for tick, q in zip(axB.get_xticklabels(), q_vals):
        if q in proper_pp:
            tick.set_fontweight("bold")
            tick.set_color(C_NAVY)

    axB.set_xlabel("Prime power q (* denotes proper prime power p^k, k >= 2)")
    axB.set_ylabel("M(q^2 + r, q^2 + r - 1) - q(q^2 - 1)")
    axB.set_ylim(5.1, 15.35)
    axB.set_yticks([6, 7, 8, 9, 10, 11, 12, 13, 14])
    axB.set_xlim(-0.5, len(q_vals) - 0.35)
    axB.set_title("(B) Asymptotic Transition Staircase Across Prime Powers q = 7..32", pad=10, loc="left")

    axB.legend(loc="lower right", fontsize=7.4, frameon=True,
               facecolor="white", edgecolor="#CBD5E1", framealpha=0.97)

    fig.suptitle("Infinite Prime-Power Permutation Array Families & 1-Swap Frame Ceilings (Lean 4.36.0)",
                 fontsize=12.6, fontweight="bold", y=0.98)

    fig.text(
        0.5, 0.012,
        "Scope note: PA.Obstruction.frameCap bounds 1-swap Frame.exchange recovered rows (at most one per distinct zero-translation block), not arbitrary permutation arrays or multi-swap rows.\n"
        "mixedPair and mixedTriple are standalone 1-line omega arithmetic corollaries not formally bridged to Frame in Lean.",
        ha="center", va="bottom", fontsize=7.8, style="italic", color="#475569"
    )
    fig.subplots_adjust(top=0.87, bottom=0.25, left=0.055, right=0.985)

    save_compact_png(fig, FIG_DIR / "fig1_infinite_families_and_ceilings.png")


# ---------------------------------------------------------------------------
# Figure 2: 8 Verified Finite World Records & Pairwise Distance Audit
# ---------------------------------------------------------------------------
def make_fig2():
    total_pairs = sum(w["pairs"] for w in WITNESSES)
    total_rows = sum(w["M"] for w in WITNESSES)

    y = np.arange(len(WITNESSES))
    y_labels = [f"n = {w['n']}  (q={w['q']}, r={w['r']})" for w in WITNESSES]

    fig = plt.figure(figsize=(14.4, 6.4))
    gs = GridSpec(1, 3, width_ratios=[1.02, 1.14, 1.44], wspace=0.22, figure=fig)

    # --- Panel A1: Exact Gain over Best Prior ---
    ax1 = fig.add_subplot(gs[0, 0])
    style_axes(ax1, grid_axis="x")

    gains_prior = [w["gain_prior"] for w in WITNESSES]
    colors_a1 = [C_TEAL if w["r"] == 3 else C_CORAL for w in WITNESSES]
    bars1 = ax1.barh(y, gains_prior, height=0.62, color=colors_a1, edgecolor="#1E293B",
                     linewidth=0.65, zorder=3)

    for bar, w in zip(bars1, WITNESSES):
        ax1.text(bar.get_width() + 0.12, bar.get_y() + bar.get_height() / 2,
                 f"+{w['gain_prior']} (vs {w['prior_src']})",
                 va="center", ha="left", fontsize=8.2, fontweight="bold",
                 color=C_TEAL if w["r"] == 3 else C_CORAL)

    ax1.set_yticks(y)
    ax1.set_yticklabels(y_labels, fontsize=9.2, fontweight="bold")
    ax1.invert_yaxis()
    ax1.set_xlim(0, 6.8)
    ax1.set_xticks([0, 1, 2, 3, 4])
    ax1.set_xlabel("Rows gained vs best prior")
    ax1.set_title("(A1) Exact Gain vs Best Prior", pad=10, loc="left", fontsize=10.5)

    p_r3 = mpatches.Patch(facecolor=C_TEAL, edgecolor="#1E293B", label="r = 3 (vs prior v1.0.0)")
    p_r4 = mpatches.Patch(facecolor=C_CORAL, edgecolor="#1E293B", label="r = 4 (vs truth-mines)")
    ax1.legend(handles=[p_r3, p_r4], loc="upper center", bbox_to_anchor=(0.48, -0.15),
               ncol=2, fontsize=7.5, frameon=True, facecolor="white", edgecolor="#CBD5E1")

    # --- Panel A2: Cumulative Gain vs Bereg-Miah-Islam (Dec 2026 Table 1) ---
    ax2 = fig.add_subplot(gs[0, 1], sharey=ax1)
    style_axes(ax2, grid_axis="x")

    gains_t1 = [w["gain_t1"] for w in WITNESSES]
    bars2 = ax2.barh(y, gains_t1, height=0.62, color=C_NAVY, alpha=0.88,
                     edgecolor="#0F172A", linewidth=0.65, zorder=3)

    for bar, w in zip(bars2, WITNESSES):
        g = w["gain_t1"]
        ax2.text(bar.get_width() + 140, bar.get_y() + bar.get_height() / 2,
                 f"+{g:,}  (M={w['M']:,})",
                 va="center", ha="left", fontsize=8.2, fontweight="bold", color=C_NAVY)

    plt.setp(ax2.get_yticklabels(), visible=False)
    ax2.set_xlim(0, 9400)
    ax2.set_xticks([0, 2000, 4000, 6000])
    ax2.set_xticklabels(["0", "2,000", "4,000", "6,000"])
    ax2.set_xlabel("Rows gained vs Table 1 (Dec 2026)")
    ax2.set_title("(A2) Cumulative Gain vs Table 1 (2026)", pad=10, loc="left", fontsize=10.5)

    # --- Panel B: Verified Pairwise Hamming Distance Fractions ---
    ax3 = fig.add_subplot(gs[0, 2], sharey=ax1)
    style_axes(ax3, grid_axis="x")

    pct_nm1 = np.array([100.0 * w["c_nm1"] / w["pairs"] for w in WITNESSES])
    pct_n = np.array([100.0 * w["c_n"] / w["pairs"] for w in WITNESSES])
    pairs_list = [w["pairs"] for w in WITNESSES]

    ax3.barh(y, pct_nm1, height=0.62, color=C_BLUE, alpha=0.88, edgecolor="#1E3A8A",
             linewidth=0.6, label="hd = n - 1 (exact minimum)", zorder=3)
    ax3.barh(y, pct_n, left=pct_nm1, height=0.62, color=C_GOLD, edgecolor="#92400E",
             linewidth=0.6, label="hd = n (disjoint rows)", zorder=3)

    theo = [100.0 * (1.0 - 1.0 / w["q"]) for w in WITNESSES]
    ax3.plot(theo, y, "k|", markersize=12, markeredgewidth=1.4, zorder=5,
             label="Asymptote 1 - 1/q")

    for i, (p1, p2, tot) in enumerate(zip(pct_nm1, pct_n, pairs_list)):
        ax3.text(p1 / 2.0, i, f"{p1:.2f}%", va="center", ha="center",
                 fontsize=8.3, fontweight="bold", color="white", zorder=6)
        p_str = f"{tot / 1e6:.2f}M" if tot >= 1_000_000 else f"{tot / 1e3:.0f}K"
        ax3.text(101.4, i, f"{p2:.2f}%  ({p_str} pairs)", va="center", ha="left",
                 fontsize=8.1, fontweight="bold", color="#334155")

    plt.setp(ax3.get_yticklabels(), visible=False)
    ax3.set_xlim(0, 138)
    ax3.set_xticks([0, 25, 50, 75, 100])
    ax3.set_xticklabels(["0%", "25%", "50%", "75%", "100%"])
    ax3.set_xlabel("Verified pairwise Hamming distance share (%)")
    ax3.set_title("(B) Exact Pairwise Distance Audit (0 Violations)", pad=10, loc="left", fontsize=10.5)

    ax3.legend(loc="upper center", bbox_to_anchor=(0.45, -0.15), ncol=3, fontsize=7.6,
               frameon=True, facecolor="white", edgecolor="#CBD5E1")

    fig.suptitle(
        f"Eight Newly Verified Finite World Records ({total_rows:,} Rows, {total_pairs:,} Exact Pairs Checked, 0 Violations)",
        fontsize=12.4, fontweight="bold", y=0.97
    )

    fig.text(
        0.5, 0.015,
        "Note: n = 293 (q = 17, r = 4) is excluded because 293 is prime and AGL(1, 293) achieves the exact optimum M(293, 292) = 85,556.\n"
        "All 8 archived .u16 witnesses pass standalone C++20 verification (verification/verify_u16.cpp, exit code 0) with zero violations.",
        ha="center", va="bottom", fontsize=8.1, style="italic", color="#475569"
    )
    fig.subplots_adjust(top=0.87, bottom=0.25, left=0.12, right=0.985)

    save_compact_png(fig, FIG_DIR / "fig2_finite_world_records.png")


# ---------------------------------------------------------------------------
# Figure 3: Algebraic Threshold Reduction & Zero-Gap Lean 4.36.0 Coverage Matrix
# ---------------------------------------------------------------------------
def make_fig3():
    fig = plt.figure(figsize=(15.0, 6.0))
    gs = GridSpec(1, 2, width_ratios=[0.96, 1.48], wspace=0.21, figure=fig)

    # --- Panel A: Algebraic threshold reduction ---
    axA = fig.add_subplot(gs[0, 0])
    style_axes(axA, grid_axis="y")

    groups = ["r = 3, +13\n(Family 3)", "r = 4, +13\n(Family 4)"]
    gx = np.array([0.0, 1.25])
    bw = 0.27
    off = 0.31

    raw_vals = [993, 441]
    lcm_vals = [467, 86]
    opt_vals = [61, 55]

    raw_tags = ["86 polys", "82 polys"]
    lcm_tags = ["55 fac.", "32 fac."]
    opt_tags = ["23 fac.", "23 fac."]

    bars_raw = axA.bar(gx - off, raw_vals, width=bw, color=C_ROSE, edgecolor="#991B1B",
                       linewidth=0.75, label="Raw Nodal Cubic / Quartic", zorder=3)
    bars_lcm = axA.bar(gx, lcm_vals, width=bw, color=C_AMBER, edgecolor="#92400E",
                       linewidth=0.75, label="LCM Deduplicated Factors", zorder=3)
    bars_opt = axA.bar(gx + off, opt_vals, width=bw, color=C_TEAL, edgecolor="#134E4A",
                       linewidth=0.85, label="Deg-3 Rational (R3_OPT / R4_OPT)", zorder=3)

    for bar, v, tag in zip(bars_raw, raw_vals, raw_tags):
        axA.text(bar.get_x() + bar.get_width() / 2, v + 18, f"q >= {v}\n({tag})",
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#991B1B")
    for idx, (bar, v, tag) in enumerate(zip(bars_lcm, lcm_vals, lcm_tags)):
        y_lift = 18 if idx == 0 else 28
        axA.text(bar.get_x() + bar.get_width() / 2, v + y_lift, f"q >= {v}\n({tag})",
                 ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#92400E")
    for idx, (bar, v, tag) in enumerate(zip(bars_opt, opt_vals, opt_tags)):
        x_shift = 0.03 if idx == 1 else 0.02
        axA.text(bar.get_x() + bar.get_width() / 2 + x_shift, v + 18, f"q >= {v}\n({tag})",
                 ha="center", va="bottom", fontsize=7.9, fontweight="bold", color=C_TEAL)

    axA.annotate("16.3x reduction\n(993 -> 61)",
                 xy=(gx[0] + off, 165), xytext=(gx[0] + 0.16, 765),
                 ha="center", va="center", fontsize=8.4, fontweight="bold", color=C_TEAL,
                 bbox=dict(boxstyle="round,pad=0.28", fc="#F0FDFA", ec=C_TEAL, lw=1.0),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.5,
                                 connectionstyle="arc3,rad=-0.20"))

    axA.annotate("8.0x reduction\n(441 -> 55 pure;\n53 w/ 1 Bezout)",
                 xy=(gx[1] + off + 0.02, 165), xytext=(gx[1] + 0.12, 665),
                 ha="center", va="center", fontsize=8.1, fontweight="bold", color=C_TEAL,
                 bbox=dict(boxstyle="round,pad=0.28", fc="#F0FDFA", ec=C_TEAL, lw=1.0),
                 arrowprops=dict(arrowstyle="->", color=C_TEAL, lw=1.5,
                                 connectionstyle="arc3,rad=-0.18"))

    axA.set_xticks(gx)
    axA.set_xticklabels(groups, fontsize=9.8, fontweight="bold")
    axA.set_ylabel("Characteristic-free algebraic threshold q_0")
    axA.set_xlim(-0.56, 1.84)
    axA.set_ylim(0, 1180)
    axA.set_yticks([0, 200, 400, 600, 800, 1000])
    axA.set_title("(A) Algebraic Threshold Reduction", pad=10, loc="left")
    axA.legend(loc="upper right", fontsize=7.5, frameon=True,
               facecolor="white", edgecolor="#CBD5E1", framealpha=0.97)

    # --- Panel B: Zero-Gap Lean 4.36.0 Prime-Power Coverage Matrix ---
    axB = fig.add_subplot(gs[0, 1])

    q_list = [11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64]
    col_labels = [str(q) for q in q_list] + [">=67"]
    proper_pp = {16: "2^4", 25: "5^2", 27: "3^3", 32: "2^5", 49: "7^2", 64: "2^6"}

    rows_meta = [
        ("r = 2, +12\n(q >= 13)", "r2_12"),
        ("r = 3, +9\n(q >= 11)",  "r3_9"),
        ("r = 3, +13\n(q >= 16)", "r3_13"),
        ("r = 4, +13\n(q >= 17)", "r4_13"),
    ]

    method_colors = {
        0: "#F1F5F9",
        1: "#CBD5E1",
        2: C_BLUE,
        3: C_PURPLE,
        4: C_EMERALD,
        5: C_AMBER,
    }
    method_text_colors = {
        0: "#94A3B8",
        1: "#1E293B",
        2: "white",
        3: "white",
        4: "white",
        5: "white",
    }

    def cell_code(row_key, q):
        if q is None:
            return (4, "C") if row_key in ("r2_12", "r3_9") else (5, "M")
        if row_key == "r2_12":
            if q < 13:
                return (0, "-")
            if q in (13, 17, 19):
                return (2, "Z")
            return (4, "C")
        if row_key == "r3_9":
            if q in (11, 13):
                return (2, "Z")
            return (4, "C")
        if row_key == "r3_13":
            if q == 11:
                return (1, "+11")
            if q == 13:
                return (1, "+12")
            if q >= 61:
                return (5, "M")
            if q in proper_pp:
                return (3, "A")
            return (2, "Z")
        if row_key == "r4_13":
            if q < 17:
                return (0, "-")
            if q >= 55:
                return (5, "M")
            if q in proper_pp:
                return (3, "A")
            return (2, "Z")
        raise ValueError(row_key)

    n_rows = len(rows_meta)
    n_cols = len(col_labels)

    for r_idx, (_, r_key) in enumerate(rows_meta):
        for c_idx in range(n_cols):
            q_val = q_list[c_idx] if c_idx < len(q_list) else None
            code, glyph = cell_code(r_key, q_val)
            rect = mpatches.FancyBboxPatch(
                (c_idx + 0.06, r_idx + 0.09), 0.88, 0.82,
                boxstyle="round,pad=0.02,rounding_size=0.10",
                facecolor=method_colors[code],
                edgecolor="white" if code >= 2 else "#CBD5E1",
                linewidth=1.1,
                zorder=3,
            )
            axB.add_patch(rect)
            fs = 7.3 if len(glyph) > 1 else 8.4
            axB.text(c_idx + 0.5, r_idx + 0.5, glyph,
                     ha="center", va="center", fontsize=fs, fontweight="bold",
                     color=method_text_colors[code], zorder=4)

    axB.plot([len(q_list), len(q_list)], [0.02, n_rows - 0.02],
             color="#475569", linestyle="--", linewidth=1.2, zorder=5)

    c59 = q_list.index(59) + 0.5
    c61 = q_list.index(61) + 0.5
    axB.annotate("R4_OPT starts (q >= 55)",
                 xy=(c59, 0.05), xytext=(c59 - 4.7, -0.58),
                 ha="center", va="center", fontsize=7.6, fontweight="bold", color="#92400E",
                 bbox=dict(boxstyle="round,pad=0.20", fc="#FFFBEB", ec=C_AMBER, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_AMBER, lw=1.1,
                                 connectionstyle="arc3,rad=-0.12"))

    axB.annotate("R3_OPT starts (q >= 61)",
                 xy=(c61, 0.05), xytext=(c61 - 0.15, -0.58),
                 ha="center", va="center", fontsize=7.6, fontweight="bold", color="#92400E",
                 bbox=dict(boxstyle="round,pad=0.20", fc="#FFFBEB", ec=C_AMBER, lw=0.8),
                 arrowprops=dict(arrowstyle="->", color=C_AMBER, lw=1.1))

    axB.set_xlim(0, n_cols)
    axB.set_ylim(n_rows, -1.05)

    axB.set_xticks(np.arange(n_cols) + 0.5)
    x_tick_strs = []
    for lbl in col_labels:
        if lbl.isdigit() and int(lbl) in proper_pp:
            x_tick_strs.append(f"{lbl}\n({proper_pp[int(lbl)]})")
        else:
            x_tick_strs.append(lbl)
    axB.set_xticklabels(x_tick_strs, fontsize=7.6)
    for tick, lbl in zip(axB.get_xticklabels(), col_labels):
        if lbl.isdigit() and int(lbl) in proper_pp:
            tick.set_fontweight("bold")
            tick.set_color(C_PURPLE)
        elif lbl == ">=67":
            tick.set_fontweight("bold")
            tick.set_color(C_NAVY)

    axB.set_yticks(np.arange(n_rows) + 0.5)
    axB.set_yticklabels([m[0] for m in rows_meta], fontsize=8.8, fontweight="bold")
    axB.tick_params(axis="both", length=0)
    for sp in axB.spines.values():
        sp.set_visible(False)

    axB.set_xlabel("All prime powers q in [11, 64] plus asymptotic tail (q >= 67)", labelpad=8)
    axB.set_title("(B) Zero-Gap Lean 4.36.0 Prime-Power Coverage Matrix (q in [11, 64])", pad=10, loc="left")

    legend_handles = [
        mpatches.Patch(facecolor=C_BLUE, label="Z: ZMod p kernel decide"),
        mpatches.Patch(facecolor=C_PURPLE, label="A: AdjoinRoot f (proper p^k: 16,25,27,32,49)"),
        mpatches.Patch(facecolor=C_EMERALD, label="C: Cyclic Generator"),
        mpatches.Patch(facecolor=C_AMBER, label="M: Deg-3 Rational Master Lemma (q>=61 / q>=55)"),
        mpatches.Patch(facecolor="#CBD5E1", edgecolor="#94A3B8", label="+11/+12: Bonus finite ZMod bounds"),
    ]
    axB.legend(handles=legend_handles, loc="upper center", bbox_to_anchor=(0.48, -0.22),
               ncol=2, fontsize=7.8, frameon=True, facecolor="white", edgecolor="#CBD5E1")

    fig.suptitle(
        "Algebraic Threshold Reduction & Complete Lean 4.36.0 Prime-Power Coverage",
        fontsize=12.8, fontweight="bold", y=0.98
    )
    fig.subplots_adjust(top=0.86, bottom=0.22, left=0.06, right=0.985)

    save_compact_png(fig, FIG_DIR / "fig3_threshold_collapse_and_lean_coverage.png")


def main():
    make_fig1()
    make_fig2()
    make_fig3()
    print("All 3 figures generated and verified under 150,000 bytes.")


if __name__ == "__main__":
    main()
