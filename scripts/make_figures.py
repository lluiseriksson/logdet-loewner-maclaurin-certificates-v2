#!/usr/bin/env python3
"""
Generate 4-panel 300 DPI publication figure for ARR-2026-5YYY4EJ9RR8XNRWF (v2)
directly from the machine-verified zero-float report `verification_report.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    report_path = repo_root / "verification_report.json"
    rep = json.loads(report_path.read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.2,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.0,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
    })

    fig, axes = plt.subplots(2, 2, figsize=(12.2, 8.6), dpi=300)
    fig.subplots_adjust(left=0.07, right=0.98, top=0.92, bottom=0.09, wspace=0.25, hspace=0.34)
    fig.suptitle(
        "Algebraic Certificate Enclosures for Matrix Spectral Quantities (ARR-2026-5YYY4EJ9RR8XNRWF v2)",
        fontsize=12.0, fontweight="bold", y=0.975,
    )

    # ------------------------------------------------------------------
    # Panel (a): Pillar 1 — Gauss-Radau vs Taylor Log-Det Width
    # ------------------------------------------------------------------
    ax = axes[0, 0]
    p1 = rep["pillar1_stieltjes_radau"]["regimes"]
    keys1 = ["uniform_k4_n20", "geometric_k20_n20", "two_cluster_k10_n24", "spike_bulk_k50_n30"]
    labels1 = ["Uniform\n(κ=4)", "Geometric\n(κ=20)", "2-Cluster\n(κ=10)", "Spike+Bulk\n(κ=50)"]
    tay_w = [float(p1[k]["mean_tay_log_width_dec"]) for k in keys1]
    gr_w = [float(p1[k]["mean_gr_log_width_dec"]) for k in keys1]
    gains1 = [float(p1[k]["mean_log_tightening_factor_dec"]) for k in keys1]

    x = np.arange(len(keys1))
    w = 0.36
    b1 = ax.bar(x - w / 2, tay_w, w, label="Taylor Variance-Defect", color="#c44e52", edgecolor="black", linewidth=0.6)
    b2 = ax.bar(x + w / 2, gr_w, w, label="2-Point Gauss–Radau", color="#2b6cb0", edgecolor="black", linewidth=0.6)
    ax.set_yscale("log")
    ax.set_xticks(x)
    ax.set_xticklabels(labels1)
    ax.set_ylabel("Mean Log-Det Enclosure Width (log scale)")
    ax.set_title("(a) Pillar 1: Gauss–Radau vs. Taylor Log-Det Width", fontweight="bold")
    ax.legend(loc="upper left", frameon=True)
    for i, (tw, gw, g) in enumerate(zip(tay_w, gr_w, gains1)):
        ax.text(x[i] + w / 2, gw * 1.18, f"{g:.1f}×", ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#1a365d")
    ax.set_ylim(min(gr_w) * 0.4, max(tay_w) * 4.5)

    # ------------------------------------------------------------------
    # Panel (b): Pillar 2 — Iterated AHM Convergence Across κ_0
    # ------------------------------------------------------------------
    ax = axes[0, 1]
    traces = {t["label"]: t for t in rep["pillar2_loewner_ahm"]["scalar_ahm_traces"]}
    sel = [
        ("kappa_4_s_2", "κ₀ = 4 (s = 2)", "#2f855a", "o"),
        ("kappa_100_s_10", "κ₀ = 10² (s = 10)", "#2b6cb0", "s"),
        ("kappa_10000_s_100", "κ₀ = 10⁴ (s = 10²)", "#d69e2e", "^"),
        ("kappa_1e6_s_1000", "κ₀ = 10⁶ (s = 10³)", "#c53030", "D"),
    ]
    for lbl, legend_txt, col, mk in sel:
        # Recompute exact AHM relative gap for k=1..7 from s = sqrt(kappa_0)
        s = float(traces[lbl]["s"])
        m, h = 1.0, s * s
        ks, gaps = [], []
        for k in range(1, 8):
            m, h = 0.5 * (m + h), 2.0 * m * h / (m + h)
            g = (m - h) / s
            ks.append(k)
            gaps.append(max(g, 1e-16))
        ax.semilogy(ks, gaps, marker=mk, linewidth=1.8, markersize=5.2, color=col, label=legend_txt)
    ax.axhline(1e-12, color="gray", linestyle=":", linewidth=1.0, label="10⁻¹² tolerance")
    ax.set_xticks(range(1, 8))
    ax.set_xlabel("AHM Iteration k")
    ax.set_ylabel("Relative Loewner Gap (mₖ − hₖ) / s")
    ax.set_title("(b) Pillar 2: Iterated AHM Convergence (tₖ = t₀^(2ᵏ))", fontweight="bold")
    ax.set_ylim(1e-16, 2e3)
    ax.legend(loc="lower left", frameon=True, ncol=1)

    # ------------------------------------------------------------------
    # Panel (c): Pillar 3 — Four-Way Separation on matSkew4 (k = 2)
    # ------------------------------------------------------------------
    ax = axes[1, 0]
    sk = rep["pillar3_maclaurin_schur"]["showcase_matSkew4_k2"]
    cats3 = [
        "Actual\n" + r"$\|M^2\|_F$",
        "Dual Rev.\n" + r"$\sqrt{e_2(c^2)}$",
        "Row-Only\n" + r"$\sqrt{e_2(r^2)}$",
        "Gil' Fin-$n$\n" + r"$\gamma_{n,2}\Delta_F^2$",
        "Gil' Asym.\n" + r"$\Delta_F^2/\sqrt{2!}$",
        "Henrici\n" + r"$\Delta_F^2$",
    ]
    vals3 = [
        float(sk["actual_norm"]),
        float(sk["ek_min_norm"]),
        float(sk["ek_r_norm"]),
        float(sk["gil_fin_norm"]),
        float(sk["gil_asym_norm"]),
        float(sk["henrici_norm"]),
    ]
    cols3 = ["#2f855a", "#2b6cb0", "#4299e1", "#ed8936", "#dd6b20", "#c53030"]
    x3 = np.arange(len(cats3))
    bars3 = ax.bar(x3, vals3, 0.62, color=cols3, edgecolor="black", linewidth=0.6)
    ax.set_xticks(x3)
    ax.set_xticklabels(cats3)
    ax.set_ylabel("Frobenius Norm / Upper Bound")
    ax.set_title("(c) Pillar 3: Strict Bound Hierarchy on matSkew4 (k = 2)", fontweight="bold")
    for b, v in zip(bars3, vals3):
        ax.text(b.get_x() + b.get_width() / 2, v + 0.35, f"{v:.2f}", ha="center", va="bottom", fontsize=8.0, fontweight="bold")
    ax.set_ylim(0, max(vals3) * 1.18)

    # ------------------------------------------------------------------
    # Panel (d): Pillar 4 — Perron Width (% of Frobenius) Across Families
    # ------------------------------------------------------------------
    ax = axes[1, 1]
    p4 = rep["pillar4_perron_rebalancing"]["families"]
    fkeys = ["bipartite_hub_periphery_n12", "general_hub_periphery_n12", "leslie_population_n8", "skewed_heavy_tail_n15"]
    flabels = ["Bipartite\nHub–Per.\n(n=12)", "General\nHub–Per.\n(n=12)", "Leslie\nPop.\n(n=8)", "Heavy-Tail\nSkewed\n(n=15)", r"$A_{\mathrm{tie}}$" + "\nCounterex.\n(4×4)"]
    frob_pct = [100.0] * 5
    a1_pct = [float(p4[k]["a1_width_pct_of_frob"]) for k in fkeys] + [100.0]
    sr_pct = [float(p4[k]["sr_int_width_pct_of_frob"]) for k in fkeys] + [100.0]

    x4 = np.arange(5)
    w4 = 0.25
    ax.bar(x4 - w4, frob_pct, w4, label="Frobenius [min R, max R]", color="#a0aec0", edgecolor="black", linewidth=0.6)
    ax.bar(x4, a1_pct, w4, label=r"1-Step $A_1=(AR)/R$", color="#dd6b20", edgecolor="black", linewidth=0.6)
    ax.bar(x4 + w4, sr_pct, w4, label=r"$\sqrt{R}$-Rebal. $\cap$ Frob.", color="#2b6cb0", edgecolor="black", linewidth=0.6)
    ax.set_xticks(x4)
    ax.set_xticklabels(flabels)
    ax.set_ylabel("Mean Bracket Width (% of Frobenius)")
    ax.set_title("(d) Pillar 4: Rebalanced Perron Brackets vs. Baselines", fontweight="bold")
    ax.set_ylim(0, 136)
    ax.legend(loc="upper center", frameon=True, fontsize=7.4, ncol=3, columnspacing=0.8, handletextpad=0.4)
    for i, (av, sv) in enumerate(zip(a1_pct, sr_pct)):
        if i == 4:
            ax.text(x4[i], 103.5, "all 100%", ha="center", va="bottom", fontsize=7.0, fontweight="bold", color="#2d3748")
        else:
            ax.text(x4[i], av + 1.8, f"{av:.0f}%", ha="center", va="bottom", fontsize=6.9, color="#7b341e")
            ax.text(x4[i] + w4 + 0.03, sv + 1.8, f"{sv:.1f}%", ha="center", va="bottom", fontsize=6.9, fontweight="bold", color="#1a365d")

    out_path = repo_root / "paper" / "fig1_logdet_loewner_v2.png"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    print(f"FIGURE_WRITTEN={out_path}")


if __name__ == "__main__":
    main()
