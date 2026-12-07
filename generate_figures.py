#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for Cycle 49
(AIRR.SCIENCE ARR-2026-6D008BRN068VKAK4).
"""
import os
import math
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Patch

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.8,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "axes.labelsize": 9.4,
    "axes.titlesize": 10.0,
    "legend.fontsize": 7.4,
})

os.makedirs("figures", exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(13.8, 4.45), dpi=300)
fig.subplots_adjust(left=0.055, right=0.985, bottom=0.175, top=0.86, wspace=0.28)

# =========================================================================
# Panel (a): Progression of Closure Rigidity Threshold eta_0 to 2/9
# =========================================================================
ax = axes[0]
labels_a = [
    r"$1/66$" + "\n(C43)",
    r"$(\sqrt{2}-1)/4$" + "\n(C45–46)",
    r"$3/16$" + "\n(C47)",
    r"$3\sqrt{3}-5$" + "\n(C48)",
    r"$2/9$" + "\n(C49 Odd)",
]
vals_a = [1/66, (math.sqrt(2) - 1)/4, 3/16, 3*math.sqrt(3) - 5, 2/9]
colors_a = ["#94a3b8", "#64748b", "#3b82f6", "#f59e0b", "#dc2626"]
x_a = np.arange(len(vals_a))

bars_a = ax.bar(x_a, vals_a, width=0.56, color=colors_a, edgecolor="#1e293b", linewidth=0.7, zorder=3)
ax.axhline(0.222, color="#991b1b", linestyle="--", linewidth=0.95, zorder=4,
           label=r"Operational $\eta_0 = 0.222$ (odd $q \geq 5$)")
ax.axhline(3*math.sqrt(3) - 5, color="#b45309", linestyle=":", linewidth=0.95, zorder=2,
           label=r"Prior C48 limit $3\sqrt{3}-5$")

for bar, v in zip(bars_a, vals_a):
    ax.text(bar.get_x() + bar.get_width()/2, v + 0.0045, f"{v:.4f}",
            ha="center", va="bottom", fontsize=7.8, fontweight="bold", color="#111827")

ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=7.4)
ax.set_ylim(0, 0.275)
ax.set_ylabel(r"Closure threshold $\eta_0$")
ax.set_title("(a) Companion-Subgroup 2/9 Rigidity", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

# =========================================================================
# Panel (b): Case A2 Planar-Slice + (B5) Integrality Drop Boosts (Line-Free)
# =========================================================================
ax = axes[1]
labels_b = [
    r"$q=7$" + "\n" + r"$k=12$",
    r"$q=8$" + "\n" + r"$k=13$",
    r"$q=9$" + "\n" + r"$k=14$",
    r"$q=9$" + "\n" + r"dual $d=2$",
    r"$q=11$" + "\n" + r"dual $d=2$",
]
old_b = [0.11487, 0.09932, 0.08931, 0.6936, 0.7185]
new_b = [50/399, 107/803, 164/1521, 1.0450, 1.4776]
# Plot percentage/factor gain on exact dual ratios across the final 7 fields!
# Actually even clearer: plot C48 vs C49 exact-determination ratio on the 7 C48-open fields {4, 5, 7, 8, 9, 11}!
qs_b = [4, 5, 7, 8, 9, 11]
c48_rat = [0.000, 0.139, 0.233, 0.381, 0.563, 0.550]
# Exact certified d=2 fraction of c_q(2,0) gap from Theorems 3 & 4 rational certificates:
# q=4: (1/304)*1.030/(3/64)=0.072; q=5: (1/125)*1.011/(4/125)=0.253; q=7: (1/98)*1.037/(6/343)=0.605;
# q=8: (1/128)*1.371/(7/512)=0.784; q=9: 1.045; q=11: 1.478
c49_rat = [0.072, 0.253, 0.605, 0.784, 1.045, 1.478]
x_b = np.arange(len(qs_b))
w_b = 0.36

b1 = ax.bar(x_b - w_b/2, c48_rat, width=w_b, color="#94a3b8", edgecolor="#1e293b", linewidth=0.65,
            zorder=3, label="Prior C48 certified")
cols_c49 = ["#2563eb", "#2563eb", "#2563eb", "#2563eb", "#dc2626", "#059669"]
b2 = ax.bar(x_b + w_b/2, c49_rat, width=w_b, color=cols_c49, edgecolor="#1e293b", linewidth=0.65,
            zorder=3, label="C49 certified (A2 + B5 + PZ)")
ax.axhline(1.0, color="#15803d", linestyle="--", linewidth=1.1, zorder=4, label="Exact threshold (1.00×)")

for bar, v in zip(b2, c49_rat):
    ax.text(bar.get_x() + bar.get_width()/2, v + 0.03, f"{v:.2f}×",
            ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#111827")

ax.text(4 + w_b/2, 0.52, "Last Baer", ha="center", va="center", rotation=90,
        fontsize=6.8, fontweight="bold", color="#ffffff")
ax.text(5 + w_b/2, 0.74, "EXACT!", ha="center", va="center", rotation=90,
        fontsize=7.2, fontweight="bold", color="#ffffff")

ax.set_xticks(x_b)
ax.set_xticklabels([str(q) for q in qs_b], fontsize=8.2)
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Exact-determination ratio ($d = 2$)")
ax.set_ylim(0, 1.72)
ax.set_title("(b) Final-Frontier Leap (q = 9, 11 Exact)", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1", fontsize=7.1)
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

# =========================================================================
# Panel (c): Zero-Exception Universal Theta(q^{-2}) Hierarchy (ALL q >= 3, d >= 2)
# =========================================================================
ax = axes[2]
qs_c = [3, 4, 5, 7, 8, 9, 11, 13]
frac_d2 = [1/12, 1/19, 1/5, 1/2, 1/2, 1.0, 1.0, 1.0]
frac_d3 = [1/12, 1/6,  1/4, 1/2, 1/2, 1.0, 1.0, 1.0]
x_c = np.arange(len(qs_c))

ax.axvspan(4.5, 7.6, color="#dcfce7", alpha=0.55, zorder=0)
ax.axvline(4.5, color="#15803d", linestyle="--", linewidth=1.1, zorder=2)

w = 0.36
open_idx = np.arange(5)
ax.bar(open_idx - w/2, frac_d2[:5], width=w, color="#2563eb", edgecolor="#1e293b", linewidth=0.6,
       zorder=3, label=r"Open $5$: $1/C(q)$ ($d \geq 2$)")
ax.bar(open_idx + w/2, frac_d3[:5], width=w, color="#f59e0b", edgecolor="#1e293b", linewidth=0.6,
       zorder=3, label=r"Open $5$: $1/C(q)$ ($d \geq 3$)")

ax.bar([5], [1.0], width=0.60, color="#dc2626", edgecolor="#1e293b", linewidth=0.65,
       zorder=3, label=r"New Exact $q=9$ (Last Baer)")
ax.bar([6, 7], [1.0, 1.0], width=0.60, color=["#059669", "#047857"], edgecolor="#1e293b", linewidth=0.65,
       zorder=3, label=r"Exact $q \geq 11$ ($\forall d \geq 2$)")

ann_c = [
    (0,              1/12 + 0.025, r"$1/12$"),
    (1 - w/2 - 0.06, 1/19 + 0.025, r"$1/19$"),
    (1 + w/2 + 0.04, 1/6  + 0.028, r"$1/6$"),
    (2 - w/2 - 0.08, 1/5  + 0.028, r"$1/5$"),
    (2 + w/2 + 0.05, 1/4  + 0.032, r"$1/4$"),
    (3,              1/2  + 0.026, r"$1/2$"),
    (4,              1/2  + 0.026, r"$1/2$"),
]
for xp, yp, txt in ann_c:
    ax.text(xp, yp, txt, ha="center", va="bottom", fontsize=6.9, fontweight="bold", color="#111827")

ax.text(6.0, 1.04, r"ALL $q \geq 9$ EXACT!", ha="center", va="bottom",
        fontsize=8.3, fontweight="bold", color="#14532d")
ax.text(5, 0.50, "Last Baer!", ha="center", va="center", rotation=90,
        fontsize=7.2, fontweight="bold", color="#ffffff")
ax.text(6, 0.50, "New Exact", ha="center", va="center", rotation=90,
        fontsize=7.2, fontweight="bold", color="#ffffff")

ax.set_xticks(x_c)
ax.set_xticklabels([str(q) for q in qs_c], fontsize=8.0)
ax.set_xlabel(r"Prime power $q$")
ax.set_ylabel(r"Captured fraction of $q^{-2}$ gap")
ax.set_ylim(0, 1.18)
ax.set_title(r"(c) Zero-Exception $\Theta(q^{-2})$ ($\forall q \geq 3, d \geq 2$)", pad=8, fontweight="bold")
ax.grid(axis="y", linestyle="--", alpha=0.35, zorder=0)
ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1", fontsize=6.9)
ax.spines["top"].set_visible(False)
ax.spines["right"].set_visible(False)

plt.savefig("figures/fig_exact_q9.pdf")
plt.savefig("figures/fig_exact_q9.png", dpi=300)
print("Saved figures/fig_exact_q9.pdf and figures/fig_exact_q9.png")
