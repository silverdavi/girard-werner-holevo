"""Generate all publication figures (PDF + 300-dpi PNG) strictly from data/metrics.json.

No statistics are computed here and no inline hex colours appear in this file.
"""
from __future__ import annotations

import json
from pathlib import Path

import matplotlib.patches as mpatches
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
from matplotlib.ticker import NullLocator
import matplotlib.pyplot as plt

import figstyle as fs

ROOT = Path(__file__).resolve().parent.parent
METRICS_PATH = ROOT / "data" / "metrics.json"


def branch_for_odd(d: int, metrics: dict) -> str:
    if d in (1, 3):
        return "algebraic"
    if d in metrics["chirped"]["dimensions"]:
        return "chirped"
    if d in metrics["schedules"]["finite_exceptions"]:
        return "finite"
    return "infinite"


def draw_coverage_roadmap(metrics: dict, compact: bool = False) -> None:
    """Figure 1: Complete residue-class coverage roadmap across all odd d >= 1."""
    fs.apply()
    residues = [
        (1, r"$d \equiv 1\ (\mathrm{mod}\ 8)$", "Class 3: $8t+9$ ($t\\geq 1$)", r"$B_5 \oplus C_{4t+2}$"),
        (3, r"$d \equiv 3\ (\mathrm{mod}\ 8)$", "Class 2: $8q+3$ ($q\\geq 5$)", r"$B_4 \oplus B_5 \oplus C_{4q-3}$"),
        (5, r"$d \equiv 5\ (\mathrm{mod}\ 8)$", "Class 4: $8t+5$ ($t\\geq 3$)", r"$B_5 \oplus C_{4t}$"),
        (7, r"$d \equiv 7\ (\mathrm{mod}\ 8)$", "Class 1: $8q+7$ ($q\\geq 3$)", r"$B_4 \oplus B_5 \oplus C_{4q-1}$"),
    ]
    n_cols = 6 if compact else 8
    # Compact width matches 0.46\textwidth (~3.00 in) in cover_letter.tex at 1:1 print scale
    width = 3.00 if compact else fs.FULL_WIDTH
    height = 2.10 if compact else 2.75
    fig, ax = plt.subplots(figsize=(width, height))

    color_map = {
        "algebraic": fs.ALGEBRAIC,
        "chirped": fs.CHIRPED,
        "finite": fs.FINITE_SCHED,
        "infinite": fs.INFINITE,
    }
    text_color_map = {
        "algebraic": fs.TEXT,
        "chirped": "white",
        "finite": "white",
        "infinite": "white",
    }

    cell_w = 0.80
    cell_h = 0.62
    for row_idx, (rem, rlabel, fam_label, shape_label) in enumerate(residues):
        y = 3 - row_idx
        for k in range(n_cols):
            d = 8 * k + rem
            br = branch_for_odd(d, metrics)
            rect = FancyBboxPatch(
                (k - cell_w / 2, y - cell_h / 2),
                cell_w,
                cell_h,
                boxstyle="round,pad=0.02,rounding_size=0.08",
                facecolor=color_map[br],
                edgecolor="white",
                linewidth=0.8,
            )
            ax.add_patch(rect)
            ax.text(
                k, y, str(d),
                ha="center", va="center",
                fontsize=7.3 if compact else 8.0,
                fontweight="bold",
                color=text_color_map[br],
            )
        cont_x = n_cols - 0.30
        cont_w = 1.48 if compact else 3.10
        pill = FancyBboxPatch(
            (cont_x, y - cell_h / 2),
            cont_w,
            cell_h,
            boxstyle="round,pad=0.02,rounding_size=0.08",
            facecolor=fs.INFINITE,
            edgecolor="white",
            linewidth=0.8,
            alpha=0.14,
        )
        ax.add_patch(pill)
        # Clean bridge between last cell right edge (n_cols - 0.58) and pill left edge (cont_x - 0.02)
        ax.plot([n_cols - 0.56, cont_x - 0.04], [y, y], color=fs.INFINITE, linewidth=1.2)
        if compact:
            ax.text(
                cont_x + cont_w / 2, y,
                r"$\cdots \infty$",
                ha="center", va="center",
                fontsize=7.3, fontweight="bold", color=fs.INFINITE,
            )
        else:
            ax.text(
                cont_x + 0.14, y + 0.12,
                fam_label + r" $\to\ \infty$",
                ha="left", va="center",
                fontsize=7.2, fontweight="bold", color=fs.INFINITE,
            )
            ax.text(
                cont_x + 0.14, y - 0.14,
                shape_label,
                ha="left", va="center",
                fontsize=6.9, color=fs.ANNO,
            )

    xmin = -0.55
    xmax = n_cols + (1.30 if compact else 2.95)
    ax.set_xlim(xmin, xmax)
    ax.set_ylim(-0.56, 3.55)
    ax.set_yticks([3, 2, 1, 0])
    ax.set_yticklabels([r[1] for r in residues], fontsize=7.0 if compact else 8.0)
    ax.set_xticks(range(n_cols))
    ax.set_xticklabels([f"{8 * k}" for k in range(n_cols)], fontsize=6.9 if compact else 7.5)
    # Tufte range frame: bottom spine spans strictly beneath the numbered offset columns
    ax.spines["left"].set_visible(False)
    ax.spines["bottom"].set_linewidth(0.55)
    ax.spines["bottom"].set_bounds(-0.42, n_cols - 0.58)
    ax.tick_params(axis="y", length=0)
    # Center the x-axis label over the numbered ticks rather than over the right-hand pills
    tick_center_frac = ((n_cols - 1) / 2.0 - xmin) / (xmax - xmin)
    ax.set_xlabel(
        "Base offset $8k$ (cell value is $d = 8k + r$)",
        fontsize=7.1 if compact else 8.2,
        x=tick_center_frac,
    )

    chirped_str = ", ".join(str(d) for d in metrics["chirped"]["dimensions"])
    finite_str = ", ".join(str(d) for d in metrics["schedules"]["finite_exceptions"])
    n_inf = metrics["schedules"]["infinite_classes"]
    if compact:
        handles = [
            mpatches.Patch(facecolor=fs.ALGEBRAIC, label="Closed form ($d = 1, 3$)"),
            mpatches.Patch(facecolor=fs.CHIRPED, label=f"Krawczyk (${chirped_str}$)"),
            mpatches.Patch(facecolor=fs.FINITE_SCHED, label=f"Finite (${finite_str}$)"),
            mpatches.Patch(facecolor=fs.INFINITE, label=f"{n_inf} infinite classes (odd $d$ to $\\infty$)"),
        ]
    else:
        handles = [
            mpatches.Patch(facecolor=fs.ALGEBRAIC, label="Closed form ($d = 1, 3$)"),
            mpatches.Patch(facecolor=fs.CHIRPED, label=f"Chirped Krawczyk (${chirped_str}$)"),
            mpatches.Patch(facecolor=fs.FINITE_SCHED, label=f"Finite schedules (${finite_str}$)"),
            mpatches.Patch(facecolor=fs.INFINITE, label=f"{n_inf} infinite quotient classes (all odd $d$ to $\\infty$)"),
        ]
    fig.legend(
        handles=handles,
        loc="lower center",
        ncol=2 if compact else 4,
        bbox_to_anchor=(0.50, -0.16 if compact else -0.05),
        handlelength=1.05,
        columnspacing=0.80 if compact else 1.2,
        handletextpad=0.40,
        fontsize=6.6 if compact else 7.3,
    )
    fig.tight_layout()
    fs.save_fig(fig, "fig1_cover" if compact else "fig1_coverage_roadmap")


def draw_block_and_splicing() -> None:
    """Figure 2: Blown-up cycle block C_m[2K_1] and Lemma A (+2-part) cycle splicing."""
    fs.apply()
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(fs.FULL_WIDTH, 3.25), gridspec_kw={"width_ratios": [0.92, 1.52]}
    )

    # --- Panel a: Blown-up cycle C_4[2K_1] ---
    ax1.set_xlim(-1.78, 1.78)
    ax1.set_ylim(-1.72, 1.72)
    ax1.set_aspect("equal")
    ax1.axis("off")

    R = 1.16
    centers = [(0.0, R), (R, 0.0), (0.0, -R), (-R, 0.0)]
    offsets = [(-0.14, 0.0), (0.14, 0.0)]
    part_names = ["$P_0$", "$P_1$", "$P_2$", "$P_3$"]
    label_pos = [(0.0, R + 0.37), (R + 0.45, 0.0), (0.0, -R - 0.37), (-R - 0.45, 0.0)]

    # Draw K_{2,2} edges between consecutive parts
    for p in range(4):
        q = (p + 1) % 4
        cx1, cy1 = centers[p]
        cx2, cy2 = centers[q]
        for dx1, dy1 in offsets:
            for dx2, dy2 in offsets:
                ax1.plot(
                    [cx1 + dx1, cx2 + dx2],
                    [cy1 + dy1, cy2 + dy2],
                    color=fs.FINITE_SCHED,
                    linewidth=0.72,
                    alpha=0.50,
                    zorder=1,
                )

    # Symmetric terracotta directed arcs with balanced white clearance from every pill border
    arc_specs = [
        ((0.17, 0.90), (0.79, 0.16), (0.48, 0.53)),
        ((0.79, -0.16), (0.17, -0.90), (0.48, -0.53)),
        ((-0.17, -0.90), (-0.79, -0.16), (-0.48, -0.53)),
        ((-0.79, 0.16), (-0.17, 0.90), (-0.48, 0.53)),
    ]
    for p_start, p_end, (mx, my) in arc_specs:
        arr = FancyArrowPatch(
            p_start,
            p_end,
            connectionstyle="arc3,rad=-0.10",
            arrowstyle="-|>,head_length=4.2,head_width=2.5",
            color=fs.INFINITE,
            linewidth=1.1,
            zorder=3,
        )
        ax1.add_patch(arr)
        ax1.text(
            mx, my, "$A$",
            ha="center", va="center", fontsize=7.5, color=fs.INFINITE, fontweight="bold",
            bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
            zorder=4,
        )

    # Draw the 4 vertex pairs
    for (cx, cy), pname, (lx, ly) in zip(centers, part_names, label_pos):
        pill = FancyBboxPatch(
            (cx - 0.28, cy - 0.16), 0.56, 0.32,
            boxstyle="round,pad=0.02,rounding_size=0.14",
            facecolor=fs.SAND, edgecolor=fs.TEXT, linewidth=0.8, zorder=2,
        )
        ax1.add_patch(pill)
        for dx, dy in offsets:
            ax1.scatter([cx + dx], [cy + dy], s=20, color=fs.TEXT, zorder=5)
        ax1.text(lx, ly, pname, ha="center", va="center", fontsize=8.0, fontweight="bold", color=fs.TEXT)

    # Center algebraic identity summary (compact 3-line block with clean whitespace)
    ax1.text(0.0, 0.23, r"$A = \frac{1}{2} u v^{\mathsf{T}}$", ha="center", va="center", fontsize=7.5, color=fs.TEXT)
    ax1.text(0.0, -0.02, r"$A^{\mathsf{T}}A + AA^{\mathsf{T}} = I_2$", ha="center", va="center", fontsize=6.8, color=fs.ANNO)
    ax1.text(0.0, -0.25, r"$A^2 = (A^{\mathsf{T}})^2 = 0$", ha="center", va="center", fontsize=6.8, color=fs.ANNO)

    # --- Panel b: Lemma A (+2-part cycle splicing, shown for Delta = 1) ---
    ax2.set_xlim(-0.15, 11.55)
    ax2.set_ylim(-0.35, 5.10)
    ax2.axis("off")

    def draw_part_box(x, y, w, title, a_txt, b_txt, face, edge, tcol):
        box = FancyBboxPatch(
            (x, y), w, 1.04,
            boxstyle="round,pad=0.04,rounding_size=0.12",
            facecolor=face, edgecolor=edge, linewidth=0.95, zorder=2,
        )
        ax2.add_patch(box)
        ax2.text(x + w / 2, y + 0.80, title, ha="center", va="center", fontsize=7.8, fontweight="bold", color=tcol, zorder=3)
        ax2.text(x + w / 2, y + 0.47, a_txt, ha="center", va="center", fontsize=6.4, color=tcol, zorder=3)
        ax2.text(x + w / 2, y + 0.18, b_txt, ha="center", va="center", fontsize=6.3, color=tcol, zorder=3)

    # Top row: Before splicing
    ax2.text(
        0.0, 4.82,
        "Before splicing (tile size $s$, cycle $C_m$, $\\Delta = 1$)",
        ha="left", va="center", fontsize=7.6, fontweight="bold", color=fs.TEXT,
    )
    draw_part_box(0.45, 3.44, 2.20, "$P$", "$a = [y, y]$", "$b = [c, c{+}2]$", fs.SAND, fs.TEXT, fs.TEXT)
    draw_part_box(8.75, 3.44, 2.20, "$Q$", "$a = [x, x{+}2]$", "$b = [d_0, d_1]$", fs.SAND, fs.TEXT, fs.TEXT)
    ax2.add_patch(
        FancyArrowPatch(
            (2.77, 3.96), (8.63, 3.96),
            arrowstyle="-|>,head_length=5,head_width=3",
            color=fs.FINITE_SCHED, linewidth=1.2,
        )
    )
    ax2.text(5.70, 4.21, "replaced link $(P, Q)$: 4 tags", ha="center", va="center", fontsize=7.0, color=fs.FINITE_SCHED)

    # Clean vertical transition arrow with generous whitespace above and below
    ax2.add_patch(
        FancyArrowPatch(
            (5.70, 3.20), (5.70, 2.52),
            arrowstyle="-|>,head_length=4.8,head_width=2.8",
            color=fs.ANNO, linewidth=1.15,
        )
    )
    ax2.text(5.94, 2.86, "insert $Q_1, Q_2$", ha="left", va="center", fontsize=7.1, color=fs.ANNO)

    # Matching heading for bottom row: After splicing
    ax2.text(
        0.0, 2.12,
        "After splicing (tile size $s + 4$, cycle $C_{m+2}$)",
        ha="left", va="center", fontsize=7.6, fontweight="bold", color=fs.TEXT,
    )

    # Bottom row boxes with generous inter-box gaps so each arrow shows a crisp shaft + head
    xs_bot = [0.05, 2.88, 5.75, 9.16]
    bw_list = [2.08, 2.12, 2.66, 2.08]
    y_bot = 0.72
    draw_part_box(xs_bot[0], y_bot, bw_list[0], "$P$", "$a = [y, y]$", "$b = [c, c{+}2]$", fs.SAND, fs.TEXT, fs.TEXT)
    draw_part_box(xs_bot[1], y_bot, bw_list[1], "$Q_1$", "$a = [x, x{+}2]$", "$b = [d_0{+}2, d_1{+}2]$", fs.FINITE_SCHED, fs.FINITE_SCHED, "white")
    draw_part_box(xs_bot[2], y_bot, bw_list[2], "$Q_2$", "$a = [2s{-}x, 2s{+}4{-}x]$", "$b = [0, 0]$", fs.INFINITE, fs.INFINITE, "white")
    draw_part_box(xs_bot[3], y_bot, bw_list[3], "$Q$", "$a = [x, x{+}2]$", "$b = [d_0, d_1]$", fs.SAND, fs.TEXT, fs.TEXT)

    # Horizontal arrows centered inside each 0.67 gap
    arrow_pairs = [
        (xs_bot[0] + bw_list[0] + 0.11, xs_bot[1] - 0.11, fs.FINITE_SCHED),
        (xs_bot[1] + bw_list[1] + 0.11, xs_bot[2] - 0.11, fs.INFINITE),
        (xs_bot[2] + bw_list[2] + 0.11, xs_bot[3] - 0.11, fs.INFINITE),
    ]
    for x0, x1, col in arrow_pairs:
        ax2.add_patch(
            FancyArrowPatch(
                (x0, y_bot + 0.52), (x1, y_bot + 0.52),
                arrowstyle="-|>,head_length=4.5,head_width=2.6",
                color=col, linewidth=1.2,
            )
        )

    # Clean non-overlapping brackets with subtle upward end-ticks below bottom row
    def draw_bracket(x_left, x_right, y_line, tick_h, col, label):
        ax2.plot(
            [x_left, x_left, x_right, x_right],
            [y_line + tick_h, y_line, y_line, y_line + tick_h],
            color=col, linewidth=0.9,
        )
        ax2.text(
            0.5 * (x_left + x_right), y_line - 0.27,
            label, ha="center", va="center", fontsize=6.8, color=col, fontweight="bold",
        )

    draw_bracket(0.05, 5.00, 0.36, 0.08, fs.FINITE_SCHED, "same 4 tags as $(P, Q)$")
    draw_bracket(5.26, 11.24, 0.36, 0.08, fs.INFINITE, "4 fresh pairs at $f = s, s{+}1, s{+}2, s{+}3$")

    fig.tight_layout(w_pad=0.8)
    # Place panel letters at a shared figure-y baseline so 'a' and 'b' align identically
    b1 = ax1.get_position()
    b2 = ax2.get_position()
    y_top = max(b1.y1, b2.y1) + 0.01
    fig.text(b1.x0 - 0.01, y_top, "a", fontsize=10.5, fontweight="bold", ha="left", va="bottom", color=fs.TEXT)
    fig.text(b2.x0 - 0.01, y_top, "b", fontsize=10.5, fontweight="bold", ha="left", va="bottom", color=fs.TEXT)
    fs.save_fig(fig, "fig2_block_and_splicing")


def draw_krawczyk_margins(metrics: dict) -> None:
    """Figure 3: True zero-float contraction constants and inclusion margins for d = 5..13."""
    fs.apply()
    rows = metrics["chirped"]["rows"]
    ds = [r["d"] for r in rows]
    ns = [r["num_vars"] for r in rows]
    xs = list(range(len(ds)))
    # Plot exact computed upper bounds kappa_num / (S0 * S^3) from metrics.json
    denom = float(1 << (metrics["constants"]["S0_exp"] + 3 * metrics["constants"]["S_exp"]))
    kappas = [int(r["kappa_num_str"]) / denom for r in rows]
    margins = [r["margin_floor"] for r in rows]
    req_factor = metrics["constants"]["required_safety_factor"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(fs.FULL_WIDTH, 2.95))

    # --- Panel a: True contraction constant kappa ---
    fs.panel_label(ax1, "a", dx=-0.16, dy=1.04)
    ax1.axhline(1.0, color=fs.ANNO, linestyle=":", linewidth=0.95, zorder=1)
    ax1.axhline(1.0 / req_factor, color=fs.FINITE_SCHED, linestyle="--", linewidth=0.95, zorder=1)
    ax1.text(
        4.54, 1.38, r"contraction limit ($\kappa = 1$)",
        ha="right", va="bottom", fontsize=6.6, color=fs.ANNO,
        bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
    )
    ax1.text(
        4.54, 1.48 / req_factor, r"verifier threshold ($10^{-2}$)",
        ha="right", va="bottom", fontsize=6.6, color=fs.FINITE_SCHED,
        bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
    )

    for x, k, r in zip(xs, kappas, rows):
        ax1.vlines(x, 1e-8, k, color=fs.CHIRPED, linewidth=1.8, alpha=0.40, zorder=2)
        ax1.scatter([x], [k], s=40, color=fs.CHIRPED, edgecolor="white", linewidth=0.7, zorder=4)
        ax1.text(
            x, k * 2.35,
            rf"$\leq 2^{{-{r['kappa_neg_exp']}}}$",
            ha="center", va="bottom", fontsize=7.0, fontweight="bold", color=fs.CHIRPED,
        )

    ax1.set_yscale("log")
    ax1.yaxis.set_minor_locator(NullLocator())
    ax1.set_ylim(1e-8, 8.0)
    ax1.set_xlim(-0.62, 4.62)
    ax1.set_xticks(xs)
    ax1.set_xticklabels([f"$d={d}$\n($N={n}$)" for d, n in zip(ds, ns)])
    ax1.set_ylabel(r"Contraction bound $\kappa$ (ratio)")
    ax1.set_xlabel("Dimension $d$ and real system size $N$")

    # --- Panel b: True inclusion margin M = r / (eta + kappa r) ---
    fs.panel_label(ax2, "b", dx=-0.16, dy=1.04)
    ax2.axhline(1.0, color=fs.ANNO, linestyle=":", linewidth=0.95, zorder=1)
    ax2.axhline(float(req_factor), color=fs.FINITE_SCHED, linestyle="--", linewidth=0.95, zorder=1)

    for x, m_val, r in zip(xs, margins, rows):
        ax2.vlines(x, 1.0, m_val, color=fs.INFINITE, linewidth=1.8, alpha=0.38, zorder=2)
        ax2.scatter([x], [m_val], s=40, color=fs.INFINITE, edgecolor="white", linewidth=0.7, zorder=4)
        lbl = f"{r['margin_floor']:,}\n($2^{{{r['margin_log2']:.2f}}}$)"
        ax2.text(
            x, m_val * 1.65,
            lbl,
            ha="center", va="bottom", fontsize=5.8, fontweight="bold",
            color=fs.INFINITE, linespacing=1.15,
        )

    ax2.text(
        4.60, 1.55, "self-map limit ($M = 1$)",
        ha="right", va="bottom", fontsize=6.5, color=fs.ANNO,
        bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
        zorder=5,
    )
    ax2.text(
        4.60, 165.0, "verifier threshold ($M = 100$)",
        ha="right", va="bottom", fontsize=6.5, color=fs.FINITE_SCHED,
        bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
        zorder=5,
    )

    ax2.set_yscale("log")
    ax2.yaxis.set_minor_locator(NullLocator())
    ax2.set_ylim(0.45, 9.0e7)
    ax2.set_xlim(-0.68, 4.68)
    ax2.set_xticks(xs)
    ax2.set_xticklabels([f"$d={d}$\n($N={n}$)" for d, n in zip(ds, ns)])
    ax2.set_ylabel("Inclusion margin $M$ (ratio)")
    ax2.set_xlabel("Dimension $d$ and real system size $N$")

    fig.tight_layout(w_pad=1.65)
    fs.save_fig(fig, "fig3_krawczyk_margins")


def main() -> None:
    metrics = json.loads(METRICS_PATH.read_text())
    draw_coverage_roadmap(metrics, compact=False)
    draw_coverage_roadmap(metrics, compact=True)
    draw_block_and_splicing()
    draw_krawczyk_margins(metrics)


if __name__ == "__main__":
    main()
