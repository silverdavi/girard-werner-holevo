"""Shared figure style for the release bundle. Every plot script imports this module
and defines no inline colour hex literals.

Palette: warm archival on pure white, colourblind-safe (Deuteranopia / Protanopia tested:
terracotta, dusty blue, gold, and muted plum separate by both hue and luminance).
"""
from __future__ import annotations

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

# Semantic tokens (documented in figures/FIGURE_GUIDE.md).
INFINITE = "#B4502F"      # terracotta: closed-form infinite quotient classes (all odd d >= cutoff)
FINITE_SCHED = "#4E7384"  # dusty blue: six finite explicit quotient schedules (15, 19, 21, 23, 27, 35)
CHIRPED = "#6E5678"       # muted plum: zero-float Krawczyk chirped circulants (5, 7, 9, 11, 13)
ALGEBRAIC = "#CBA13C"     # gold: closed-form scalar / radical bases (d = 1, 3)
SAND = "#E8DFD1"          # warm sand: subtle neutral fills
TEXT = "#241E18"          # warm near-black: axes, labels, primary ink
ANNO = "#6B5E50"          # warm grey: secondary annotations, thresholds
GRID = "#ECE4D8"          # faint sand: optional background guides

ROOT = Path(__file__).resolve().parent.parent
FIGURES = ROOT / "figures"
FULL_WIDTH = 6.8   # inches, matching text width on 1in-margin a4paper/letter
HALF_WIDTH = 3.25


def apply() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica Neue", "TeX Gyre Heros", "DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "stixsans",
        "font.size": 8.5,
        "axes.labelsize": 8.5,
        "axes.titlesize": 8.5,
        "xtick.labelsize": 7.5,
        "ytick.labelsize": 7.5,
        "legend.fontsize": 7.5,
        "text.color": TEXT,
        "axes.labelcolor": TEXT,
        "axes.edgecolor": TEXT,
        "xtick.color": TEXT,
        "ytick.color": TEXT,
        "axes.linewidth": 0.65,
        "xtick.major.width": 0.65,
        "ytick.major.width": 0.65,
        "xtick.minor.width": 0.4,
        "ytick.minor.width": 0.4,
        "xtick.direction": "out",
        "ytick.direction": "out",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": False,
        "legend.frameon": False,
        "figure.dpi": 150,
        "savefig.dpi": 300,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
    })


def panel_label(ax, letter: str, dx: float = -0.06, dy: float = 1.04) -> None:
    ax.text(
        dx, dy, letter,
        transform=ax.transAxes,
        fontsize=10.5,
        fontweight="bold",
        ha="left",
        va="bottom",
        color=TEXT,
    )


def save_fig(fig, stem: str) -> None:
    FIGURES.mkdir(exist_ok=True)
    fig.savefig(
        FIGURES / f"{stem}.pdf",
        bbox_inches="tight",
        pad_inches=0.04,
        metadata={"Author": "", "Creator": "", "Producer": "", "Title": "", "CreationDate": None},
    )
    fig.savefig(
        FIGURES / f"{stem}.png",
        dpi=300,
        bbox_inches="tight",
        pad_inches=0.04,
        metadata={"Software": ""},
    )
    plt.close(fig)
    print(f"Saved figures/{stem}.pdf and figures/{stem}.png")
