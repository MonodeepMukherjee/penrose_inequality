"""8K infographic: what is proved where for the Penrose inequality (schematic map).

    python3 scripts/figures8k/problem_status_map.py [--preview PATH]

Statements come from the README; the M3, M3' and M6 lines follow Sandwich.lean, FluxConstant.lean and
SecondVariationExpansion.lean.
Region sizes carry no meaning. The two constants are evaluated here from their closed forms.
"""
import argparse
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import Circle, FancyBboxPatch
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2 = "#0b0e1a", "#f6f8ff", "#c3cbe6"
GREEN, BLUE, AMBER, PINK, GOLD = "#19e68c", "#35b6ff", "#ff9a3c", "#ff4fa3", "#ffe14d"
D_SHARP = 1 / np.sqrt(2)                              # M3: least distance / M
C_ANY = np.sqrt(27 * np.sqrt(7) / 64)                 # M3': constant on M, FluxConstant.lean
assert C_ANY < 1.0566
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold"})


def region(ax, x, y, w, h, color, a0, a1, z, ls="-", lw=2.6, r=.22):
    """Rounded region filled with a vertical gradient from a0 (bottom) to a1 (top)."""
    box = FancyBboxPatch((x + r, y + r), w - 2 * r, h - 2 * r, zorder=z + .2, fc="none",
                         boxstyle=f"round,pad={r},rounding_size={r}", ec=color, lw=lw, ls=ls)
    ax.add_patch(box)
    t = np.linspace(a0, a1, 256)[:, None, None]
    img = (1 - t) * np.array(to_rgb(BG)) + t * np.array(to_rgb(color))
    im = ax.imshow(img, extent=(x, x + w, y, y + h), origin="lower", aspect="auto",
                   interpolation="bilinear", zorder=z)
    im.set_clip_path(box)


def chip(ax, x, y, s, color, z=9):
    ax.text(x, y, s, size=12.5, weight="bold", color=BG, va="center", zorder=z,
            bbox=dict(boxstyle="round,pad=.32,rounding_size=.5", fc=color, ec="none"))


def pin(ax, x, y, s, size=13.5):
    ax.text(x, y, s, size=size, weight="bold", color=BG, ha="center", va="center", zorder=10,
            bbox=dict(boxstyle="round,pad=.35,rounding_size=.25", fc=GOLD, ec=BG, lw=2))


def hole(ax, x, y, r, color, z=8):
    for k in range(9, 0, -1):
        ax.add_patch(Circle((x, y), r * (1 + .1 * k), fc=color, alpha=.065, ec="none", zorder=z))
    ax.add_patch(Circle((x, y), r, fc="#03040a", ec=color, lw=2.6, zorder=z + .1))


def draw():
    f = plt.figure(figsize=(16, 9), facecolor=BG)
    ax = f.add_axes([0, 0, 1, 1])

    def txt(x, y, s, size=14, color=INK, **k):
        k = {"va": "center", "zorder": 9, "linespacing": 1.35, **k}
        ax.text(x, y, s, size=size, color=color, **k)

    txt(.5, 8.52, "The Penrose inequality: what is proved, and where", 32, weight="bold")
    txt(.5, 7.98, r"$M\geq\sqrt{A/16\pi}$ is settled for $K=0$. For $K\neq0$ it is checked here in "
        "spherical symmetry; the general case is claimed, not confirmed.", 17, INK2)

    # ---- K = 0
    txt(.55, 7.45, r"$K=0$   time-symmetric", 18, GREEN, weight="bold")
    region(ax, .5, 2.05, 7.3, 5.15, GREEN, .10, .30, 1)
    chip(ax, .85, 6.83, "PROVED, SHARP", GREEN)
    txt(.8, 6.4, "Any number of horizons", 20, weight="bold")
    txt(.8, 6.03, "Bray (2001)", 16, INK2)
    for x, y, r in ((6.05, 6.5, .27), (6.72, 6.8, .15), (6.95, 6.28, .2)):
        hole(ax, x, y, r, GREEN)
    region(ax, .8, 4.18, 6.7, 1.55, GOLD, .10, .20, 2)
    txt(1.02, 5.46, r"Brill–Lindquist holes, positive masses $-$ Lean, this repo", 14.5, GOLD,
        weight="bold")
    pin(ax, 1.28, 5.03, "M3")
    txt(1.72, 5.03, rf"sharp, if pairwise distance is at least $M/\sqrt{{2}}\approx{D_SHARP:.2f}\,M$",
        14.5)
    pin(ax, 1.28, 4.55, "M3′")
    txt(1.72, 4.55, rf"any distance, not sharp: factor below 1.0566 on $M$",
        14.5)
    region(ax, .8, 2.3, 6.7, 1.68, GREEN, .32, .46, 2)
    chip(ax, 1.1, 3.67, "PROVED, SHARP", GREEN)
    txt(1.05, 3.22, "One horizon component", 17, weight="bold")
    txt(1.05, 2.84, "Huisken–Ilmanen (2001)", 14.5)
    hole(ax, 4.72, 3.25, .27, GREEN)

    # ---- K != 0
    txt(8.25, 7.45, r"$K\neq0$   spacetime", 18, PINK, weight="bold")
    region(ax, 8.2, 2.05, 7.3, 5.15, PINK, .10, .30, 1, ls=(0, (5, 3)), lw=3.2)
    chip(ax, 8.55, 6.83, "CLAIMED, UNCONFIRMED", PINK)
    txt(8.5, 6.4, "General data, disconnected horizons allowed", 18, weight="bold")
    txt(8.5, 6.03, "OpenAI manuscript (27 Sep 2026). No independent confirmation found", 13.5, INK2)
    for x, col, tag, head, who in (
            (8.5, BLUE, "PROVED, NOT SHARP", "Some universal constant",
             "Allen–Bryden–Kazaras–\nKhuri (2025)"),
            (11.95, AMBER, "PREPRINT", "“Maximally\nparameterized” data",
             "Bray–Dolmen–Khuri–\nSchmidt (Oct 2026)")):
        region(ax, x, 4.18, 3.25, 1.55, col, .24, .42, 2)
        chip(ax, x + .28, 5.48, tag, col)
        two = "\n" in head
        txt(x + .2, 4.99 if two else 5.06, head, 13.5 if two else 15, weight="bold",
            linespacing=1.0)
        txt(x + .2, 4.5 if two else 4.58, who, 12.5, linespacing=1.1)

    # ---- spherical symmetry straddles the divide
    region(ax, 5.35, 2.42, 9.85, 1.44, GOLD, .20, .34, 4, lw=3.6)
    chip(ax, 5.68, 3.57, "PROVED, SHARP, IN LEAN", GOLD)
    txt(8.05, 3.57, "this repo.  Assumes dominant energy condition, no trapped sphere outside,"
        " $K$ decays", 12.5, GOLD)
    pin(ax, 5.87, 3.12, "M1")
    txt(6.3, 3.12, "Spherical symmetry, $K\\neq0$ allowed: inequality and rigidity", 16,
        weight="bold")
    pin(ax, 5.87, 2.7, "M2")
    txt(6.3, 2.7, "Schwarzschild attains equality; the decay of $K$ cannot be dropped", 14.5)
    hole(ax, 14.6, 2.93, .24, GOLD)

    # ---- bottom strip
    txt(.5, 1.7, "Also in this repo", 15, GOLD, weight="bold")
    for x, p, s in (
            (.78, "M4", "$n$ horizons, each satisfying the\ninequality: total area, factor "
             "$1/\\sqrt{n}$"),
            (5.3, "M5", "Spherical Jang graph: no blow-up\noutwards past untrapped spheres"),
            (9.85, "M6", "Near Schwarzschild, second order: expansion in\n"
             "Lean, given the properties of spherical harmonics")):
        pin(ax, x, 1.22, p)
        txt(x + .42, 1.22, s, 13.5)
    txt(.5, .5, "Schematic: region sizes carry no meaning. M3 and M3′ also follow from Bray’s "
        "theorem. They are now stated for $A$ itself, the coarea step included (Coarea.lean, Sandwich.lean).\n"
        "This repo does not prove the general spacetime inequality. $M$: ADM mass. "
        "$A$: least enclosing area (perimeter in the sense of De Giorgi). Status as of 2 January 2027.", 12.5, INK2)
    ax.set(xlim=(0, 16), ylim=(0, 9))
    ax.axis("off")
    return f


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH")
    a = ap.parse_args()
    path = a.preview or os.path.join(ROOT, "docs", "figures", "problem_status_map.png")
    draw().savefig(path, dpi=120 if a.preview else 480, facecolor=BG)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")
