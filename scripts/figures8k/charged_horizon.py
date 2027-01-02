"""8K figure: the charged Penrose inequality in spherical symmetry (charged_horizon.png).

    python3 scripts/figures8k/charged_horizon.py [--preview PATH]

Everything drawn is a closed formula evaluated here (units of the ADM mass M, q = |Q|/M,
r = rho_a/M). The bound g(r) = r/2 + q^2/(2r) <= 1 is `penrose_charged` in Charged.lean.

Two remarks used in the figure are paper arguments, not Lean. Write F(x) = rho (h^2 - p^2)/2
= g(rho(x)) - mu(x), with mu the charged mass.
* rho_a >= |Q|: untrapped means F >= 0 and rho nondecreasing; F = 0 at the horizon and mu is
  nondecreasing, so g(rho(x)) >= g(rho_a) outside. But g strictly decreases on (0, |Q|) and rho
  runs continuously to infinity, so rho_a < |Q| is impossible.
* Each |Q| < rho_a < M + sqrt(M^2 - Q^2) occurs: take K = 0 and h^2 = 1 - 2 mu(rho)/rho
  + Q^2/rho^2 with mu = g(rho_a) near the horizon, raised smoothly to M far out, where mu < g.
"""
import argparse
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Polygon
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "docs", "figures", "charged_horizon.png")
BG, INK, INK2, GRID = "#0b0e1a", "#f4f6ff", "#b9c0dc", "#252b45"
CYAN, LIME = "#22d3ee", "#a3f03c"
CMAP = LinearSegmentedColormap.from_list(
    "heat", ["#1c1a6b", "#5b21b6", "#b01fa0", "#f0386b", "#ff7a32", "#ffd23f"], N=2048)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 15, "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
    "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#4a5273", "axes.spines.top": False, "axes.spines.right": False,
    "xtick.major.size": 0, "ytick.major.size": 0, "hatch.linewidth": 1.0})


def outer(q):
    return 1 + np.sqrt(1 - q * q)


def inner(q):
    return 1 - np.sqrt(1 - q * q)


def check():
    q = np.linspace(.01, 1, 400)
    for r in (outer(q), inner(q)):                       # both branches saturate the bound
        assert np.allclose(r / 2 + q * q / (2 * r), 1)
    for q0, r0 in ((.5, .8), (.8, 1.2), (.3, 1.7)):      # the construction in the docstring
        rho = r0 * np.geomspace(1 + 1e-9, 1e4, 200001)
        g0 = r0 / 2 + q0**2 / (2 * r0)
        t = np.clip((rho - 6) / 6, 0, 1)
        mu = g0 + (1 - g0) * t * t * (3 - 2 * t)
        assert g0 < 1 and np.all(1 - 2 * mu / rho + q0**2 / rho**2 > 0)


def main(dpi, path):
    check()
    f = plt.figure(figsize=(16, 9))
    f.text(.045, .938, "Charge shrinks the largest horizon a given mass allows", size=34,
           weight="bold", va="center")
    f.text(.045, .874, r"Spherical symmetry: $M \geq \rho_a/2 + Q^2/(2\rho_a)$.  At maximal "
           r"charge the horizon has at most a quarter of the uncharged area.",
           size=19, color=INK2, va="center")

    ax = f.add_axes([.082, .187, .535, .64])
    ax.set(xlim=(0, 1.14), ylim=(0, 2.3))
    ax.set_xticks([0, .2, .4, .6, .8, 1])
    ax.set_yticks([0, .5, 1, 1.5, 2])
    ax.tick_params(labelsize=17, pad=9)
    ax.grid(color=GRID, lw=1.1)
    ax.set_axisbelow(True)
    ax.set_xlabel(r"charge  $|Q|/M$", size=20, labelpad=5)
    ax.set_ylabel(r"horizon area radius  $\rho_a/M$", size=20, labelpad=12)

    q = np.sin(np.linspace(0, np.pi / 2, 1500))
    nx, ny = int(.535 * 16 * dpi / 1.14), int(.64 * 9 * dpi * 2 / 2.3)
    qq = (np.arange(nx) + .5) / nx
    rr = (np.arange(ny) + .5) / ny * 2
    G = rr[:, None] / 2 + qq[None]**2 / (2 * rr[:, None])
    im = ax.imshow(G, origin="lower", extent=(0, 1, 0, 2), cmap=CMAP, vmin=0, vmax=1,
                   aspect="auto", interpolation="nearest", zorder=2)
    region = np.r_[np.c_[q, outer(q)], [[0, 0]]]         # q <= r <= outer(q)
    im.set_clip_path(Polygon(region, transform=ax.transData))
    for c in (.2, .4, .6, .8):                           # g = c is a circle of radius c
        t = np.linspace(0, np.pi / 2, 300)
        ax.plot(c * np.cos(t), c + c * np.sin(t), color="white", lw=1.3, alpha=.6, zorder=3)
        ax.text(.02, 2 * c - .035, f"{c:.0%}", size=14.5, weight="semibold", va="top", zorder=4)

    ax.add_patch(Polygon(np.r_[np.c_[q, outer(q)], [[1, 2], [0, 2]]], fc=CYAN, alpha=.17,
                         ec="none", zorder=2))
    ax.add_patch(Polygon(np.c_[q, inner(q)].tolist() + [[0, 0]], fc="none", ec="#59628a",
                         hatch="//", lw=0, zorder=2))
    ax.plot([0, 1], [0, 1], color=LIME, lw=2.6, ls=(0, (5, 3)), zorder=5)
    ax.plot(q, inner(q), color=INK, lw=2.6, ls=(0, (2, 2)), zorder=5)
    ax.plot([0, 1.14], [2, 2], color=CYAN, lw=4, zorder=5)
    ax.plot([1, 1], [0, 2], color="#59628a", lw=1.6, zorder=4)
    ax.plot(q, outer(q), color=INK, lw=5.5, zorder=6, solid_capstyle="round")
    ax.plot(1, 1, "o", ms=19, mfc="#ff3d7f", mec="white", mew=3, zorder=8, clip_on=False)

    ax.text(.02, 2.07, r"Plain Penrose bound  $\rho_a = 2M$", size=19, weight="semibold")
    ax.text(.985, 1.9, "ruled out\nby the charge", size=16.5, ha="right", va="top",
            linespacing=1.2, zorder=7)
    ax.plot([.72, .72], [2.13, outer(.72)], color=INK, lw=2, zorder=7)
    ax.text(1.14, 2.17, "Reissner–Nordström: equality", size=17.5, weight="bold",
            ha="right", va="bottom")
    ax.text(.245, .92, "every size here occurs", size=17, weight="semibold", ha="center",
            zorder=7)
    ax.annotate("extremal\n" r"$\rho_a = |Q| = M$", (1, 1), (1.025, .80), size=16,
                va="top", linespacing=1.3, annotation_clip=False)
    a, b = .43, .43
    s = ax.transData.transform([[0, 0], [1, 1]])
    ang = np.degrees(np.arctan2(*(s[1] - s[0])[::-1]))
    ax.text(a, b + .025, r"$\rho_a = |Q|$", size=16, rotation=ang, ha="left", va="bottom",
            rotation_mode="anchor", zorder=7)
    ax.text(.985, .225, "formula only:\nno untrapped exterior", size=15,
            ha="right", va="top", linespacing=1.2, zorder=7)
    ax.text(1.07, 1.52, r"$|Q| > M$: no horizon", size=16, color=INK2, rotation=90,
            ha="center", va="center")

    # right: largest area against charge
    f.text(.668, .785, "Largest horizon area / $16\\pi M^2$", size=19,
           weight="semibold", va="center")
    bx = f.add_axes([.738, .385, .225, .365])
    qs = [0, .5, .8, .95, 1]
    sh = [(outer(x) / 2)**2 for x in qs]
    bx.barh(range(5), sh, height=.62, color=CMAP(1.0))
    for i, (x, v) in enumerate(zip(qs, sh)):
        bx.text(v + .02, i, f"{v:.0%}", va="center", size=19, weight="bold")
    bx.set(xlim=(0, 1.15), ylim=(4.5, -.5), xticks=[])
    bx.set_yticks(range(5), [f"{x:g}" for x in qs], size=17)
    bx.set_yticklabels([f"{x:g}" for x in qs], color=INK)
    bx.spines["bottom"].set_visible(False)
    bx.set_ylabel(r"$|Q|/M$", size=18, labelpad=10)

    f.text(.668, .318, r"Colour: $(\rho_a/2 + Q^2/2\rho_a)\,/\,M$", size=17, va="center",
           weight="semibold")
    cx = f.add_axes([.668, .262, .295, .026])
    cx.imshow(np.linspace(0, 1, 2048)[None], cmap=CMAP, aspect="auto", extent=(0, 1, 0, 1))
    cx.set(yticks=[], xticks=[0, .5, 1])
    cx.set_xticklabels(["0%", "50%", "100%"], size=15)
    for t, h in zip(cx.get_xticklabels(), ("left", "center", "right")):
        t.set_ha(h)
    for s_ in cx.spines.values():
        s_.set_visible(False)
    f.text(.668, .197, "Share of the mass that horizon and field\nalready use; the rest is "
           "matter outside.", size=15.5, color=INK2, va="top", linespacing=1.3)

    f.text(.045, .022, "Theorem (Lean: Charged.lean) for spherically symmetric data, "
           r"$K \neq 0$ allowed, charge only inside the horizon, untrapped exterior. Not the "
           "general Penrose inequality.\n"
           r"Paper only, not in Lean: $\rho_a \geq |Q|$, and that every size between $|Q|$ and "
           "the white curve occurs. Curves are exact formulas; no simulation.",
           size=14, color=INK2, va="bottom", linespacing=1.35)
    f.savefig(path, dpi=dpi)
    Image.MAX_IMAGE_PIXELS = None
    img = Image.open(path).convert("RGB")
    img.save(path, optimize=True)
    print(path, img.size, f"{os.path.getsize(path) / 1e6:.2f} MB")
    print([(x, round(float(outer(x)), 4), round(float(v), 4)) for x, v in zip(qs, sh)])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--preview", metavar="PATH")
    o = p.parse_args()
    main(120 if o.preview else 480, o.preview or OUT)
