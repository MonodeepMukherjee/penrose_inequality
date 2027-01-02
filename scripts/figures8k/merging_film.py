"""8K film strip: two equal holes approaching, written to docs/figures/merging_film.png.

    python3 scripts/figures8k/merging_film.py [--preview FILE]

With --preview: 1920 x 1080, written to FILE. Setting: time-symmetric (K = 0) Brill-Lindquist
data, each hole with a = M/4. The surfaces are numerical (axisymmetric, star-shaped), so each
ratio is a numerical upper bound for the least enclosing area A. The curves drawn as bounds are
theorems: A <= 16 pi M^2 (Bray 2001) and A >= 16 pi M^2 (M + d)/(M + 2d) > 16 pi (m1^2 + m2^2).
"""
import argparse
import os
import sys
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import brentq

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import make_figures as mf                                                      # noqa: E402
import matplotlib.pyplot as plt                                                # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, LogNorm                 # noqa: E402
from matplotlib.patches import FancyBboxPatch                                  # noqa: E402
from PIL import Image                                                          # noqa: E402

BG, FILM, INK, INK2 = "#0b0e1a", "#1b2036", "#f5f7ff", "#b9c1de"
CYAN, GREEN, GOLD = "#35e8ff", "#4be38a", "#ffc53d"
HEAT = LinearSegmentedColormap.from_list("heat", [
    "#170f45", "#3d1a8f", "#7a1fb8", "#c0269c", "#ee3f6b", "#ff7a3a", "#ffb52e", "#fff3a0"],
    N=4096)
FRAMES = np.round(np.arange(2.2, 0, -.3), 1)     # d/M, equally spaced
X0, PITCH, W = .052, .1113, .1063                # frame geometry, figure fractions
Y0, H = .437, .37


def solve(q):
    """{name: (A / 16 pi M^2, coefficients)} at distance q M; make_figures works with M = 2."""
    c = {"two": mf.separate(2 * q), "one": mf.common(2 * q)}
    return {n: v for n, v in c.items() if v}


def floor(q):
    return (1 + q) / (1 + 2 * q)


def frame(f, k, q, cand, norm, dpi):
    x0 = X0 + k * PITCH
    zm = 1.74
    xm = zm * (W * 16) / (H * 9)
    ax = f.add_axes([x0, Y0, W, H])
    nx, nz = int(W * 16 * dpi), int(H * 9 * dpi)
    x, z = np.meshgrid(np.linspace(-xm, xm, nx), np.linspace(-zm, zm, nz))
    psi = 1 + sum(.25 / np.sqrt(x**2 + (z - s * q / 2)**2 + 1e-9) for s in (-1, 1))
    im = ax.imshow(psi, extent=[-xm, xm, -zm, zm], origin="lower", norm=norm, cmap=HEAT,
                   interpolation="bilinear", interpolation_stage="rgba")
    ax.contour(x[::4, ::4], z[::4, ::4], psi[::4, ::4], [1.4, 1.6, 2, 3], colors="w",
               linewidths=.8, alpha=.28)
    best = min(cand, key=lambda n: cand[n][0])
    th = np.linspace(0, np.pi, 1500)
    for name, (_, c) in cand.items():
        r = np.exp(L.legval(np.cos(th), c)) / 2
        for s in ((-1, 1) if name == "two" else (0,)):
            up = 1 if s >= 0 else -1             # the lower surface is the mirror image
            px = np.r_[r * np.sin(th), -(r * np.sin(th))[::-1]]
            pz = up * np.r_[r * np.cos(th), (r * np.cos(th))[::-1]] + s * q / 2
            if name == best:
                ax.plot(px, pz, color=BG, lw=7)
                ax.plot(px, pz, color=CYAN, lw=4)
            else:
                ax.plot(px, pz, color="w", lw=2, ls=(0, (3, 2.5)))
    ax.plot([0, 0], [-q / 2, q / 2], "o", color=BG, ms=5, mec="w", mew=1)
    ax.set(xlim=(-xm, xm), ylim=(-zm, zm), xticks=[], yticks=[])
    ax.grid(False)
    ax.spines[:].set_visible(False)
    ax.text(.06, .978, f"d = {q:.1f} M", size=16.5, weight="semibold", va="top",
            transform=ax.transAxes)
    xc = x0 + W / 2
    v = cand[best][0]                            # never print a ratio below 1 as 1.000
    f.text(xc, .353, f"{v:.3f}" if v < .9995 else f"{np.floor(v * 1e5) / 1e5:.5f}",
           size=27, weight="bold", ha="center", va="center", color=INK)
    return im


def film(f):
    """Dark film base with sprocket holes."""
    x0, x1 = X0 - .008, X0 + 7 * PITCH + W + .008
    f.add_artist(FancyBboxPatch((x0, Y0 - .042), x1 - x0, H + .084, transform=f.transFigure,
                                boxstyle="square,pad=0", fc=FILM, ec="none", zorder=-5))
    n = 56
    for y in (Y0 - .0285, Y0 + H + .0125):
        for xc in np.linspace(x0 + .009, x1 - .009, n):
            f.add_artist(FancyBboxPatch(
                (xc - .0036, y), .0072, .016, transform=f.transFigure, mutation_aspect=16 / 9,
                boxstyle="round,pad=0,rounding_size=.0015", fc=BG, ec="none", zorder=-4))


def chart(f, sols, qstar):
    ax = f.add_axes([X0, .088, 7 * PITCH + W, .2])
    step = .3 / PITCH                            # d per figure fraction: frames align
    left = FRAMES[0] + step * W / 2
    right = FRAMES[-1] - step * W / 2
    q = np.linspace(left, max(right, 0), 300)
    ax.fill_between(q, floor(q), 1, color=CYAN, alpha=.09, lw=0)
    ax.plot(q, 1 + 0 * q, color=GOLD, lw=4)
    ax.plot(q, floor(q), color=GREEN, lw=4)
    ax.plot(q, .5 + 0 * q, color=GREEN, lw=1.8, ls=(0, (5, 4)))
    qs = np.array(sorted(sols, reverse=True))
    ax.plot(qs, [min(v[0] for v in sols[t].values()) for t in qs], color=CYAN, lw=3.4)
    fr = [min(v[0] for v in sols[t].values()) for t in FRAMES]
    ax.plot(FRAMES, fr, "o", color=CYAN, ms=11, mec=BG, mew=2)
    ys = min(v[0] for v in solve(qstar).values())
    ax.plot([qstar] * 2, [.6, 1], color="w", lw=1.6, ls=(0, (2, 2)))
    ax.text(qstar - .025, .634, f"jump to one surface\nat d ≈ {qstar:.3f} M", size=14,
            va="center", linespacing=1.15)
    ax.set(xlim=(left, right), ylim=(.38, 1.09), yticks=[.5, .75, 1], xticks=[])
    ax.set_yticklabels(["0.5", "0.75", "1"], size=14)
    ax.grid(False)
    ax.spines[["left", "bottom"]].set_visible(False)
    ax.text(left - .05, 1.025, "CEILING  16πM²  (theorem, Bray 2001)", size=14.5, va="bottom",
            weight="semibold")
    ax.text(1.72, .855, "best surface found (numerical)", size=14.5, va="bottom",
            weight="semibold")
    ax.text(1.6, .516, "FLOOR  (M+d)/(M+2d) · 16πM²  (theorem, Lean)", size=14,
            va="bottom", weight="semibold")
    ax.text(left - .05, .478, "simpler floor  16π(m₁²+m₂²) = ½ · 16πM²", size=13.5, va="top",
            color=INK2)
    print("switch", qstar, "ratio", ys)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--preview")
    a = p.parse_args()
    dpi = 120 if a.preview else 480
    plt.rcParams.update({"figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
                         "text.color": INK, "ytick.color": INK2})
    qstar = brentq(lambda q: mf.separate(2 * q)[0] - mf.common(2 * q)[0], .59, .65)
    sols = {float(q): solve(q) for q in
            np.r_[FRAMES, np.linspace(2.34, .03, 78), qstar + 1e-6, qstar - 1e-6]}
    for q, v in sorted(sols.items()):            # the numerics must respect both theorems
        if not v or not floor(q) < min(t[0] for t in v.values()) < 1:
            raise SystemExit(f"no surface, or a bound violated, at d = {q} M")
    f = plt.figure(figsize=(16, 9))
    f.text(X0 - .008, .948, "Two black holes close in: the area stays between two bounds",
           size=33, weight="bold", va="center")
    f.text(X0 - .008, .893, "As equal holes approach, the least-area surface found jumps "
           "from two pieces to one; its area nears 16πM² from below.", size=17,
           color=INK2, va="center")
    film(f)
    norm = LogNorm(1.2, 8)
    for k, q in enumerate(FRAMES):
        im = frame(f, k, q, sols[float(q)], norm, dpi)
        print(q, {n: round(float(v[0]), 7) for n, v in sols[float(q)].items()}, round(floor(q), 5))
    f.text(.5 * (2 * X0 + 7 * PITCH + W), .311, "↑  area of the cyan surface ÷ 16πM²  "
           "(numerical)", size=14, color=INK2, ha="center", va="center")
    chart(f, sols, qstar)
    ca = f.add_axes([.956, Y0, .010, H])
    cb = f.colorbar(im, cax=ca, extend="both", ticks=[1.5, 2, 3, 5])
    cb.ax.set_yticklabels(["1.5", "2", "3", "5"], size=14)
    cb.ax.minorticks_off()
    cb.outline.set_visible(False)
    ca.grid(False)
    ca.set_title("ψ", size=18, pad=12)
    f.text(X0 - .008, .014, "Time-symmetric (K = 0) Brill–Lindquist snapshots, not an evolution. Cyan: least area "
           "found among axisymmetric star-shaped surfaces, an upper bound for the true least "
           "area A.\nWhite dashes: the runner-up. Thin lines: ψ = 1.4, 1.6, 2, 3. d: coordinate "
           "distance, shared by frames and chart. Lean: Sandwich.lean. Both bounds: K = 0.",
           size=12.5, color=INK2, va="bottom", linespacing=1.3)
    out = a.preview or os.path.join(ROOT, "docs", "figures", "merging_film.png")
    f.savefig(out, dpi=dpi)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(out).convert("RGB")
    im.save(out, optimize=True)
    print(out, im.size, f"{os.path.getsize(out) / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
