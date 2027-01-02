"""8K figure: the spherically symmetric Penrose bound in dimensions n = 3..8.

    OMP_NUM_THREADS=1 python3 scripts/figures8k/dimension_constants.py [--preview DIR]

Writes docs/figures/dimension_constants.png (7680 x 4320), or a 1920 x 1080 preview in DIR.
Every curve is an exact formula evaluated here. The bound is SphericalDataDim.penrose, with
equality in SphericalDataDim.penrose_sharp (PenroseInequality/SphericalHigherDim.lean).
The normalization M = rho^(n-2)/2 is cross-checked numerically in check() below.
"""
import argparse
import os
from math import gamma, pi
import numpy as np
from scipy.integrate import quad
from scipy.special import beta
from scipy.optimize import minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, PANEL, INK, INK2, GRID = "#0b0e1a", "#111629", "#f4f6ff", "#b9c1dc", "#252c48"
DIMS = range(3, 9)
# dimension is ordered, so the hues run with increasing lightness
COL = dict(zip(DIMS, ["#8163ff", "#c552ff", "#ff4fa8", "#ff7a50", "#ffae2b", "#ffec5e"]))
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 14, "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "figure.facecolor": BG, "savefig.facecolor": BG, "axes.facecolor": PANEL,
    "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#3b4468", "axes.grid": True, "grid.color": GRID, "axes.axisbelow": True,
    "axes.spines.top": False, "axes.spines.right": False, "xtick.major.size": 0,
    "ytick.major.size": 0, "xtick.major.pad": 8, "ytick.major.pad": 7,
    "axes.labelsize": 14, "lines.solid_capstyle": "round"})


def omega(n):
    """Area of the unit sphere S^(n-1)."""
    return 2 * pi**(n / 2) / gamma(n / 2)


def mass(n, rho):
    """Least mass for horizon area radius rho, geometric normalization."""
    return rho**(n - 2) / 2


def phys(n):
    """E >= phys(n) rho^(n-2), E = (n-1) omega M / (8 pi) the energy with G = 1."""
    return (n - 1) * omega(n) / (16 * pi)


def height(n, rho):
    """Flamm profile int_1^rho ds / sqrt(s^(n-2) - 1), with s = 1 + t^2."""
    m = n - 2

    def f(t):
        return 2 / np.sqrt(m) if t < 1e-6 else 2 * t / np.sqrt(np.expm1(m * np.log1p(t * t)))
    return quad(f, 0, np.sqrt(rho - 1), limit=200)[0]


def total_height(n):
    """height(n, infinity) = B(1/2 - 1/m, 1/2) / m with m = n - 2, finite for n >= 5."""
    m = n - 2
    return beta(.5 - 1 / m, .5) / m


def check():
    """Schwarzschild psi = 1 + M/(2 r^m): the smallest sphere satisfies the bound with '='."""
    for n in DIMS:
        m, M = n - 2, 1.7
        rho = minimize_scalar(lambda r: r * (1 + M / (2 * r**m))**(2 / m),
                              bounds=(.1, 5), method="bounded",
                              options=dict(xatol=1e-10)).fun
        A = omega(n) * rho**(n - 1)
        assert abs(.5 * (A / omega(n))**(m / (n - 1)) - M) < 1e-8
    for n in range(5, 9):
        tail = 1e3**(2 - n / 2) / (n / 2 - 2)
        assert abs(height(n, 1e3) + tail - total_height(n)) < 1e-6
    assert abs(omega(3) - 4 * pi) < 1e-12 and abs(phys(3) - .5) < 1e-12
    assert abs(height(3, 4) - 2 * 3**.5) < 1e-9 and abs(height(4, 4) - np.arccosh(4)) < 1e-9


def curve(ax, x, y, n):
    ax.plot(x, y, color=COL[n], lw=9, alpha=.13)
    ax.plot(x, y, color=COL[n], lw=3)


def labels(ax, x, dx, gap, items, size=14.5):
    """Names at the curve ends (n, y, text), pushed apart to `gap`, with leader lines."""
    items = sorted(items, key=lambda t: t[1])
    y = np.array([t[1] for t in items])
    for _ in range(500):
        for i in range(len(y) - 1):
            d = gap - (y[i + 1] - y[i])
            if d > 0:
                y[i], y[i + 1] = y[i] - d / 2, y[i + 1] + d / 2
    for (n, y0, s), y1 in zip(items, y):
        ax.plot([x + .15 * dx, x + .85 * dx], [y0, y1], color=COL[n], lw=1.3, alpha=.8)
        ax.text(x + dx, y1, s, color=COL[n], weight="bold", size=size, va="center")


def draw():
    f = plt.figure(figsize=(16, 9))
    f.text(.04, .95, "One Penrose bound, six dimensions", size=33, weight="bold", va="center")
    f.text(.04, .896, "With spherical symmetry a horizon of area radius ρ needs mass at least "
           "$ρ^{n-2}/2$, and Schwarzschild attains it in every dimension.",
           size=17.5, color=INK2, va="center")
    W, H = .405, .25
    a, b = f.add_axes([.065, .566, W, H]), f.add_axes([.555, .566, W, H])
    c, d = f.add_axes([.065, .166, W, H]), f.add_axes([.555, .166, W, H])

    def head(ax, s):
        ax.set_title(s, loc="left", size=17, weight="bold", pad=11, color=INK)

    head(a, "Least mass against horizon radius   [theorem]")
    x = np.linspace(0, 1.5, 400)
    for n in DIMS:
        curve(a, x, mass(n, x), n)
    labels(a, 1.5, .045, .46, [(n, mass(n, 1.5), f"n = {n}") for n in DIMS])
    a.plot(1, .5, "o", ms=11, color=INK, mec=PANEL, mew=2, zorder=5)
    a.annotate("every curve passes\nthrough ρ = 1, M = 1/2", (1, .56), (.62, 2.6), size=14.5,
               ha="center", color=INK, arrowprops=dict(arrowstyle="-", color=INK2, lw=1.4,
                                                     shrinkB=6))
    a.set(xlim=(0, 1.72), ylim=(0, 6.2), xticks=[0, .5, 1, 1.5], xlabel="horizon area radius ρ",
          ylabel="least ADM mass M")

    head(b, "Same bound, scaled: mass against area   [theorem]")
    x = np.linspace(0, 4, 500)
    for n in DIMS:
        p = (n - 2) / (n - 1)
        curve(b, x, x**p, n)
    labels(b, 4, .16, .33, [(n, 4**((n - 2) / (n - 1)), f"n = {n}   power {n - 2}/{n - 1}")
                            for n in DIMS], 13.5)
    b.plot([0, 4], [0, 4], color=INK2, lw=1.6, ls=(0, (5, 4)))
    b.text(2.55, 2.83, "power 1: limit n → ∞", size=13.5, color=INK2, ha="right")
    b.plot(1, 1, "o", ms=11, color=INK, mec=PANEL, mew=2, zorder=5)
    b.set(xlim=(0, 5.6), ylim=(0, 4.05), xticks=range(5), yticks=range(5),
          xlabel="horizon area ÷ reference area", ylabel="mass ÷ reference mass")

    head(c, "Physical energy needed at ρ = 1, with G = 1   [exact]")
    for n in DIMS:
        v = phys(n)
        g = np.linspace(.25, 1, 256)[:, None]
        rgb = np.array(matplotlib.colors.to_rgb(COL[n]))
        bg = np.array(matplotlib.colors.to_rgb(PANEL))
        c.imshow((g[..., None] * rgb + (1 - g[..., None]) * bg), origin="lower",
                 extent=(n - .32, n + .32, 0, v), aspect="auto", zorder=2)
        c.text(n, v + .12, f"{v:.3f}", ha="center", size=15.5, weight="bold")
    c.grid(axis="x", visible=False)
    c.set(xlim=(2.45, 8.55), ylim=(0, 5.4), xticks=list(DIMS),
          xticklabels=[f"n = {n}" for n in DIMS], ylabel="least energy E")
    c.text(2.6, 4.9, r"$E = (n-1)\,ω_{n-1}\,M\,/\,8π$", size=16, color=INK2, va="center")

    head(d, "Shape of space outside the horizon   [exact]")
    x = 1 + np.linspace(0, 7**.5, 200)**2
    ends = []
    for n in DIMS:
        y = [height(n, t) for t in x]
        curve(d, x, y, n)
        if n > 4:
            top = total_height(n)
            s = f"n = {n}   → {top:.2f}"
        else:
            s = f"n = {n}   → ∞"
        ends.append((n, y[-1], s))
        print(n, f"omega {omega(n):.4f} phys {phys(n):.4f} z(8) {y[-1]:.4f}", s)
    labels(d, 8, .3, .47, ends, 13.5)
    d.text(1.25, 4.72, "height of the Schwarzschild funnel;\nfinite at infinity once n ≥ 5",
           size=14.5, color=INK, va="center", linespacing=1.3)
    d.set(xlim=(1, 10.6), ylim=(0, 5.6), xticks=[1, 2, 4, 6, 8],
          xlabel="distance from the axis ÷ horizon radius", ylabel="height ÷ horizon radius")
    f.text(.04, .018, "Theorem: Lean, SphericalDataDim.penrose and penrose_sharp. Spherically "
           "symmetric data, dominant energy condition, no trapped spheres outside the horizon, K decaying."
           "\nLower panels: closed formulas and quadrature, not formalized. M is the geometric mass"
           " (M = E when n = 3). The general spacetime inequality is not claimed.",
           size=13, color=INK2, va="bottom", linespacing=1.3)
    return f


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="DIR")
    o = ap.parse_args()
    check()
    path = os.path.join(o.preview or os.path.join(ROOT, "docs", "figures"),
                        "dimension_constants.png")
    draw().savefig(path, dpi=120 if o.preview else 480)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")
