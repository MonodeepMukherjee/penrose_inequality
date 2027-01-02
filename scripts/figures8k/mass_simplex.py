"""8K figure: lower and upper area bounds for three holes, over all ways to share the mass.

    python3 scripts/figures8k/mass_simplex.py [--preview PATH]

x_i = m_i / M, x_1 + x_2 + x_3 = 1. In units of 16 pi M^2 the least enclosing area A satisfies
    L = sum x_i^2  <=  A                          (calibration, any distances)
    A  <=  U = sum (3 x_i^2 - 2 x_i^3)            (M3, all distances >= M/sqrt 2).
Identities: U = 1 - 6 x1 x2 x3, and U - L = 4/9 - 6 d1 d2 d3 with d_i = x_i - 1/3.
Time-symmetric Brill-Lindquist data only (K = 0). Every number printed is computed here.
"""
import argparse
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.patheffects as pe
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.patches import Polygon
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2 = "#0b0e1a", "#f4f6ff", "#b9c1dc"
HEAT = LinearSegmentedColormap.from_list(
    "heat", ["#3a1c9c", "#8a1fc0", "#d9278f", "#ff5a4d", "#ffa02e", "#ffe45c"], N=4096)
COOL = LinearSegmentedColormap.from_list(
    "cool", ["#10225c", "#0f55a8", "#0596c4", "#13cfae", "#b6f77a"], N=4096)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "text.color": INK, "figure.facecolor": BG, "savefig.facecolor": BG})

SIDE, BASE, CENTRES = 4.3, 2.55, (2.8, 8.0, 13.2)     # inches
H = SIDE * np.sqrt(3) / 2
HALO = [pe.withStroke(linewidth=3.5, foreground=BG)]


def lower(x):
    return (x**2).sum(0)


def upper(x):
    return (3 * x**2 - 2 * x**3).sum(0)


def gap(x):
    return upper(x) - lower(x)


def check():
    """The closed forms used in the text, and the extreme values, on a fine lattice."""
    n = 600
    i, j = np.meshgrid(np.arange(n + 1), np.arange(n + 1))
    k = n - i - j
    x = np.array([i[k >= 0], j[k >= 0], k[k >= 0]]) / n
    d = x - 1 / 3
    assert np.allclose(upper(x), 1 - 6 * x.prod(0))
    assert np.allclose(gap(x), 4 / 9 - 6 * d.prod(0))
    assert np.isclose(lower(x).min(), 1 / 3) and np.isclose(upper(x).min(), 7 / 9)
    assert np.isclose(gap(x).max(), 1 / 2) and np.isclose(gap(x).min(), 0)
    half = np.array([.5, .5, 0])
    assert np.isclose(gap(half), 1 / 2)


def corners(cx):
    return np.array([[cx, BASE + H], [cx - SIDE / 2, BASE], [cx + SIDE / 2, BASE]])


def place(cx, x):
    return np.asarray(x) @ corners(cx)


def panel(ax, cx, fn, cmap, norm, levels, fmt, head, formula, where):
    V = corners(cx)
    px = np.linspace(cx - SIDE / 2, cx + SIDE / 2, 2200)
    py = np.linspace(BASE, BASE + H, 1906)
    X, Y = np.meshgrid(px, py)
    x1 = (Y - BASE) / H
    x3 = (X - cx) / SIDE + (1 - x1) / 2
    Z = fn(np.array([x1, 1 - x1 - x3, x3]))
    tri = Polygon(V, closed=True, fc="none", ec=INK, lw=2, joinstyle="round", zorder=5)
    im = ax.imshow(Z, extent=(px[0], px[-1], py[0], py[-1]), origin="lower", cmap=cmap,
                   norm=norm, interpolation="bilinear", zorder=1)
    im.set_clip_path(Polygon(V, closed=True, transform=ax.transData))
    cs = ax.contour(X[::4, ::4], Y[::4, ::4], Z[::4, ::4], levels=levels, colors="white",
                    linewidths=1.3, alpha=.85, zorder=2)
    cs.set_clip_path(Polygon(V, closed=True, transform=ax.transData))
    for lev, pt in where:                          # contour labels, at points on the contour
        ax.text(*place(cx, pt), fmt(lev), size=12.5, weight="semibold", ha="center",
                va="center", zorder=6, path_effects=HALO)
    ax.add_patch(tri)
    ax.text(cx, 7.37, head, size=19, weight="bold", ha="center", va="center")
    ax.text(cx, 6.97, formula, size=16, color=INK2, ha="center", va="center")
    ax.text(V[0, 0], V[0, 1] + .1, "all mass in hole 1", size=12.5, ha="center", va="bottom")
    ax.text(V[1, 0], BASE - .1, "all in hole 2", size=12.5, ha="left", va="top")
    ax.text(V[2, 0], BASE - .1, "all in hole 3", size=12.5, ha="right", va="top")
    return im


def on_ray(fn, lev, a, b):
    """Point between a and b where fn = lev (fn monotone there)."""
    a, b = np.array(a, float), np.array(b, float)
    s = np.sign(fn(b) - fn(a))
    lo, hi = 0., 1.
    for _ in range(60):
        m = (lo + hi) / 2
        if s * (fn(a + m * (b - a)) - lev) < 0:
            lo = m
        else:
            hi = m
    return a + lo * (b - a)


def marker(ax, cx, x, text, off):
    p = place(cx, x)
    ax.plot(*p, "o", ms=10, mfc="white", mec=BG, mew=2, zorder=8)
    ax.text(p[0] + off[0], p[1] + off[1], text, size=14, weight="bold", ha="center",
            va="center", zorder=8, path_effects=HALO)


def bar(ax, x0, x1, cmap, lo, hi, ticks, label):
    y = 1.62
    ax.imshow(np.linspace(0, 1, 4096)[None], extent=(x0, x1, y, y + .2), cmap=cmap,
              aspect="auto", zorder=2)
    for v, t in ticks:
        u = x0 + (x1 - x0) * (v - lo) / (hi - lo)
        ax.plot([u, u], [y - .06, y], color=INK2, lw=1.3)
        ax.text(u, y - .11, t, size=13, color=INK2, ha="center", va="top")
    ax.text((x0 + x1) / 2, y - .42, label, size=13, color=INK2, ha="center", va="top")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH")
    path = ap.parse_args().preview
    dpi = 120 if path else 480
    path = path or os.path.join(ROOT, "docs", "figures", "mass_simplex.png")
    check()
    f = plt.figure(figsize=(16, 9))
    ax = f.add_axes([0, 0, 1, 1])
    ax.axis("off")
    eq = np.full(3, 1 / 3)
    two = lambda v: f"{v:.2f}"
    top, mid = [1, 0, 0], [0, .5, .5]
    nl, ng = Normalize(1 / 3, 1), Normalize(0, 1 / 2)

    lev = [.36, .42, .5, .6, .7, .8, .9]
    panel(ax, CENTRES[0], lower, HEAT, nl, lev, two, "Area is at least",
          r"$L = x_1^2 + x_2^2 + x_3^2$", [(v, on_ray(lower, v, eq, top)) for v in lev[1:4]])
    lev = [.8, .84, .88, .92, .96]
    panel(ax, CENTRES[1], upper, HEAT, nl, lev, two, "Area is at most",
          r"$U = 1 - 6\,x_1 x_2 x_3$", [(v, on_ray(upper, v, eq, top)) for v in lev[1:]])
    lev = [.1, .2, .3, .4, 4 / 9, .48]
    lab = [(v, on_ray(gap, v, top, eq)) for v in lev[2:4]]
    lab += [(.48, on_ray(gap, .48, eq, mid))]
    panel(ax, CENTRES[2], gap, COOL, ng, lev, two, "Gap between the two",
          r"$U - L = 2\,\Sigma\,x_i^2(1 - x_i)$", lab)

    for cx, fn, t in zip(CENTRES, (lower, upper, gap), ("1/3", "7/9", "4/9")):
        num, den = map(int, t.split("/"))
        assert np.isclose(fn(eq), num / den)
        marker(ax, cx, eq, f"equal masses: {t}", (0, -.27))
    L0, R0 = CENTRES[0] - SIDE / 2, CENTRES[1] + SIDE / 2
    bar(ax, L0 + .9, R0 - .9, HEAT, 1 / 3, 1,
        [(1 / 3, "1/3")] + [(v, f"{v:.1f}") for v in (.5, .6, .7, .8, .9)] + [(1, "1")],
        r"area bound / $16\pi M^2$   (same colours in both triangles; 1 = Penrose bound)")
    cx = CENTRES[2]
    bar(ax, cx - SIDE / 2, cx + SIDE / 2, COOL, 0, .5,
        [(v, f"{v:.1f}") for v in (0, .1, .2, .3, .4, .5)], r"gap / $16\pi M^2$")

    f.text(.04, .945, "Three black holes: how tightly do the masses pin the area?", size=29,
           weight="bold", va="center")
    f.text(.04, .888, "Each point is one way to split the mass. The gap is widest, 1/2, for "
           "two equal holes and a vanishing third; it closes when one hole has it all.",
           size=16, color=INK2, va="center")
    f.text(.04, .025,
           r"$x_i = m_i/M$. Theorems for the least enclosing area of time-symmetric "
           r"Brill–Lindquist data ($K = 0$).  $L$: any distances, LowerBound.lean.  "
           "\n" r"$U$: distances at least $M/\sqrt{2}$, sphere areas in CloserHoles.lean.  "
           "Exact formulas, not simulated areas. In the gap map the straight contours are 4/9.",
           size=12.5, color=INK2, va="bottom", linespacing=1.35)
    ax.set_xlim(0, 16)
    ax.set_ylim(0, 9)
    ax.set_aspect("auto")
    f.savefig(path, dpi=dpi)
    plt.close(f)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
