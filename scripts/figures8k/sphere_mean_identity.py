"""8K figure: the mean of |x - c'|^-4 over a sphere of radius r about c is (d^2 - r^2)^-2.

    python3 scripts/figures8k/sphere_mean_identity.py [--preview PATH]

Left: the sphere r = 0.6 d, ray cast and coloured by the exact value of (d/|x - c'|)^4.
Right: two numerical means (product quadrature, Monte Carlo) against the formula.
"""
import argparse
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.colors import LinearSegmentedColormap, LogNorm
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "docs", "figures", "sphere_mean_identity.png")
BG, INK, INK2, GRID = "#0b0e1a", "#f4f6ff", "#b9c0dc", "#232a44"
CYAN, PINK, GOLD = "#22d3ee", "#ff4f9a", "#ffd23f"
CMAP = LinearSegmentedColormap.from_list(
    "hot", ["#1b2a8f", "#4b35d6", "#9a2fe0", "#e0309f", "#ff5a4d", "#ff9d2e", "#ffe14a",
            "#fffbd6"], N=4096)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 16, "figure.facecolor": BG,
    "axes.facecolor": BG, "savefig.facecolor": BG, "text.color": INK,
    "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#4a5378", "axes.grid": True, "grid.color": GRID, "grid.linewidth": 1.1,
    "axes.axisbelow": True, "axes.spines.top": False, "axes.spines.right": False,
    "xtick.major.size": 0, "ytick.major.size": 0, "xtick.major.pad": 7, "ytick.major.pad": 7})

R0 = 0.6                                         # r / d in the left panel; d = 1, c = 0
CP = np.array([.90, .22, 0.])                    # c', (right, up, towards the viewer)
CP[2] = np.sqrt(1 - CP @ CP)


def formula(r):
    return (1 - r * r)**-2.


def quad_mean(r, n=200):
    """Gauss-Legendre in z, trapezoid in the angle; the axis is NOT through c'."""
    z, w = np.polynomial.legendre.leggauss(n)
    p = 2 * np.pi * np.arange(2 * n) / (2 * n)
    s = np.sqrt(1 - z * z)[:, None]
    dist2 = (r * s * np.cos(p) - CP[0])**2 + (r * s * np.sin(p) - CP[1])**2 \
        + (r * z[:, None] - CP[2])**2
    return float(w @ (dist2**-2).mean(axis=1) / 2)


def mc_mean(r, rng, n=1_000_000):
    """Uniform random points on the sphere: mean and standard error."""
    v = rng.standard_normal((n, 3))
    v *= r / np.linalg.norm(v, axis=1)[:, None]
    f = ((v - CP)**2).sum(axis=1)**-2
    return f.mean(), f.std(ddof=1) / np.sqrt(n)


def sphere(ax, px, norm):
    """Ray-cast sphere with soft shading; the colour itself carries the value."""
    L = R0 * 1.01
    g = ((np.arange(px) + .5) / px * 2 - 1) * L
    X, Y = np.meshgrid(g, g)
    rho2 = X * X + Y * Y
    Z = np.sqrt(np.maximum(R0**2 - rho2, 0))
    f = ((X - CP[0])**2 + (Y - CP[1])**2 + (Z - CP[2])**2)**-2
    rgb = CMAP(norm(f))[..., :3] * (.80 + .20 * Z / R0)[..., None]
    a = np.clip((R0 - np.sqrt(rho2)) / (2 * L / px) + .5, 0, 1)
    ax.imshow(np.dstack([rgb, a]), extent=(-L, L, -L, L), origin="lower", zorder=3,
              interpolation="antialiased")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", help="write a 1920 x 1080 preview to this path")
    a = ap.parse_args()
    dpi, path = (120, a.preview) if a.preview else (480, OUT)

    rs = np.array([.1, .2, .3, .4, .5, .6, .7, .8, .9])
    ex = formula(rs)
    qd = np.array([quad_mean(r) for r in rs])
    rng = np.random.default_rng(58)
    mc = np.array([mc_mean(r, rng) for r in rs])
    qerr = np.abs(qd / ex - 1).max()
    dev, se = 100 * (mc[:, 0] / ex - 1), 100 * mc[:, 1] / ex
    print("quadrature max rel error", qerr)
    print("MC dev %", dev.round(3), "se %", se.round(3), "z", (dev / se).round(2))

    f = plt.figure(figsize=(16, 9))
    f.text(.035, .938, "The mean of |x − c′|⁻⁴ over a sphere is exactly (d² − r²)⁻²", size=33,
           weight="bold", va="center")
    f.text(.035, .872, "It equals the value on one circle: where the lines from c′ touch the "
           "sphere.", size=20, color=INK2, va="center")

    # ------------------------------------------------------------------ left: the sphere
    lo, hi = (1 + R0)**-4., (1 - R0)**-4.
    norm = LogNorm(lo, hi)
    ax = f.add_axes([.02, .185, .50, .60])
    ax.set_aspect("equal")
    ax.axis("off")
    H = .645
    W = H * (.50 * 16) / (.60 * 9)
    ax.set_xlim(-.72, -.72 + 2 * W)
    ax.set_ylim(-H, H)
    for s in np.linspace(.06, .008, 14):          # glow of c'
        ax.add_patch(plt.Circle(CP[:2], s, color=GOLD, alpha=.07, lw=0, zorder=8))
    ax.add_patch(plt.Circle(CP[:2], .016, color="#fffbe0", lw=0, zorder=9))
    sphere(ax, 900 if a.preview else 3000, norm)
    # Tangent circle: x . c' = r^2, radius r sqrt(1 - r^2), centre r^2 c'.
    e1 = np.cross(CP, [0, 1, 0])
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(CP, e1)
    t = np.linspace(0, 2 * np.pi, 1441)[:, None]
    C = R0**2 * CP + R0 * np.sqrt(1 - R0**2) * (np.cos(t) * e1 + np.sin(t) * e2)
    tang = np.sqrt(((C - CP)**2).sum(axis=1))
    assert np.allclose(tang**2, 1 - R0**2) and np.allclose((C**2).sum(axis=1), R0**2)
    front = np.where(C[:, 2] >= 0, 1, np.nan)
    ax.plot(C[:, 0] * front, C[:, 1] * front, color=INK, lw=4, zorder=6,
            path_effects=[pe.withStroke(linewidth=8, foreground="#0b0e1a99")])
    vis = np.flatnonzero(C[:-1, 2] > .02)
    vis = vis[np.argsort(C[vis, 1])]
    for i in vis[np.linspace(0, len(vis) - 1, 8).astype(int)]:
        ax.plot([C[i, 0], CP[0]], [C[i, 1], CP[1]], color=INK, lw=1.5, alpha=.75, zorder=7)
    ax.plot([0, CP[0]], [0, CP[1]], color=GOLD, lw=2.6, ls=(0, (5, 3)), zorder=7)
    ax.plot(0, 0, "o", ms=10, color=GOLD, mec=BG, mew=2, zorder=9)
    ax.text(-.03, -.05, "c", size=24, weight="bold", ha="right", va="center", zorder=10)
    ax.text(CP[0] + .035, CP[1] + .07, "c′", size=26, weight="bold", color=INK, va="center")
    f.text(.035, .80, f"Sphere about c, r = {R0}, d = 1", size=19, weight="bold")
    i = vis[-1]
    ax.annotate("Tangent circle:\nvalue = mean", C[i, :2], (.68, .53), size=18,
                weight="bold", va="center", linespacing=1.3,
                arrowprops=dict(arrowstyle="-", color=INK, lw=1.6, shrinkB=5))
    ax.text(.68, -.30, "Each tangent line has\nlength √(d² − r²)", size=16.5, color=INK2,
            va="center", linespacing=1.35)
    cax = f.add_axes([.055, .125, .40, .022])
    cb = f.colorbar(plt.cm.ScalarMappable(norm, CMAP), cax=cax, orientation="horizontal")
    cb.outline.set_visible(False)
    m0 = formula(R0)
    cax.xaxis.set_major_locator(FixedLocator([lo, 1, m0, 10, hi]))
    cax.xaxis.set_minor_locator(NullLocator())
    cax.set_xticklabels([f"{lo:.2f}", "1", f"mean {m0:.2f}", "10", f"{hi:.1f}"])
    cax.tick_params(labelsize=15, pad=5)
    cax.xaxis.get_ticklabels()[2].set(color=INK, weight="bold")
    cax.axvline(m0, color=BG, lw=6)
    cax.axvline(m0, color=INK, lw=3)
    cax.grid(False)
    f.text(.255, .158, "colour: |x − c′|⁻⁴, log scale", size=14.5, color=INK2,
           ha="center")

    # ------------------------------------------------------------------ right: the means
    bx = f.add_axes([.605, .385, .365, .395])
    r = np.linspace(0, .93, 600)
    bx.fill_between(r, (1 + r)**-4., (1 - r)**-4., color="#5b3df0", alpha=.22, lw=0)
    bx.plot(r, (1 - r)**-4., color=PINK, lw=3)
    bx.plot(r, formula(r), color=CYAN, lw=4.5)
    bx.plot(rs, qd, "o", ms=12, color=GOLD, mec=BG, mew=2, zorder=5)
    bx.set_yscale("log")
    bx.set_xlim(0, .95)
    bx.set_ylim(.05, 3e4)
    bx.yaxis.set_major_locator(FixedLocator([.1, 1, 10, 100, 1000, 10000]))
    bx.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:,.10g}"))
    bx.yaxis.set_minor_locator(NullLocator())
    bx.set_xticks(np.arange(0, 1, .1))
    bx.tick_params(labelbottom=False, labelsize=15)
    f.text(.565, .80, "Mean of |x − c′|⁻⁴ against r (d = 1)", size=19, weight="bold")
    k = dict(size=16.5, weight="bold", va="center")
    bx.text(.50, 1500, "largest value (d − r)⁻⁴", ha="right", **k)
    bx.plot([.51, .655], [1500, (1 - .655)**-4.], color=INK2, lw=1.3)
    bx.text(.04, 60, "curve: (d² − r²)⁻²\ndots: quadrature", linespacing=1.35, **k)
    bx.plot([.235, .33], [17, formula(.33) * 1.2], color=INK2, lw=1.3)
    bx.text(.03, .115, "band: all values on the sphere", ha="left", size=15, color=INK2,
            va="center")

    dx = f.add_axes([.605, .165, .365, .145])
    dx.axhline(0, color=CYAN, lw=3)
    dx.errorbar(rs, dev, yerr=2 * se, fmt="o", ms=10, color=PINK, mec=BG, mew=1.5,
                ecolor=PINK, elinewidth=3, capsize=5, capthick=2.5, zorder=4)
    lim = 1.25 * np.abs(np.r_[dev + 2 * se, dev - 2 * se]).max()
    dx.set_ylim(-lim, lim)
    dx.set_xlim(0, .95)
    dx.set_xticks(np.arange(0, 1, .1))
    dx.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:+g}%" if v else "0"))
    dx.tick_params(labelsize=15)
    dx.set_xlabel("r", size=16, labelpad=4)
    f.text(.565, .332, "Mean over 10⁶ random points: deviation from the formula", size=16.5,
           weight="bold")

    e = int(np.ceil(np.log10(qerr)))
    sup = str(e).translate(str.maketrans("-0123456789", "⁻⁰¹²³⁴⁵⁶⁷⁸⁹"))
    f.text(.035, .027, "Theorem for 0 ≤ r < d, proved in Lean (CloserHoles.lean). Numerics: "
           f"quadrature dots agree within 10{sup} relative; bars are ±2 standard errors.",
           size=14, color=INK2, va="center")
    f.savefig(path, dpi=dpi)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
