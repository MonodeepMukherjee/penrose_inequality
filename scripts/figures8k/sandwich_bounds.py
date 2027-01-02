"""8K figure: the two-sided bound on the least enclosing area A of two equal holes.

    python3 scripts/figures8k/sandwich_bounds.py [--preview PATH]

Brill-Lindquist data, K = 0, a_1 = a_2 = M/4. Plotted: A / (16 pi M^2) against the distance d.
Theorems: lower bound sum m_i^2 / M^2 = 1/2 (calibration); upper bound 1 (Bray 2001, any
distance; elementary for d >= M/sqrt 2); elementary upper bound 27 sqrt 7 / 64 = 1.1162
(PenroseInequality/FluxConstant.lean).
Numerics: the curve. It is the smaller area of two kinds of axisymmetric star-shaped surfaces,
found by the solver of scripts/make_figures.py, so it is an upper bound for A, not a proof.
"""
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
PREVIEW = sys.argv[sys.argv.index("--preview") + 1] if "--preview" in sys.argv else None
sys.argv = sys.argv[:1]
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import brentq
import make_figures as mf
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.colors import LinearSegmentedColormap
from PIL import Image

BG, INK, INK2 = "#0b0e1a", "#f4f6ff", "#b9c1dc"
CYAN, PINK, YEL, RED, GREEN = "#1fc8f5", "#ff4fa3", "#ffd23f", "#ff6b4a", "#3ddc84"
K = 27 * np.sqrt(7) / 64                         # 1.1162
LOW = (2 * .5**2) / (2 * .5)**2                  # sum m_i^2 / M^2 for m_1 = m_2 = M/2
TH = .61                                                 # CloserStill: least d / M
XL, YL = (.1, 10), (.40, 1.36)


def curves():
    """Distances and areas for both kinds of surface. make_figures has M = 2, so d = 2q there."""
    q = np.geomspace(*XL, 61)
    com = [(x, mf.common(2 * x)) for x in np.r_[q[q < .75], .755, .76]]
    sep = [(x, mf.separate(2 * x)) for x in q if x > .3]
    return [np.array([(x, s[0]) for x, s in c if s]).T for c in (com, sep)]


def shape(ax, q, kind, color):
    """Cross-section of the computed surface, drawn in units of M."""
    s = (mf.common if kind == "common" else mf.separate)(2 * q)
    th = np.linspace(0, np.pi, 600)
    r = np.exp(L.legval(np.cos(th), s[1])) / 2
    x, y = r * np.cos(th), r * np.sin(th)
    for sg in ((0,) if kind == "common" else (-1, 1)):
        up = sg or 1
        px, py = up * np.r_[x, x[::-1]] + sg * q / 2, np.r_[y, -y[::-1]]
        ax.fill(px, py, color=color, alpha=.28, lw=0)
        ax.plot(px, py, color=color, lw=3)
    ax.plot([-q / 2, q / 2], [0, 0], "o", color=INK, ms=6)
    ax.axis("off")


def main():
    com, sep = curves()
    fc, fs = (lambda x, c=c: np.interp(np.log(x), np.log(c[0]), c[1]) for c in (com, sep))
    cross = brentq(lambda x: mf.common(2 * x)[0] - mf.separate(2 * x)[0], .55, .66, xtol=1e-5)
    Ac = mf.common(2 * cross)[0]
    At = mf.separate(2 * TH)[0]
    q = np.geomspace(*XL, 900)
    A = np.where(q < cross, fc(q), fs(q))
    assert (A > LOW).all() and (A < 1).all()
    print(f"crossover {cross:.4f} M, A there {Ac:.4f}; A at 0.61 M {At:.4f}; "
          f"ends {A[0]:.4f} {A[-1]:.4f}; K {K:.5f}")

    f = plt.figure(figsize=(16, 9), facecolor=BG)
    f.text(.045, .937, "Two black holes: the area is trapped from both sides", size=34,
           weight="bold", va="center", color=INK)
    f.text(.045, .874, "Two theorems fence in the least enclosing area A at every distance; "
           "the computed value slides from ceiling to floor.", size=18.5, color=INK2, va="center")
    ax = f.add_axes([.085, .188, .885, .645], facecolor=BG)
    ax.set(xscale="log", xlim=XL, ylim=YL)
    ax.grid(False)
    ax.minorticks_off()
    ax.spines[:].set_visible(False)

    cm = LinearSegmentedColormap.from_list("b", ["#0d4f6e", "#173a86", "#4a2585"], N=2048)
    ax.imshow(np.linspace(0, 1, 1024)[:, None], extent=(*XL, LOW, 1), aspect="auto", cmap=cm,
              origin="lower", interpolation="bilinear", interpolation_stage="rgba", zorder=1)
    ax.fill_between([XL[0], TH], 1, K, color=RED, alpha=.3, lw=0, zorder=1)
    ax.plot([TH, TH], [LOW, 1.335], color=INK2, lw=2.4, ls=(0, (5, 4)), zorder=3)
    ax.plot(XL, [1, 1], color=PINK, lw=11, zorder=4)
    ax.plot(XL, [LOW] * 2, color=GREEN, lw=5, zorder=4)
    ax.plot(XL, [K, K], color=RED, lw=3.6, zorder=4)

    lo, hi = q <= cross, q >= cross
    glow = [pe.Stroke(linewidth=12, foreground=BG, alpha=.55), pe.Normal()]
    ax.plot(q[lo], A[lo], color=YEL, lw=4.5, zorder=6)
    ax.plot(q[hi], A[hi], color=CYAN, lw=6, zorder=6, path_effects=glow)
    k = (sep[0] < cross) & (sep[1] < 1.27)
    ax.plot(np.r_[sep[0][k], cross], np.r_[sep[1][k], Ac], color=CYAN, lw=2.4, ls=(0, (2, 2)),
            zorder=5)
    k = com[0] > cross
    ax.plot(np.r_[cross, com[0][k]], np.r_[Ac, com[1][k]], color=YEL, lw=2.4, ls=(0, (2, 2)),
            zorder=5)
    ax.plot(cross, Ac, "o", ms=14, color=INK, mec=BG, mew=2.5, zorder=8)

    def t(x, y, s, size=17, c=INK, **kw):
        ax.text(x, y, s, size=size, color=c, zorder=9, **{"va": "center", **kw})
    t(9.7, K + .042, f"Elementary proof in Lean, any distance:  A ≤ {np.ceil(K * 1e4) / 1e4:.4f} · 16πM²", 19, weight="bold",
      ha="right")
    t(9.7, 1.055, "Ceiling, every distance (Bray 2001):  A ≤ 16πM²", 20, weight="bold", ha="right")
    t(9.7, LOW - .048, "Floor:  A ≥ 16π(m₁² + m₂²) = ½ · 16πM²", 21, weight="bold",
      ha="right")
    t(.104, LOW - .048, "Theorem at every distance (Lean: LowerBound.lean)", 16, INK2)
    t(.104, 1.06, "gap to Bray's theorem, general masses", 17)
    t(TH * 1.05, 1.275, "Any masses, any number of holes: our Lean proof reaches\nthe ceiling from d = 0.61 M on. Two equal holes: at every d",
      17.5, linespacing=1.35)
    t(.104, .925, "one common surface", 18, weight="bold")
    t(1.75, .875, "two separate surfaces", 18, weight="bold")
    ax.annotate(f"switch at d ≈ {cross:.3f} M\nA ≈ {Ac:.3f} · 16πM²", (cross, Ac),
                xytext=(.4, .775), size=16.5, color=INK, ha="center", va="center", zorder=9,
                linespacing=1.35, arrowprops=dict(arrowstyle="-", color=INK, lw=1.6, shrinkB=9))
    t(9.7, .945, "Allowed band", 21, weight="bold", ha="right")

    # cross-sections of computed surfaces, all at one scale
    u = .052                                     # figure width per unit of length M
    for x, y, d, kind, col in ((.175, .69, .2, "common", YEL), (.95, .64, 1., "separate", CYAN),
                               (4.6, .765, 3., "separate", CYAN)):
        cx, cy = f.transFigure.inverted().transform(ax.transData.transform((x, y)))
        w, h = (d + 1.5) * u, 1.5 * u * 16 / 9
        b = f.add_axes([cx - w / 2, cy - h / 2, w, h])
        shape(b, d, kind, col)
        b.set(xlim=(-(d + 1.5) / 2, (d + 1.5) / 2), ylim=(-.75, .75))
        b.patch.set_alpha(0)
        ax.text(x, y - (.118 if d < .5 else .085), f"d = {d:g} M", size=16,
                ha="center", va="center", zorder=9)

    ax.set_xticks([.1, .2, .5, 1, 2, 5, 10], ["0.1", "0.2", "0.5", "1", "2", "5", "10"], size=17,
                  color=INK2)
    ax.set_yticks([.5, .75, 1, K], ["0.50", "0.75", "1.00", f"{K:.3f}"], size=17, color=INK2)
    ax.set_xlabel("Coordinate distance between the holes, d / M  (log scale)", size=18,
                  color=INK, labelpad=6)
    ax.set_ylabel("A / 16πM²", size=18, color=INK, labelpad=8)
    f.text(.045, .020, "Theorems: straight lines. Numerics: the curve, the smaller of two "
           "axisymmetric minimal-surface areas, so an upper bound for A (dotted: the larger one).\n"
           "Insets: computed cross-sections, one common scale. Equal-mass Brill–Lindquist data, "
           "K = 0, m₁ = m₂ = M/2. Not the general spacetime Penrose inequality.",
           size=13.5, color=INK2, va="bottom", linespacing=1.3)
    path = PREVIEW or os.path.join(mf.OUT, "sandwich_bounds.png")
    f.savefig(path, dpi=120 if PREVIEW else 480, facecolor=BG)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
