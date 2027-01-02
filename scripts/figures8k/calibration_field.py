"""8K figure (7680 x 4320): the calibrating field X for two punctures.

    python3 scripts/figures8k/calibration_field.py [--preview PATH]

psi = 1 + a1/|x-c1| + a2/|x-c2|, m_i = 2 a_i, M = m1 + m2, time-symmetric data (K = 0).
X = 16 sum a_i^2 (x-c_i)/|x-c_i|^3 is divergence free off the punctures and |X| <= psi^4, so
every surface enclosing both punctures has area at least flux(X) = 16 pi (m1^2 + m2^2).
That bound is a theorem with a three-line proof, printed on the figure. The colours, the two
surfaces and their areas are numerical. All printed numbers are computed here.
"""
import argparse
import logging
import os
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import minimize
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.colors import LinearSegmentedColormap
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2 = "#0b0e1a", "#f6f7ff", "#b9c0dc"
CYAN, GREEN, GOLD = "#25e0ff", "#4dff9a", "#ffd23f"
# ordered by lightness, so it still reads as a scale in greyscale
LINES = LinearSegmentedColormap.from_list(
    "x", ["#4a4de0", "#8a3ff0", "#e0389f", "#ff6a3d", "#ffb02e", "#fff3a0"], N=2048)
FIELD = LinearSegmentedColormap.from_list(
    "b", ["#0b0e1a", "#15123a", "#33145a", "#611a5c", "#8a2c48", "#a8502c"], N=4096)
logging.getLogger("matplotlib.mathtext").setLevel(logging.ERROR)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "mathtext.cal": "Inter:italic", "text.color": INK,
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG})

A = np.array([.6, .4])            # a_1, a_2, so M = 2
C = np.array([-1.5, 1.5])         # positions on the axis of symmetry
M = 2 * A.sum()
UNIT = 16 * np.pi * M**2


def psi(z, s):
    return 1 + sum(a / np.hypot(z - c, s) for a, c in zip(A, C))


def field(z, s):
    q = [16 * a * a / np.hypot(z - c, s)**3 for a, c in zip(A, C)]
    return sum(k * (z - c) for k, c in zip(q, C)), sum(k * s for k in q)


def ratio(z, s):
    return np.hypot(*field(z, s)) / psi(z, s)**4


def streamline(z, s, h=.006, n=1500):
    P = [(z, s)]
    for _ in range(n):
        def unit(p):
            v = np.array(field(*p))
            return v / np.hypot(*v)
        p = np.array(P[-1])
        k1 = unit(p)
        P.append(tuple(p + h * unit(p + h / 2 * k1)))
        if abs(P[-1][0]) > 3.3 or abs(P[-1][1]) > 2.3:
            break
    return np.array(P)


# surfaces of revolution r = exp(sum c_l P_l(cos theta)) about (z0, 0)
NL = 15
X, W = L.leggauss(400)
PL = np.array([L.legval(X, e) for e in np.eye(NL)])
DP = np.array([L.legval(X, L.legder(e)) if e[0] == 0 else 0 * X for e in np.eye(NL)])


def area_flux(c, z0):
    """Area int psi^4 dH^2, and flux of X, by Gauss-Legendre quadrature."""
    r, D = np.exp(c @ PL), c @ DP
    sn = np.sqrt(1 - X * X)
    z, s = z0 + r * X, r * sn
    ar = 2 * np.pi * np.sum(W * psi(z, s)**4 * r * r * np.sqrt(1 + (sn * D)**2))
    vz, vs = field(z, s)          # nu dH^2 = r^2 (e_r - (r_theta / r) e_theta) dx dphi
    rt = -sn * D                  # r_theta / r
    fl = (vz * X + vs * sn) - rt * (-vz * sn + vs * X)
    return ar, 2 * np.pi * np.sum(W * r * r * fl)


def curve(c, z0, n=1601):
    t = np.linspace(0, np.pi, n)
    r = np.exp(L.legval(np.cos(t), c))
    z, s = z0 + r * np.cos(t), r * np.sin(t)
    return np.r_[z, z[::-1]], np.r_[s, -s[::-1]]


def compute():
    bound = 16 * np.pi * np.sum((2 * A)**2)
    best = []
    for a, c in zip(A, C):
        c0 = np.eye(NL)[0] * np.log(a)
        m = minimize(lambda c_: area_flux(c_, c)[0], c0, method="BFGS", options=dict(gtol=1e-5))
        best.append((m.x, c, *area_flux(m.x, c)))
    drawn = np.zeros(NL)
    drawn[[0, 1, 2, 3, 4]] = np.log(1.9), -.02, .33, .035, -.045
    drawn = (drawn, 0.0, *area_flux(drawn, 0.0))
    for fl in (sum(b[3] for b in best), drawn[3]):
        assert abs(fl / bound - 1) < 1e-6, fl / bound      # same flux through both
    z, s = np.meshgrid(np.linspace(-6, 6, 2400), np.linspace(1e-4, 4, 800))
    top = ratio(z, s).max()
    assert top <= 1
    a2 = sum(b[2] for b in best)
    print(f"bound {bound / UNIT:.4f}  two loops {a2 / UNIT:.4f}  drawn {drawn[2] / UNIT:.4f} "
          f"(units 16 pi M^2)  max |X|/psi^4 {top:.4f}")
    return bound / UNIT, a2 / UNIT, drawn[2] / UNIT, top, best, drawn


def draw(path, dpi):
    bound, two, big, top, best, drawn = compute()
    f = plt.figure(figsize=(16, 9))
    f.text(.035, .938, "One field, one lower bound on every enclosing surface", size=33,
           weight="bold", va="center")
    f.text(.035, .878, "The field X never outruns the area density, yet all of its flux must "
           "escape. So the area cannot be small.", size=18, color=INK2, va="center")

    # ---- field panel
    ax = f.add_axes([.035, .135, .595, .695])
    yl = 2.0
    xl = yl * (.595 * 16) / (.695 * 9)
    ax.set(xlim=(-xl, xl), ylim=(-yl, yl), xticks=[], yticks=[])
    for sp in ax.spines.values():
        sp.set_visible(False)
    nx = 1600
    z, s = np.meshgrid(np.linspace(-xl, xl, nx), np.linspace(-yl, yl, int(nx * yl / xl)))
    im = ratio(z, s).astype("f4")
    ax.imshow(im, extent=(-xl, xl, -yl, yl), origin="lower", cmap=FIELD, vmin=0,
              vmax=1, interpolation="bilinear", aspect="auto", zorder=0)
    seg, val = [], []
    for c, n in zip(C, (30, 22)):
        for t in (np.arange(n) + .5) * 2 * np.pi / n:
            p = streamline(c + .05 * np.cos(t), .05 * np.sin(t))[::3]
            seg += list(np.stack([p[:-1], p[1:]], 1))
            mid = (p[:-1] + p[1:]) / 2
            val += list(ratio(mid[:, 0], mid[:, 1]))
    lc = LineCollection(seg, cmap=LINES, array=np.array(val), linewidths=1.9,
                        capstyle="round", zorder=2)
    lc.set_clim(0, 1)
    ax.add_collection(lc)
    halo = dict(color=BG, lw=7, zorder=3)
    for b in best:
        q = curve(b[0], b[1])
        ax.plot(*q, **halo)
        ax.plot(*q, color=GREEN, lw=3.4, zorder=4)
    q = curve(drawn[0], drawn[1])
    ax.plot(*q, **halo)
    ax.plot(*q, color=CYAN, lw=3.6, zorder=4)
    # flux arrows: length proportional to |X| at equally spaced points of the curve
    Q = np.array(q).T
    ell = np.r_[0, np.cumsum(np.hypot(*np.diff(Q, axis=0).T))]
    for t in (np.arange(26) + .5) / 26 * ell[-1]:
        p = np.array([np.interp(t, ell, Q[:, 0]), np.interp(t, ell, Q[:, 1])])
        v = np.array(field(*p)) * .085
        ax.annotate("", p + v, p, zorder=5, arrowprops=dict(
            arrowstyle="-|>,head_width=.24,head_length=.42", color=INK, lw=2.4,
            shrinkA=0, shrinkB=0))
    tag = dict(boxstyle="round,pad=.35", fc=BG, ec="none", alpha=.88)
    for c, a, k in zip(C, A, "12"):
        ax.plot(c, 0, "o", ms=15, color=BG, mec=INK, mew=2.4, zorder=6)
        ax.text(c + .12 * (k == "1"), -a - .25, f"puncture {k}:  $m_{k}$ = {2 * a:.1f}", size=15,
                ha="center", va="center", bbox=tag, zorder=7)
    ax.text(-.25, 1.3, "any enclosing surface", size=17, weight="semibold", ha="center",
            va="center", bbox=tag | dict(ec=CYAN, lw=2), zorder=7)
    ax.text(0, .0, "smallest pair found", size=15, weight="semibold", ha="center",
            va="center", bbox=tag | dict(ec=GREEN, lw=2), zorder=7)
    for b, sg in zip(best, (1, -1)):
        zz = curve(b[0], b[1])[0]
        ax.annotate("", (zz.max() if sg > 0 else zz.min(), 0), (-sg * .58, 0), zorder=6,
                    arrowprops=dict(arrowstyle="-", color=GREEN, lw=2.2))

    # ---- colour scale
    cx = f.add_axes([.215, .1, .235, .017])
    cx.imshow(np.linspace(0, 1, 2048)[None], aspect="auto", cmap=LINES, extent=(0, 1, 0, 1))
    cx.set(xticks=[], yticks=[])
    for sp in cx.spines.values():
        sp.set_visible(False)
    f.text(.207, .108, "line colour  $|X|/ψ^4$   0", size=15, ha="right", va="center")
    f.text(.458, .108, f"1 = the limit (largest here {np.ceil(top * 1000) / 1000:.3f})", size=15,
           va="center")

    # ---- the argument
    x0 = .662
    f.text(x0, .812, "THEOREM IN THREE STEPS, CHECKED IN LEAN", size=15, weight="bold", color=GOLD,
           va="center")
    steps = [
        ("The field is never too strong", "$|X| ≤ 16\\,u^2 ≤ (1+u)^4 = ψ^4$,   $u = ψ-1$"),
        ("No flux is lost off the punctures",
         "div $X$ = 0, so flux = $16π\\,(m_1^2+m_2^2)$"),
        ("So area beats flux", "area = $∫ψ^4 ≥ ∫|X| ≥$ flux"),
    ]
    for i, (h, t) in enumerate(steps):
        y = .757 - .097 * i
        f.text(x0 + .012, y - .012, str(i + 1), size=19, weight="bold", color=BG, ha="center",
               va="center", bbox=dict(boxstyle="circle,pad=.28", fc=GOLD, ec="none"))
        f.text(x0 + .038, y, h, size=18, weight="semibold", va="center")
        f.text(x0 + .038, y - .036, t, size=15.5, color=INK2, va="center")

    # ---- the numbers
    f.text(x0, .452, "AREAS IN THIS PICTURE, in units of $16πM^2$", size=15, weight="bold",
           color=GOLD, va="center")
    bx = f.add_axes([x0, .135, .30, .295])
    rows = [("Flux of X: the floor, by theorem (gold mark)", bound, GOLD),
            ("Smallest pair found (numerical)", two, GREEN),
            ("The blue surface (numerical)", big, CYAN)]
    for i, (lab, v, col) in enumerate(rows):
        y = 2 - i
        bx.barh(y, v, height=.34, color=col, zorder=3)
        bx.text(0, y + .33, lab, size=15.5, va="center")
        bx.text(v + .02 * big, y, f"{v:.2f}", size=19, weight="bold", va="center", zorder=5,
                bbox=dict(fc=BG, ec="none", pad=2))
    for y in (0, 1):                 # the theorem's floor, marked on each bar
        bx.plot([bound, bound], [y - .24, y + .2], color=BG, lw=6, zorder=4)
        bx.plot([bound, bound], [y - .24, y + .2], color=GOLD, lw=3, zorder=5)
    bx.set(xlim=(0, big * 1.16), ylim=(-.3, 2.5), xticks=[], yticks=[])
    for sp in bx.spines.values():
        sp.set_visible(False)

    f.text(.035, .014,
           "Slice through the axis, time-symmetric data (K = 0).  $ψ = 1+a_1/r_1+a_2/r_2$, "
           "$m_i = 2a_i$, $M = m_1+m_2$.  $X = 16\\,(a_1^2\\,e_1/r_1^2+a_2^2\\,e_2/r_2^2)$, "
           "$e_i$ pointing away from puncture $i$.  White arrows: X, to scale.\n"
           "Lean: LowerBound.lean. This bounds area from below. It is not the Penrose inequality, "
           "which bounds the least area from above by $16πM^2$ (proved for K = 0 by Bray, "
           "2001).", size=12.5, color=INK2, va="bottom", linespacing=1.3)
    f.savefig(path, dpi=dpi)
    plt.close(f)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH", help="write a 1920 x 1080 version to PATH")
    o = ap.parse_args()
    if o.preview:
        draw(o.preview, 120)
    else:
        draw(os.path.join(ROOT, "docs", "figures", "calibration_field.png"), 480)
