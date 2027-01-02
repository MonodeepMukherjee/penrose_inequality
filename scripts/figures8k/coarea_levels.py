"""8K figure: the coarea step for three Brill-Lindquist holes.

    OMP_NUM_THREADS=1 python3 scripts/figures8k/coarea_levels.py [--preview PATH]

Writes docs/figures/coarea_levels.png (7680 x 4320), or a 1920 x 1080 preview to PATH.
Test function: f = clamp(log(u / LO) / log(HI / LO)), u = psi - 1 = sum a_i / |x - c_i|.
Areas int_{f=t} psi^4 dH^2 come from marching tetrahedra; the mean over t is checked against an
independent volume integral of psi^4 |grad f|. Numerics, no error bounds: an illustration.
"""
import argparse
import os
from itertools import permutations
import numpy as np
from scipy import ndimage
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.collections import LineCollection
from matplotlib.colors import LinearSegmentedColormap
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2, GRID = "#0b0e1a", "#f4f6ff", "#b3bbd6", "#252b45"
CYAN, LIME = "#35e6ff", "#a6ff4d"
CMAP = LinearSegmentedColormap.from_list("glow", [
    "#1b1f6b", "#4b2bd0", "#9a2be8", "#ee2fb0", "#ff5a5f", "#ff9a2e", "#ffe14a"], N=4096)
A = np.array([0.42, 0.33, 0.25])
C = np.array([[-0.85, -0.35], [0.75, -0.45], [0.10, 0.95]])   # all in the plane z = 0
S = A.sum()
LO, HI = 0.30, 3.0
UNIT = 64 * np.pi * S**2                                     # 16 pi M^2, M = 2S
LOG = np.log(HI / LO)


def u_of(x, y, z):
    return sum(a / np.sqrt((x - p)**2 + (y - q)**2 + z * z) for a, (p, q) in zip(A, C))


def level(t):
    return LO * np.exp(LOG * t)


# ------------------------------------------------------------------- areas of the level sets
def _tets():
    """The six tetrahedra of a cube (Kuhn), as corner indices 4x + 2y + z."""
    out = []
    for p in permutations((4, 2, 1)):
        out.append([0, p[0], p[0] + p[1], 7])
    return out


def _cut(P, G, i, j):
    """Zero of the linear interpolant on the edge i-j of each tetrahedron."""
    n = np.arange(len(P))
    gi, gj = G[n, i], G[n, j]
    return P[n, i] + (gi / (gi - gj))[:, None] * (P[n, j] - P[n, i])


def _tri(p, q, r):
    ar = .5 * np.linalg.norm(np.cross(q - p, r - p), axis=1)
    val = sum((1 + u_of(*((a + b) / 2).T))**4 for a, b in ((p, q), (q, r), (r, p))) / 3
    return float(ar @ val)


def box_area(s, lo, hi, n):
    """int psi^4 over {u = s} in a box with z >= 0."""
    ax = [np.linspace(lo[k], hi[k], n + 1) for k in range(3)]
    X = np.meshgrid(*ax, indexing="ij", sparse=True)
    g = np.log(u_of(*X) / s)
    pos = g > 0
    cnt = sum(pos[i:n + i, j:n + j, k:n + k].astype(np.int8)
              for i in (0, 1) for j in (0, 1) for k in (0, 1))
    cell = np.argwhere((cnt > 0) & (cnt < 8))
    off = np.array([[c >> 2 & 1, c >> 1 & 1, c & 1] for c in range(8)])
    idx = cell[:, None] + off
    G8 = g[idx[..., 0], idx[..., 1], idx[..., 2]]
    P8 = np.stack([ax[k][idx[..., k]] for k in range(3)], -1)
    tot = 0.
    for t in _tets():
        G, P = G8[:, t], P8[:, t]
        o = np.argsort(G, axis=1)                            # ascending
        k = (G > 0).sum(1)
        for m in (1, 2, 3):
            w = k == m
            Gm, Pm, om = G[w], P[w], o[w]
            if not len(Gm):
                continue
            e = lambda i, j: _cut(Pm, Gm, om[:, i], om[:, j])
            if m == 1:
                tot += _tri(e(0, 3), e(1, 3), e(2, 3))
            elif m == 3:
                tot += _tri(e(0, 1), e(0, 2), e(0, 3))
            else:
                a, b, c, d = e(0, 2), e(0, 3), e(1, 3), e(1, 2)
                tot += _tri(a, b, c) + _tri(a, c, d)
    return tot


def level_area(s, n=72):
    """(area, number of components) of {u = s}; one box for each component."""
    R = S / s + 1.3
    g = np.linspace(-R, R, 401)
    lab, k = ndimage.label(u_of(g[:, None], g[None], 0) > s)   # holes lie in z = 0
    h, tot = g[1] - g[0], 0.
    for sl in ndimage.find_objects(lab):
        lo = [g[q.start] - 2 * h for q in sl]
        hi = [g[q.stop - 1] + 2 * h for q in sl]
        zmax = .5 * max(hi[0] - lo[0], hi[1] - lo[1])
        tot += 2 * box_area(s, lo + [0.], hi + [zmax], n)
    return tot, k


def split(t0, t1, k):
    """Largest t in [t0, t1] (bisection) with k pieces at t0; seen on a 401 x 401 grid."""
    g = np.linspace(-2, 2, 401)
    U = u_of(g[:, None], g[None], 0)
    for _ in range(14):
        m = (t0 + t1) / 2
        t0, t1 = (m, t1) if ndimage.label(U > level(m))[1] <= k else (t0, m)
    return t0


def volume_integral(nr=500, nt=64, nph=120):
    """int psi^4 |grad f|: polar coordinates at each hole, smooth partition of unity."""
    lr = np.linspace(np.log(.03), np.log(8.), nr + 1)
    r = np.exp(.5 * (lr[1:] + lr[:-1]))[:, None, None]
    x, w = np.polynomial.legendre.leggauss(nt)
    sn = np.sqrt(1 - x * x)
    ph = 2 * np.pi * (np.arange(nph) + .5) / nph
    tot = 0.
    for i in range(3):
        D = []
        for j in range(3):
            d = C[i] - C[j]
            D.append(np.stack(np.broadcast_arrays(
                d[0] + r * (sn[:, None] * np.cos(ph)), d[1] + r * (sn[:, None] * np.sin(ph)),
                r * x[:, None])))
        R = [np.sqrt((v * v).sum(0)) for v in D]
        u = sum(a / q for a, q in zip(A, R))
        gr = np.sqrt((sum(a * v / q**3 for a, v, q in zip(A, D, R))**2).sum(0))
        pu = (A[i] / R[i])**4 / sum((a / q)**4 for a, q in zip(A, R))
        F = (1 + u)**4 * gr / u / LOG * pu * ((u > LO) & (u < HI)) * r**3
        tot += (F.sum(2).sum(0) @ w) * (lr[1] - lr[0]) * 2 * np.pi / nph
    return tot


# ------------------------------------------------------------------- landscape (orthographic)
AZ, EL, H = np.radians(24), np.radians(40), 1.75            # H = drawn height of f = 1
WIN = (-3.70, 3.55, -2.45, 3.20)                            # window in projected units
FLOOR = 3.6


def turn(x, y):
    """Plane to (right, away from the viewer)."""
    return x * np.cos(AZ) + y * np.sin(AZ), -x * np.sin(AZ) + y * np.cos(AZ)


def project(x, y, f):
    a, b = turn(np.asarray(x, float), np.asarray(y, float))
    return a, b * np.sin(EL) + f * H * np.cos(EL)


def height(a, b):
    x, y = a * np.cos(AZ) - b * np.sin(AZ), a * np.sin(AZ) + b * np.cos(AZ)
    u = u_of(x, y, 1e-4)
    gx = sum(-m * (x - p) / ((x - p)**2 + (y - q)**2 + 1e-8)**1.5 for m, (p, q) in zip(A, C))
    gy = sum(-m * (y - q) / ((x - p)**2 + (y - q)**2 + 1e-8)**1.5 for m, (p, q) in zip(A, C))
    raw = np.log(u / LO) / LOG
    on = (raw > 0) & (raw < 1)
    k = on / u / LOG
    return np.clip(raw, 0, 1), k * (gx * np.cos(AZ) + gy * np.sin(AZ)), \
        k * (-gx * np.sin(AZ) + gy * np.cos(AZ)), raw


def landscape(nx, ny, px, best):
    """RGB image; px is the width of a contour line in pixels."""
    a = np.linspace(WIN[0], WIN[1], nx)
    Y = np.linspace(WIN[3], WIN[2], ny)
    b = np.linspace(-FLOOR, FLOOR, 3000)
    img = np.zeros((ny, nx, 3), np.float32)
    bg = np.array([int(BG[i:i + 2], 16) / 255 for i in (1, 3, 5)], np.float32)
    dx = a[1] - a[0]
    levels = np.arange(1, 20) / 20
    light = np.array([-.55, -.35, .76])
    light /= np.linalg.norm(light)
    for q in range(0, nx, 256):
        aa = a[q:q + 256]
        f = height(aa[None], b[:, None])[0]
        top = np.maximum.accumulate(b[:, None] * np.sin(EL) + f * H * np.cos(EL), axis=0)
        top += 1e-9 * np.arange(len(b))[:, None]
        bb = np.stack([np.interp(Y, top[:, j], b, left=np.nan, right=np.nan)
                       for j in range(len(aa))], 1)          # first point hit by each ray
        inside = np.isfinite(bb)
        bb = np.nan_to_num(bb)
        f, fa, fb, raw = height(aa[None], bb)
        nz = 1 / np.sqrt(1 + H * H * (fa**2 + fb**2))
        sh = np.clip((-H * fa * light[0] - H * fb * light[1] + light[2]) * nz, 0, 1)
        col = CMAP(f)[..., :3].astype(np.float32) * (.30 + .80 * sh)[..., None]
        # gradient of f along the screen, so that lines have a constant width in pixels
        jac = np.sin(EL) + H * np.cos(EL) * fb
        jac = np.where(np.abs(jac) < .05, .05, jac)
        fY = fb / jac
        fX = fa - fb * (H * np.cos(EL) * fa) / jac
        gs = np.sqrt(fX**2 + fY**2) * dx + 1e-9
        flat = (raw <= 0) | (raw >= 1)
        near = levels[np.clip(np.rint(f * 20).astype(int) - 1, 0, 18)]
        d = np.where(flat, 1e9, np.abs(raw - near) / gs / px)
        glow = .85 * np.exp(-d**2 * 1.4) + .30 * np.exp(-d / 2.6)
        col += glow[..., None] * (.35 + .75 * CMAP(np.clip(f + .08, 0, 1))[..., :3])
        # floor: a polar grid about the centre of mass, and the edge of the support
        fl = raw <= 0
        x, y = aa[None] * np.cos(AZ) - bb * np.sin(AZ), aa[None] * np.sin(AZ) + bb * np.cos(AZ)
        rad = np.hypot(x - A @ C[:, 0], y - A @ C[:, 1])
        fade = np.clip((FLOOR - .05 - np.hypot(aa[None], bb)) / 1.1, 0, 1)
        col = np.where(fl[..., None], bg + fade[..., None] * np.array([.035, .035, .16]), col)
        near = np.abs(rad - np.rint(rad / .3) * .3) / dx
        col += (fl * fade * .28 * np.exp(-(near / px)**2 * 2))[..., None] * \
            np.array([.35, .4, 1.])
        d = np.where(flat, 1e9, np.abs(raw - best) / gs / px)
        k = np.exp(-(d / 1.9)**4)[..., None]
        col += .55 * np.exp(-d / 5)[..., None] * np.array([.21, .9, 1.])
        col = col * (1 - k) + k * np.array([.72, 1., 1.])
        img[:, q:q + 256] = np.where(inside[..., None], col, bg)
    return np.clip(img, 0, 1)


# ------------------------------------------------------------------- figure
def draw(path, dpi):
    ts = np.linspace(0, 1, 81)
    res = [level_area(level(t)) for t in ts]
    ar, comp = np.array([r[0] for r in res]) / UNIT, np.array([r[1] for r in res])
    mean = float(np.sum((ar[1:] + ar[:-1]) / 2 * np.diff(ts)))
    vol = volume_integral() / UNIT
    i = int(ar.argmin())
    best, low = ts[i], ar[i]
    fine = level_area(level(best), 130)[0] / UNIT
    one = level_area(HI, 130)[0] / UNIT
    print(f"mean {mean:.5f}  volume integral {vol:.5f}  min {low:.5f} (fine {fine:.5f}) at "
          f"t={best:.4f}  end {ar[-1]:.5f} (fine {one:.5f})")
    print("components", [(float(ts[k]), int(comp[k])) for k in range(81)
                         if k == 0 or comp[k] != comp[k - 1]])
    assert abs(mean / vol - 1) < 3e-3 and abs(fine / low - 1) < 2e-3
    below = ts[ar <= mean]
    share = float(np.mean(ar <= mean))
    print(f"below the mean for t in [{below[0]:.3f}, {below[-1]:.3f}], share {share:.3f}")

    plt.rcParams.update({
        "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
        "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
        "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2})
    fig = plt.figure(figsize=(16, 9), facecolor=BG)
    fig.text(.035, .94, "The coarea step: some slice is at most the average", size=33,
             weight="bold", va="center")
    fig.text(.035, .876, "Slice a test function  f  at every height  t.  The average slice area "
             "is  ∫ψ⁴|∇f|,  so at least one slice around the holes is no bigger.",
             size=17, color=INK2, va="center")

    box = [.0, .085, .615, .615 * 16 / 9 * (WIN[3] - WIN[2]) / (WIN[1] - WIN[0])]
    ax = fig.add_axes(box)
    nx, ny = round(box[2] * 16 * dpi), round(box[3] * 9 * dpi)
    ax.imshow(landscape(nx, ny, dpi / 120 * .95, best), extent=WIN, aspect="auto",
              interpolation="nearest")
    ax.set_xlim(WIN[:2])
    ax.set_ylim(WIN[2:])
    ax.axis("off")
    halo = [pe.withStroke(linewidth=4, foreground=BG)]
    for (p, q), m, dx, dy in zip(C, A, (-.55, 1.35, 1.0), (.75, .42, .34)):
        X, Y = project(p, q, 1)
        ax.annotate(f"hole, mass {2 * m / (2 * S):.2f} M", (X, Y), (X + dx, Y + dy), size=15,
                    weight="semibold", ha="center", path_effects=halo,
                    arrowprops=dict(arrowstyle="-", color=INK, lw=1.4, shrinkB=0))
        ax.plot(X, Y, "o", ms=6, mfc=BG, mec=INK, mew=1.5)
    g = np.linspace(-3, 3, 1201)
    fig_c = ax.contour(*project(g[None], g[:, None], best), u_of(g[None], g[:, None], 1e-4),
                       levels=[level(best)], alpha=0)
    v = np.concatenate([s for s in fig_c.allsegs[0]])
    P = v[v[:, 0].argmin()]
    ax.annotate(f"smallest slice:\n$t$ = {best:.2f}", P, (-2.62, 1.62), size=17,
                weight="bold", color=CYAN, ha="center", path_effects=halo, linespacing=1.25,
                arrowprops=dict(arrowstyle="-", color=CYAN, lw=1.8, shrinkB=2))
    ax.text(-2.85, -1.95, "$f$ = 0  far away", size=15, color=INK2, ha="center",
            path_effects=halo)
    ax.text(3.45, 1.95, "$f$ = 1  on the\nthree flat tops", size=15, color=INK2, ha="right",
            va="center", linespacing=1.3)

    ax = fig.add_axes([.665, .335, .305, .435], facecolor=BG)
    for s in ax.spines.values():
        s.set_visible(False)
    ax.grid(axis="y", color=GRID, lw=1.1)
    ax.set_axisbelow(True)
    ax.tick_params(length=0, labelsize=15, pad=7)
    y0, y1 = 0., 1.12 * ar.max()
    tt = np.linspace(0, 1, 1000)
    yy = np.interp(tt, ts, ar)
    ax.imshow(CMAP(tt)[None], extent=(0, 1, y0, y1), aspect="auto", alpha=.34,
              clip_path=None).set_clip_path(ax.fill_between(tt, 0, yy, color="none")
                                            .get_paths()[0], ax.transData)
    ax.fill_between(tt, yy, mean, where=yy <= mean, color=LIME, alpha=.34, lw=0)
    pts = np.stack([tt, yy], 1)
    for w, al in ((13, .10), (8, .18), (4, 1.)):
        ax.add_collection(LineCollection(np.stack([pts[:-1], pts[1:]], 1), lw=w, alpha=al,
                                         colors=CMAP(.18 + .82 * tt[:-1]),
                                         capstyle="round" if al == 1 else "butt"))
    ax.axhline(mean, color=INK, lw=2.2, ls=(0, (5, 3)))
    ax.plot(best, low, "o", ms=14, mfc=CYAN, mec=BG, mew=2.5, zorder=6)
    ax.set_xlim(0, 1)
    ax.set_ylim(y0, y1)
    ax.set_xticks([0, .25, .5, .75, 1], ["0", "0.25", "0.5", "0.75", "1"])
    ax.set_yticks(np.arange(0, y1, .5))
    ax.set_xlabel("height  $t$  of the slice  { $f$ = $t$ }", size=16, labelpad=8)
    fig.text(.665, .80, "Area of each slice, in units of 16π$M$²", size=18, weight="semibold",
             va="center")
    ax.text(.99, mean + .035 * y1, f"mean over $t$ = {mean:.3f}", size=17, weight="bold",
            ha="right", path_effects=halo)
    ax.annotate(f"smallest: {low:.3f}", (best, low), (best, low + .085 * y1), size=17,
                weight="bold", color=CYAN, ha="center", va="center", path_effects=halo)
    cuts = [k for k in range(1, 81) if comp[k] != comp[k - 1]]
    edge = [0.] + [split(ts[k - 1], ts[k], comp[k - 1]) for k in cuts] + [1.]
    print("pieces split at t =", edge[1:-1])
    runs = [int(comp[0])] + [int(comp[k]) for k in cuts]
    for e in edge[1:-1]:
        ax.plot([e, e], [0, .17 * y1], color=INK2, lw=1.4)
    for l, r, k in zip(edge, edge[1:], runs):
        ax.text((l + r) / 2, (.07 if r - l > .1 else .205) * y1,
                f"{k} piece" + "s" * (k > 1), size=14.5, ha="center",
                va="center", path_effects=halo)

    y = .185
    for x, big, small, c in ((.665, "least area  $A$", "around the holes", INK),
                             (.814, f"{low:.3f}", "smallest slice", CYAN),
                             (.917, f"{mean:.3f}", "mean slice", INK)):
        fig.text(x, y, big, size=21, weight="bold", color=c, va="center")
        fig.text(x, y - .043, small, size=14.5, color=INK2, va="center")
    for x in (.796, .897):
        fig.text(x, y, "≤", size=23, color=LIME, va="center", ha="center", weight="bold")
    fig.text(.035, .043, "Theorem (Lean, Coarea.lean):  A ≤ ∫ψ⁴|∇f|  for every admissible  f.  "
             "Landscape:  f  on the plane through the holes; slices: full "
             "surfaces in space.\n"
             "Numerical:  the areas.  Time-symmetric data  ψ = 1 + u,  u = Σ aᵢ/|x − cᵢ|;  "
             f"f = log(u/{LO:g}) / log({HI / LO:g})  cut off to [0, 1].  "
             "This  f  is not optimal, so its mean may exceed 1.",
             size=13.5, color=INK2, va="center", linespacing=1.5)
    fig.savefig(path, dpi=dpi, facecolor=BG)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH")
    o = ap.parse_args()
    draw(o.preview or os.path.join(ROOT, "docs", "figures", "coarea_levels.png"),
         120 if o.preview else 480)
