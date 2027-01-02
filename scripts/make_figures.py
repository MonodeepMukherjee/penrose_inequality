"""8K figures (7680 x 4320) for the README, written to docs/figures/.

    python3 scripts/make_figures.py <name> [--preview]

With --preview: 1920 x 1080, written to the system's temporary directory instead.
Units: M is the ADM mass. Areas of surfaces are upper bounds on the least enclosing area,
found numerically in a stated class of surfaces. The figures illustrate; they prove nothing.
"""
import argparse
import json
import logging
import os
import tempfile
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import brentq, minimize, minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, LogNorm, TwoSlopeNorm, to_rgb
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "docs", "figures")
DPI = 480                                        # 16 x 9 in, so 7680 x 4320; 120 in preview
BG, INK, INK2, GRID, AXIS = "#191919", "#efefef", "#b4b4b4", "#303030", "#474747"
BLUE, ORANGE, AQUA, YELLOW = "#338ced", "#e76624", "#00a888", "#d28e05"
RAMP = ["#191919", "#0e3d7e", "#1757ac", "#2370cd", "#519ced", "#9dc8f7", "#cce3fd"]
SEQ = LinearSegmentedColormap.from_list("seq", RAMP, N=4096)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 15, "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "mathtext.cal": "Inter:italic",
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
    "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": AXIS, "axes.linewidth": 1.2, "axes.grid": True, "grid.color": GRID,
    "grid.linewidth": 1.1, "axes.axisbelow": True, "axes.spines.top": False,
    "axes.spines.right": False, "xtick.major.size": 0, "ytick.major.size": 0,
    "xtick.major.pad": 8, "ytick.major.pad": 8, "lines.linewidth": 2.8,
    "lines.solid_capstyle": "round", "lines.solid_joinstyle": "round",
    "legend.frameon": False, "axes.labelsize": 16, "axes.labelpad": 10})
for _n in ("font_manager", "mathtext", "_mathtext"):   # two harmless messages
    logging.getLogger("matplotlib." + _n).addFilter(
        lambda r: not any(t in r.getMessage() for t in ("semibold", "radicalbig")))
REF = dict(color=INK2, lw=1.8, ls=(0, (6, 4)))   # reference lines


def figure(title, sub, foot):
    f = plt.figure(figsize=(16, 9))
    f.text(.04, .945, title, size=27, weight="semibold", va="center")
    f.text(.04, .888, sub, size=16.5, color=INK2, va="center")
    f.text(.04, .022, foot, size=14, color=INK2, va="bottom", linespacing=1.22)
    return f


def save(f, name):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, name + ".png") if DPI == 480 else \
        os.path.join(tempfile.gettempdir(), name + "_preview.png")
    f.savefig(path, dpi=DPI)
    plt.close(f)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True, dpi=(DPI, DPI))
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


# ---------------------------------------------------------------- two-hole minimal surfaces
# Same method as brill_lindquist_search.py: r = exp(sum c_l P_l), exact gradient, BFGS, and a
# check on a fine grid. Equal masses, alpha = 1/2 each, so M = 2 and 16 pi M^2 <-> 4.
NL = 17
SIGN = (-1.0)**np.arange(NL)
E0 = np.eye(NL)[0]


def grid(n):
    x, w = L.leggauss(n)
    I = np.eye(NL)
    P = np.array([L.legval(x, I[l]) for l in range(NL)])
    dP = np.array([L.legval(x, L.legder(I[l])) if l else 0 * x for l in range(NL)])
    return x, w, P, dP


COARSE, FINE = grid(160), grid(1500)


def area(c, z0, d, G=COARSE):
    """Area / (16 pi) and gradient for the surface about (0, 0, z0); punctures at +-d/2."""
    x, w, P, dP = G
    W, D = np.clip(c @ P, -12, 5), c @ dP
    r = np.exp(W)
    psi, dpsi = 1.0, 0.0
    for zi in (-d / 2, d / 2):
        b = zi - z0
        q = r * r - 2 * r * b * x + b * b
        psi = psi + .5 / np.sqrt(q)
        dpsi = dpsi - .5 * (r - b * x) / q**1.5
    s = np.sqrt(1 + (1 - x * x) * D * D)
    f = psi**4 * r * r * s
    g = (4 * psi**3 * dpsi * r + 2 * psi**4) * r * r * s
    gd = psi**4 * r * r * (1 - x * x) * D / s
    return np.sum(w * f) / 8, (P @ (w * g) + dP @ (w * gd)) / 8


def critical(z0, r0, d):
    """(ratio A/16 pi M^2, coefficients) of an optimised surface, or None if not converged."""
    s = minimize(area, E0 * np.log(r0), args=(z0, d), jac=True, method="BFGS",
                 options=dict(gtol=1e-9))
    A = area(s.x, z0, d, FINE)[0]
    if abs(A - s.fun) > 1e-7 * A or abs(s.jac).max() > 2e-6:
        return None
    return A / 4, s.x


def common(d):
    s = critical(0, 1 + d / 2, d)
    return s if s and np.exp(s[1].sum()) > d / 2 * 1.02 else None


def separate(d):
    s = critical(d / 2, .5 * d / (d + .5), d)
    return (2 * s[0], s[1]) if s and np.exp(s[1] @ SIGN) < d / 2 else None


def spheres(d, r):
    return 2 * area(E0 * np.log(r), d / 2, d, FINE)[0] / 4


def merging_holes():
    f = figure("Bring two black holes together and the least-area surface becomes one",
               "Equal-mass Brill–Lindquist holes.  Colour: conformal factor ψ in a plane through "
               "both punctures.  Same scale in every panel.",
               "Numerics, not a proof: surfaces minimise area among axisymmetric star-shaped ones, "
               "so each A is an upper bound for the least enclosing area.\n"
               "d is the coordinate distance; areas use the physical metric ψ⁴δ. Thin lines: "
               "ψ = 1.5, 2, 3, 5.")
    norm = LogNorm(1.3, 9)
    w, h, X, Z = .2, .2 * 16 / 9 * 1.65, .88, .88 * 1.65
    th = np.linspace(0, np.pi, 1500)
    for k, q in enumerate((2, .9, .6, .3)):
        d = 2 * q
        ax = f.add_axes([.04 + k * (w + .0125), .21, w, h])
        n = int(w * 16 * DPI)
        x, z = np.linspace(-X, X, n) * 2, np.linspace(-Z, Z, int(n * 1.65)) * 2

        def field(x, z):
            return 1 + sum(.5 / np.sqrt(x**2 + (z - s * d / 2)**2 + 1e-9) for s in (-1, 1))
        im = ax.imshow(field(*np.meshgrid(x, z)), extent=[-X, X, -Z, Z], origin="lower",
                       norm=norm, cmap=SEQ, interpolation="bilinear", interpolation_stage="rgba")
        xc, zc = np.linspace(-X, X, 500), np.linspace(-Z, Z, 825)
        ax.contour(xc, zc, field(*np.meshgrid(2 * xc, 2 * zc)), [1.5, 2, 3, 5], colors="w",
                   linewidths=.8, alpha=.3)
        cand = {"two surfaces": (separate(d), (-1, 1)), "one surface": (common(d), (0,))}
        cand = {n: v for n, v in cand.items() if v[0]}
        best = min(cand, key=lambda n: cand[n][0][0])
        for name, ((A, c), cs) in cand.items():
            r = np.exp(L.legval(np.cos(th), c))
            for s in cs:
                up = 1 if s >= 0 else -1         # lower surface is the mirror image
                px = np.r_[r * np.sin(th), -(r * np.sin(th))[::-1]] / 2
                pz = up * np.r_[r * np.cos(th), (r * np.cos(th))[::-1]] / 2 + s * q / 2
                if name == best:
                    ax.plot(px, pz, color=BG, lw=6.5)
                    ax.plot(px, pz, color=ORANGE, lw=4)
                else:
                    ax.plot(px, pz, color="w", lw=1.9, ls=(0, (4, 3)))
        ax.plot([0, 0], [-q / 2, q / 2], "o", color=BG, ms=6, mec="w", mew=1.2)
        ax.set(xlim=(-X, X), ylim=(-Z, Z), xticks=[], yticks=[])
        ax.grid(False)
        ax.spines[:].set_visible(False)
        ax.set_title(f"d = {q:g} M", size=20, weight="semibold", loc="left", pad=9)
        ax.text(1, 1.014, best, size=15.5, color=INK2, ha="right", va="bottom",
                transform=ax.transAxes)
        A = cand[best][0][0]
        ax.text(0, -.028, f"A / 16πM² = {A:.4f}", size=17, weight="semibold", va="top",
                transform=ax.transAxes)
        other = [n for n in cand if n != best]
        note = f"dashed: {other[0]}, {cand[other[0]][0][0]:.4f}" if other else \
            "no common minimal surface found"
        ax.text(0, -.09, note, size=14, color=INK2, va="top", transform=ax.transAxes)
        print(q, {n: v[0][0] for n, v in cand.items()})
    ca = f.add_axes([.915, .21, .014, h])
    cb = f.colorbar(im, cax=ca, extend="both", ticks=[1.5, 2, 3, 5, 8])
    cb.ax.set_yticklabels(["1.5", "2", "3", "5", "8"])
    cb.ax.minorticks_off()
    cb.outline.set_visible(False)
    ca.set_title("ψ", size=18, pad=14)
    ca.grid(False)
    f.add_artist(plt.Line2D([.915, .94], [.172, .172], color=ORANGE, lw=4))
    f.text(.915, .135, "least area\nfound", size=14, color=INK2, va="center")
    save(f, "merging_holes")


# ---------------------------------------------------------------- embedding of Schwarzschild
def isometric_embedding():
    """Ray-traced surface R = 2 + z^2/8 (M = 1): the equatorial plane of Schwarzschild."""
    Rm = 9.0
    Z = np.sqrt(8 * (Rm - 2))
    H, V = int(7680 * DPI / 480), int(4320 * DPI / 480)
    el, dist, fov = np.radians(19), 46.0, .246  # elevation, camera distance, half-height
    fw = -np.array([0, -np.cos(el), np.sin(el)])
    rt, up = np.array([1.0, 0, 0]), np.array([0, np.sin(el), np.cos(el)])
    cam, cx, cy = -fw * dist, .36, .05           # optical centre shifted right
    ramp = np.array([to_rgb(c) for c in RAMP[1:]])
    pos = np.linspace(0, 1, len(ramp))

    def unit(v):
        return np.array(v) / np.linalg.norm(v)
    key = unit(-.75 * rt + .75 * up - .55 * fw)
    fill = unit(.55 * rt - .55 * up - .7 * fw)

    def trace(rows):
        sx = ((np.arange(H) + .5) / H * 2 - 1 - cx) * fov * H / V
        sy = (1 - (rows + .5) / V * 2 - cy) * fov
        sx, sy = (a.ravel().astype("f4") for a in np.meshgrid(sx, sy))
        D = [fw[i] + sx * rt[i] + sy * up[i] for i in range(3)]
        n = np.sqrt(D[0]**2 + D[1]**2 + D[2]**2)
        D = [(a / n).astype("f4") for a in D]
        img = np.tile(np.array(to_rgb(BG), "f4"), (len(sx), 1))
        # segment of the ray inside the bounding cylinder R <= Rm, |z| <= Z
        a, b = D[0]**2 + D[1]**2, cam[1] * D[1]
        disc = b * b - a * (cam[1]**2 - Rm**2)
        ok = disc > 0
        sq = np.sqrt(np.where(ok, disc, 0))
        za, zb = (Z - cam[2]) / D[2], (-Z - cam[2]) / D[2]
        t0 = np.maximum((-b - sq) / a, np.minimum(za, zb))
        t1 = np.minimum((-b + sq) / a, np.maximum(za, zb))
        idx = np.flatnonzero(ok & (t1 > t0))
        if not len(idx):
            return img
        t0, t1 = t0[idx].astype("f4"), t1[idx].astype("f4")
        d0, d1, d2 = (v[idx] for v in D)
        # rho^2(t) and z(t) are exact polynomials in t; march, then bisect
        A, B, C = d0**2 + d1**2, 2 * np.float32(cam[1]) * d1, np.float32(cam[1]**2)

        def g(t):
            z = np.float32(cam[2]) + t * d2
            return np.sqrt(np.maximum(C + t * (B + t * A), 0)) - (2 + z * z / 8)
        N = 96
        dt, lo, hi = (t1 - t0) / N, t0.copy(), np.full_like(t0, np.nan)
        prev = g(t0 + 1e-3 * dt) > 0
        before = prev.copy()                     # sign on the near side of the hit
        for i in range(1, N + 1):
            t = t0 + i * dt
            cur = g(t) > 0
            new = (cur != prev) & np.isnan(hi)
            hi[new], lo[new], before[new] = t[new], (t - dt)[new], prev[new]
            prev = cur
        hit = np.flatnonzero(~np.isnan(hi))
        idx, lo, hi, d0, d1, d2, A, B = (v[hit] for v in (idx, lo, hi, d0, d1, d2, A, B))
        s = before[hit]
        for _ in range(16):
            m = (lo + hi) / 2
            same = (g(m) > 0) == s
            lo, hi = np.where(same, m, lo), np.where(same, hi, m)
        t = (lo + hi) / 2
        x, y, z = t * d0, cam[1] + t * d1, cam[2] + t * d2
        R = 2 + z * z / 8
        # shading
        nr = np.stack([x / R, y / R, -z / 4], 1) / np.sqrt(1 + z * z / 16)[:, None]
        view = -np.stack([d0, d1, d2], 1)
        nr *= np.sign((nr * view).sum(1))[:, None]
        v = np.log(R / 2) / np.log(Rm / 2)       # |K| = 1/R^3, log scale
        col = np.stack([np.interp(1 - v, pos, ramp[:, i]) for i in range(3)], 1)
        line = np.minimum(abs(R[:, None] - np.arange(3, Rm)).min(1)
                          * np.sqrt(1 + 16 / (z * z + 1e-6)),
                          R * abs((np.arctan2(y, x) / (np.pi / 18) + .5) % 1 - .5) * np.pi / 18)
        col = col + (.42 * np.clip((.026 - line) / .008, 0, 1))[:, None] * (1 - col) * .75
        nv = np.clip((nr * view).sum(1), 0, 1)
        dif = .30 + .66 * np.clip(nr @ key, 0, 1) + .42 * np.clip(nr @ fill, 0, 1)
        hv = view + key
        hv /= np.linalg.norm(hv, axis=1)[:, None]
        spec = .2 * np.clip((nr * hv).sum(1), 0, 1)**48
        col = col * dif[:, None] + spec[:, None] + (.16 * (1 - nv)**3)[:, None]
        ring = np.clip((.085 - abs(z)) / .01, 0, 1)[:, None]
        glow = .55 * np.exp(-(z / .38)**2)[:, None]
        org = np.array(to_rgb(ORANGE))
        col = col * (1 - glow) + org * glow * (.5 + .5 * dif[:, None])
        col = col * (1 - ring) + np.array([1, .62, .36]) * ring
        rim = np.clip((.05 - (Z - abs(z))) / .01, 0, 1)[:, None]
        col = col * (1 - .6 * rim) + .6 * rim * np.array(to_rgb("#cce3fd"))
        img[idx] = np.clip(col, 0, 1)
        return img

    chunks = np.array_split(np.arange(V), max(8, V // 60))
    with ThreadPoolExecutor(2) as ex:
        img = np.concatenate([(a * 255 + .5).astype("u1") for a in ex.map(trace, chunks)])
    img = img.reshape(V, H, 3)

    def proj(p):
        v = np.array(p) - cam
        s = v @ fw
        return ((v @ rt / s / (fov * H / V) + cx + 1) / 2, (v @ up / s / fov + cy + 1) / 2)
    f = plt.figure(figsize=(16, 9))
    ax = f.add_axes([0, 0, 1, 1])
    ax.imshow(img, extent=[0, 1, 0, 1], aspect="auto", interpolation="none")
    ax.axis("off")
    ax.set(xlim=(0, 1), ylim=(0, 1))
    f.text(.04, .915, "The shape of space\naround one black hole", size=27,
           weight="semibold", va="center", linespacing=1.05)
    f.text(.04, .815, "Equatorial plane of a Schwarzschild slice,\n"
           "embedded in flat space, lengths preserved", size=16.5, color=INK2, va="center",
           linespacing=1.2)
    rows = [("Height", "z² = 8M(R − 2M), the height that makes\n"
             "lengths on the surface the true ones.\n"
             "It is not a direction in physical space."),
            ("Radius", "R is the areal radius: a sphere at R has\n"
             "area 4πR². White circles: R = 3M, 4M, …, 9M."),
            ("Throat", "The ring is the equator of the horizon,\n"
             "R = 2M, whose area is exactly 16πM²:\n"
             "equality in the Penrose inequality.")]
    y = .72
    for h, t in rows:
        f.text(.04, y, h, size=17, weight="semibold", va="top")
        f.text(.04, y - .037, t, size=14.5, color=INK2, va="top", linespacing=1.2)
        y -= .072 + .032 * (t.count("\n") + 1)
    ca = f.add_axes([.04, .15, .22, .02])
    v = np.linspace(np.log10(1 / Rm**3), np.log10(1 / 8), 1024)[None]
    ca.imshow(v, extent=[v.min(), v.max(), 0, 1], aspect="auto",
              cmap=LinearSegmentedColormap.from_list("k", RAMP[1:], N=4096))
    ca.set(yticks=[], xticks=np.log10([.002, .01, .05, .125]))
    ca.set_xticklabels(["0.002", "0.01", "0.05", "0.125"], size=14)
    ca.spines[:].set_visible(False)
    ca.grid(False)
    f.text(.04, .187, "Colour: |Gaussian curvature| = M/R³, in units 1/M²", size=14.5,
           color=INK2, va="bottom")
    f.text(.04, .052, "Exact geometry (shading added), cut off at R = 9M.\nBoth sides of the "
           "throat are asymptotically flat.", size=14, color=INK2, va="center",
           linespacing=1.3)
    px, py = proj([2, 0, 0])
    ax.annotate("throat, R = 2M", (px + .004, py), (px + .09, py), size=16, color=INK,
                va="center", arrowprops=dict(arrowstyle="-", color=INK2, lw=1.5, shrinkA=6,
                                             shrinkB=2))
    save(f, "isometric_embedding")


# ---------------------------------------------------------------- separation thresholds
def separation_thresholds():
    f = figure("Smaller spheres prove the sharp bound at less than half the separation",
               "Two equal Brill–Lindquist holes: area of enclosing surfaces, in units of 16πM², "
               "against coordinate distance d.",
               "Curves: numerics for equal masses. Least area: smallest found among "
               "axisymmetric star-shaped surfaces.\nLean theorems: K = 0, any number of holes, any "
               "positive masses, every pairwise distance at least the value shown.\nOn paper only: "
               "that such spheres bound the least enclosing area. Bray's theorem (2001), not "
               "formalised here, covers every distance.")
    r_new = .5 / (1 + .5 / np.sqrt(1.75))

    def opt(q):
        return minimize_scalar(lambda r: spheres(2 * q, r), bounds=(.05, min(.95, q)),
                               method="bounded", options=dict(xatol=1e-10)).fun
    sw = brentq(lambda q: common(2 * q)[0] - separate(2 * q)[0], .56, .66, xtol=1e-7)
    qc, qs = np.linspace(.03, sw, 50), np.r_[np.linspace(sw, .8, 30), np.linspace(.82, 2.5, 60)]
    least = np.r_[[common(2 * q)[0] for q in qc], [separate(2 * q)[0] for q in qs]]
    ql = np.r_[qc, qs]
    print("switch", sw, "A", common(2 * sw)[0])
    Q = np.linspace(.3, 2.5, 200)
    old = [(q, spheres(2 * q, .5)) for q in Q if q > .5]
    new = [(q, spheres(2 * q, r_new)) for q in Q if q > r_new]
    op = [(q, opt(q)) for q in Q]
    curves = [("least area found", np.c_[ql, least], BLUE),
              ("previous spheres, rᵢ = αᵢ", np.array(old), ORANGE),
              ("new spheres, rᵢ = αᵢ/(1+hᵢ)", np.array(new), AQUA),
              ("best centred spheres", np.array(op), YELLOW)]
    ax = f.add_axes([.07, .235, .52, .6])
    bx = f.add_axes([.67, .235, .3, .545])
    for a in (ax, bx):
        for v in (1 / 2**.5, 1.5):
            a.axvline(v, **REF)
    ax.axhline(1, **REF)
    for n, c, col in curves[::-1]:
        ax.plot(*c.T, color=col, label=n, lw=4 if col == BLUE else 2.8)
    ax.plot([sw], [common(2 * sw)[0]], "o", ms=11, color=BLUE, mec=BG, mew=2.2)
    ax.annotate(f"one surface ↔ two\nat d ≈ {sw:.2f} M", (sw, common(2 * sw)[0]), (.06, .885),
                size=14.5, color=INK2, va="center", linespacing=1.35,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=1.3, shrinkB=7))
    ax.text(2.5, 1.008, "Penrose bound: A = 16πM²", size=14.5, color=INK2, ha="right",
            va="bottom")
    ax.text(1 / 2**.5 + .025, 1.145, "new Lean theorem:\nd ≥ M/$\\sqrt{2}$ ≈ 0.707 M", size=14.5,
            va="center", linespacing=1.4)
    ax.text(1.525, 1.145, "previous Lean theorem:\nd ≥ 1.5 M", size=14.5, va="center",
            linespacing=1.4)
    ax.set(xlim=(0, 2.5), ylim=(.58, 1.2), xlabel="distance d / M", ylabel="area / 16πM²",
           xticks=np.arange(0, 2.6, .5))
    cross = brentq(lambda q: spheres(2 * q, .5) - spheres(2 * q, r_new), 1, 2)
    print("previous radii better beyond", cross)
    for n, c, col in curves[:0:-1]:
        base = np.array([separate(2 * q)[0] for q in c[:, 0][c[:, 0] >= sw]])
        c = c[c[:, 0] >= sw]
        bx.plot(c[:, 0], 100 * (c[:, 1] - base), color=col)
    bx.set(xlim=(.5, 2.5), ylim=(0, 6), xlabel="distance d / M", xticks=[.5, 1, 1.5, 2, 2.5])
    bx.set_yticks(range(0, 7, 2), ["0", "2%", "4%", "6%"])
    bx.set_title("Excess over the least area, % of 16πM²", size=15.5, loc="left", pad=12)
    y = 100 * (spheres(2 * cross, .5) - separate(2 * cross)[0])
    bx.annotate(f"beyond d ≈ {cross:.2f} M\nthe previous radii\nare better", (cross, y),
                (1.58, 3.05),
                size=14.5, color=INK2, va="center", linespacing=1.3,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=1.3, shrinkB=5, relpos=(.1, 0)))
    h, l = ax.get_legend_handles_labels()
    ax.legend(h[::-1], l[::-1], loc="upper right", bbox_to_anchor=(1.01, .63), fontsize=14.5,
              handlelength=1.6)
    save(f, "separation_thresholds")


# ---------------------------------------------------------------- constant at any distance
def any_distance_constant():
    T = json.load(open(os.path.join(ROOT, "benchmarks", "test_function_lp.json")))
    u, G = np.array(T["G_lp"]["u"]), np.array(T["G_lp"]["G"])
    lp, fine = (T["lp_convergence"][-1][k] for k in ("c", "rechecked_c"))   # two grids
    c0, c1 = np.sqrt(243 / 128), np.sqrt(18 / (128 * np.log(2) - 75))
    f = figure("A better test function brings the any-distance constant from 1.378 to 1.1453",
               "Brill–Lindquist holes with positive masses, any number, no separation condition:  "
               r"$\sqrt{A/16\pi}$ ≤ c M.",
               "Estimated limit: a linear program on a grid, not a rigorous bound; it covers only "
               "arguments that test ψ alone and bound |∇ψ| term by term.\nOn paper only: that the "
               "least enclosing area has A ≤ ∫ψ⁴|∇f| for test functions f (coarea formula), as "
               "both Lean theorems assume.\nBray's theorem (K = 0) is a published proof, not "
               "formalised here.")
    ax = f.add_axes([.245, .235, .30, .58])
    rows = [("Previous Lean theorem", r"c = $\sqrt{243/128}$", c0, ORANGE, f"{c0:.3f}"),
            ("New Lean theorem", r"c = $\sqrt{18/(128\,\ln 2-75)}$", c1, AQUA, f"{c1:.4f}"),
            ("Estimated limit of the method", "numerical estimate", lp, YELLOW,
             f"≈ {lp:.3f}–{fine:.3f}"),
            ("Sharp constant", "Bray 2001", 1, BLUE, "1")]
    ax.axvline(1, **REF)
    for y, (n, t, c, col, lab) in zip((3, 2, 1, 0), rows):
        ax.plot([1, c], [y, y], color=col, lw=2.8)
        ax.plot(c, y, "o", ms=15, color=col, mec=BG, mew=2.2, zorder=4)
        ax.text(c + .016, y, lab, size=17, weight="semibold", va="center")
        yy = .235 + .58 * (y + .6) / 4.2
        f.text(.04, yy + .016, n, size=15.5, weight="semibold", va="center")
        f.text(.04, yy - .022, t, size=14.5,
               color=INK2, va="center")
    ax.set(xlim=(.98, 1.46), ylim=(-.6, 3.6), yticks=[], xticks=[1, 1.1, 1.2, 1.3, 1.4],
           xlabel="constant c (smaller is better)")
    ax.spines["left"].set_visible(False)
    bx = f.add_axes([.625, .235, .345, .51])
    v = np.geomspace(.2, 20, 4000)
    a = 1 / 3
    N1 = 1 / (3 * (1 + a)**3) - a * a * (1 / a - 4 * np.log((1 + a) / a) + 3 / (1 + a)
                                         + 1 / (1 + a)**2 + 1 / (3 * (1 + a)**3))
    assert np.allclose(np.maximum(0, 1 - a * a / u**2) / N1, T["G_closed"]["G"])
    i = u <= 20
    bx.plot(u[i], G[i], color=YELLOW)
    bx.plot([.2, .5, .5, 20], [0, 0, 81 / 8, 81 / 8], color=ORANGE)
    bx.plot(v, np.where(v > a, 1 - a * a / v**2, 0) / N1, color=AQUA)
    bx.set(xscale="log", xlim=(.2, 20), ylim=(-.2, 14), xlabel="u = ψ − 1  (log scale)",
           yticks=[0, 4, 8, 12])
    bx.set_xticks([.2, .5, 1, 2, 5, 10, 20], ["0.2", "0.5", "1", "2", "5", "10", "20"])
    bx.minorticks_off()
    bx.set_title("Weight G(u) = (1+u)⁴F′(u) of the test function F(u)\n"
                 "scaled so that F rises from 0 to 1", size=15.5, loc="left", pad=12,
                 linespacing=1.4)
    for y, (t, c) in enumerate((("best, numerical estimate", YELLOW),
                                ("new: ∝ 1 − 1/(9u²), u > 1/3", AQUA),
                                ("previous: constant, u > 1/2", ORANGE))):
        bx.plot([.95, 1.17], [1.2 + 1.35 * y] * 2, color=c)
        bx.text(1.3, 1.2 + 1.35 * y, t, size=14.5, va="center")
    save(f, "any_distance_constant")


# ---------------------------------------------------------------- spin
def spin():
    R = json.load(open(os.path.join(ROOT, "benchmarks", "bowen_york_spin.json")))
    x = [r["J_over_M2"] for r in R]
    f = figure("Spinning Bowen–York holes stay below the bound, even with a spin term added",
               "One Bowen–York hole (K ≠ 0), 11 spins.  A: area of the minimal-surface throat, "
               "M: ADM mass, J: angular momentum.",
               "Numerics for one family of initial data, not a proof. Dots are computed; the lines "
               f"only join them. The largest spin computed is J/M² = {max(x):.3f}.\nA bounds the "
               "least enclosing area from above. The version with the spin term is a separate, "
               "stronger statement.")
    ax = f.add_axes([.075, .205, .66, .63])
    ax.axhline(1, **REF)
    for k, c in (("ratio_with_spin", ORANGE), ("ratio", BLUE)):
        ax.plot(x, [r[k] for r in R], "-o", color=c, ms=10, mec=BG, mew=2, clip_on=False, zorder=3)
    ax.text(1, 1.008, "bound = 1", size=15, color=INK2, va="bottom", ha="right")
    ax.set(xlim=(0, 1), ylim=(.5, 1.05), xlabel="spin J / M²", ylabel="fraction of M²",
           yticks=np.arange(.5, 1.01, .1))
    for k, c, h, t in (("ratio_with_spin", ORANGE, "Area and spin",
                        "(A/16π + 4πJ²/A) / M²\n= 1 at every spin for Kerr"),
                       ("ratio", BLUE, "Area alone", "A / 16πM²\nthe Penrose inequality says ≤ 1")):
        y = .205 + .63 * (R[-1][k] - .5) / .55
        f.add_artist(plt.Line2D([.752, .772], [y, y], color=c, lw=3.5))
        f.text(.782, y, h, size=17, weight="semibold", va="center")
        f.text(.782, y - .028, t, size=14.5, color=INK2, va="top", linespacing=1.45)
        f.text(.782, y + .024, f"{R[-1][k]:.3f} at J/M² = {x[-1]:.3f}", size=14.5, color=INK2,
               va="bottom")
    save(f, "spin")


# ---------------------------------------------------------------- second variation
def second_variation():
    f = figure("Near one black hole, the best surface is neither a sphere nor a level set of ψ",
               "Perturb ψ = 1 + S/r by εY(S/r)^(ℓ+1) and the sphere to r = S·exp(ηY), with Y a "
               "degree-ℓ harmonic of mean square 1.",
               "Area/(4πS²) = 16 + q + higher order, q = 8(ℓ²+ℓ+1)η² − 16(2ℓ+1)ηε + 24ε²: derived "
               "on paper and checked numerically; only its algebra is in Lean.\nFor ℓ ≥ 2 the "
               "optimum lies strictly between the round sphere (η = 0) and the level set "
               "ψ = 2 (η = ε).")
    cols = {1: "#1b64be", 2: "#338ced", 3: "#84b9f3", 5: "#cce3fd"}
    ax = f.add_axes([.075, .185, .5, .63])
    t = np.linspace(-.1, 1.4, 800)
    ax.axhline(0, color=AXIS, lw=1.6)
    for v in (0, 1):
        ax.axvline(v, **REF)
    for l, c in cols.items():
        N = l * l + l + 1

        def q(t):
            return 8 * N * t * t - 16 * (2 * l + 1) * t + 24
        ax.plot(t, q(t), color=c)
        ax.plot((2 * l + 1) / N, q((2 * l + 1) / N), "o", ms=13, color=ORANGE, mec=BG, mew=2.2,
                zorder=5)
    for l, x, y in ((1, 1.335, 5.8), (2, 1.29, 20.5), (3, 1.095, 30), (5, .83, 30)):
        ax.text(x, y, f"ℓ = {l}", size=15.5, ha="center", va="center",
                bbox=dict(fc=BG, ec="none", pad=2))
    ax.text(0, 38.7, "round sphere", size=14.5, color=INK2, ha="center")
    ax.text(1, 38.7, "level set ψ = 2", size=14.5, color=INK2, ha="center")
    ax.plot([], [], "o", ms=12, color=ORANGE, label="optimum η/ε = (2ℓ+1)/(ℓ²+ℓ+1)")
    ax.legend(loc="lower left", bbox_to_anchor=(.08, -.01), fontsize=14.5, handletextpad=.3)
    ax.set(xlim=(-.1, 1.4), ylim=(-12, 38), xlabel="surface deformation η / ε",
           ylabel="area change q / ε²", yticks=range(-10, 31, 10))
    bx = f.add_axes([.66, .185, .31, .555])
    l = np.arange(1, 13)
    m = -8 * (l - 1) * (l + 2) / (l * l + l + 1)
    bx.axhline(-8, **REF)
    bx.axhline(0, color=AXIS, lw=1.6)
    bx.vlines(l, m, 0, color=ORANGE, lw=2.8)
    bx.plot(l, m, "o", ms=12, color=ORANGE, mec=BG, mew=2)
    bx.text(12.5, -8.15, "limit −8", size=14.5, color=INK2, ha="right", va="top")
    bx.text(1.3, .15, "ℓ = 1: a translation, no gain", size=14.5, color=INK2, va="bottom")
    bx.set(xlim=(.4, 12.6), ylim=(-9, 1), xlabel="degree ℓ", xticks=[1, 2, 3, 4, 6, 8, 10, 12],
           yticks=[-8, -6, -4, -2, 0])
    bx.set_title("Area change at the optimum, q / ε²\n= −8(ℓ−1)(ℓ+2)/(ℓ²+ℓ+1)", size=15.5,
                 loc="left", pad=12, linespacing=1.4)
    save(f, "second_variation")


# ---------------------------------------------------------------- non-spherical surfaces
def optimal_enclosing_surfaces():
    T = json.load(open(os.path.join(ROOT, "benchmarks", "optimal_surfaces.json")))
    f = figure("Deformed surfaces stay below the Penrose bound where round spheres do not",
               "Two Brill–Lindquist holes. Top: cross-sections through both holes. Bottom: area "
               "of the best surface of each kind, in units of 16πM².",
               "Numerics: each curve is the area of an explicit enclosing surface, so an upper "
               "bound on the least enclosing area, not a proof.  M = 2(α₁ + α₂). Dots mark the "
               "holes.\nA curve stops where no surface of its kind was found or its area failed "
               "the grid check. Lean theorem: K = 0, any number of holes, all distances at least "
               "0.61 M.")
    P = np.linspace(-1, 1, 2401)
    V = L.legvander(P, 20)

    def draw(ax, z0, r, col, lw=2.8, ls="-", zo=3):
        s = np.sqrt(1 - P * P)
        z, y = (z0 + r * P) / 2, r * s / 2                                    # units of M
        ax.plot(np.r_[z, z[::-1]], np.r_[y, -y[::-1]], color=col, lw=lw, ls=ls, zorder=zo)
    picks = [(.5, .45), (.5, .58), (.2, .45), (.2, .58)]
    for k, (q, d) in enumerate(picks):
        t = next(t for t in T["shapes"] if t["q"] == q and t["d_over_M"] == d)
        h, a, z = t["shapes"], np.array([q, 1 - q]), np.array([0, 2 * d])
        mid = (a @ z) / 2
        ax = f.add_axes([.04 + .235 * k, .515, .22, .29])
        draw(ax, h["sphere"][0], np.full_like(P, h["sphere"][1]), ORANGE)
        e2 = np.exp(2 * h["cassini"][1])
        b4 = (e2 * (1 + np.exp(h["cassini"][2])))**2
        draw(ax, h["cassini"][0], np.sqrt(e2 * (2 * P * P - 1) + np.sqrt(
            b4 - 4 * e2 * e2 * P * P * (1 - P * P))), YELLOW)
        zc, c = h["common"]
        draw(ax, zc, np.exp(V @ c), BLUE, 2.8, (0, (4, 2.5)), 5)
        for i in (0, 1):
            draw(ax, z[i], np.exp(V @ h["separate"][i]), AQUA)
        yy, xx = np.mgrid[-.72:.72:500j, mid - .9:mid + .9:600j]
        u = sum(ai / np.hypot(2 * xx - zi, 2 * yy) for ai, zi in zip(a, z))
        ax.contour(xx, yy, u, [h["level"]], colors=[INK2], linewidths=2)
        ax.scatter(z / 2, [0, 0], s=70 * np.sqrt(a / .5), color=INK, zorder=6)
        ax.set(xlim=(mid - .84, mid + .84), ylim=(-.66, .66), aspect="equal", xticks=[],
               yticks=[])
        ax.grid(False)
        for s in ax.spines.values():
            s.set_visible(False)
        ax.set_title(f"{'equal masses' if q == .5 else 'masses 1 : 4'},  d = {d} M", size=15.5,
                     pad=4)
        if k == 0:
            ax.plot([mid - .8, mid - .55], [-.62, -.62], color=INK2, lw=2.4)
            ax.text(mid - .675, -.59, "M/4", size=14, color=INK2, ha="center", va="bottom")
    kinds = [("one_sphere", "one round sphere", ORANGE, "-"),
             ("own_spheres", "one round sphere per hole", ORANGE, (0, (1.2, 1.6))),
             ("levels", "level set of ψ", INK2, "-"), ("cassini", "Cassini oval", YELLOW, "-"),
             ("multipole_common", "multipole, one surface", BLUE, (0, (4, 2.5))),
             ("multipole_separate", "multipole, one per hole", AQUA, "-")]
    for k, (ratio, t) in enumerate(((1, "Equal masses"), (.25, "Masses 1 : 4"))):
        R = [r for r in T["two_holes"] if abs(r["mass_ratio"] - ratio) < 1e-9]
        R.sort(key=lambda r: r["d_over_M"])
        ax = f.add_axes([.065 + .365 * k, .175, .315, .285])
        ax.axhline(1, **REF)
        for v in (.61, 1 / 2**.5):
            ax.axvline(v, **REF)
        for key, n, c, ls in kinds:
            v = np.array([np.nan if r[key] is None else r[key] for r in R])
            ax.plot([r["d_over_M"] for r in R], v, color=c, ls=ls, label=n,
                    lw=2.8, zorder=5 if key == "multipole_common" else 3)
        ax.set(xlim=(0, .95), ylim=(.9, 1.1), xlabel="distance d / M",
               yticks=[.9, .95, 1, 1.05, 1.1], xticks=[0, .2, .4, .6, .8])
        if k == 0:
            ax.set_ylabel("area / 16πM²")
        ax.set_title(t, size=15.5, loc="left", pad=8)
        ax.text(.615, 1.103, "0.61 M, new", size=13.5, ha="right", va="bottom")
        ax.text(.7, 1.103, "0.707 M, M3", size=13.5, va="bottom")
    h, l = ax.get_legend_handles_labels()
    f.legend(h, l, loc="center left", bbox_to_anchor=(.77, .32), fontsize=14.5, handlelength=2.2,
             labelspacing=.9)
    save(f, "optimal_enclosing_surfaces")


def capacity_constant_landscape():
    T = json.load(open(os.path.join(ROOT, "benchmarks", "optimal_surfaces.json")))["two_holes"]
    D = np.array(sorted({t["d_over_M"] for t in T}))
    Q = np.array(sorted({t["mass_ratio"] for t in T}))
    at = {(t["mass_ratio"], t["d_over_M"]): t for t in T}
    c_any = np.sqrt(27 * np.sqrt(7) / 64)
    f = figure("Sharp from 0.61 M on, and nearly sharp for close holes",
               "The constant c in  $\\sqrt{A/16\\pi}$ ≤ c M  for two Brill–Lindquist holes, "
               "by mass ratio and distance. Sharp: c = 1.",
               f"Maps: numerics on a grid of {len(Q)} mass ratios and {len(D)} distances, "
               "interpolated; each value is the constant of an explicit surface, not a proof.\n"
               "Right: orange and green are Lean theorems, which also cover more than two holes. "
               "\nA is the least "
               "enclosing perimeter (De Giorgi); that this is the area of smooth surfaces is on paper "
               "only. Bray's theorem gives c = 1 everywhere.")

    def centred(e):
        """CentredSphere.lean; two holes at distance d M are within 2 d S of the centre of mass."""
        e = np.minimum(e, .9)
        w = e * e / (1 - e)
        return np.sqrt(1 + (24 + 8 * w + w * w) / 80 * e**4 / (1 - e * e))
    fine_d, fine_q = np.linspace(D[0], 1.1, 500), np.geomspace(Q[0], 1, 400)

    def surface(keys):
        """Constant of the best surface among keys, interpolated in d and log q."""
        z = np.sqrt([[min(at[q, d][k] or 4 for k in keys) for d in D] for q in Q])
        z = np.array([np.interp(fine_d, D, r) for r in z])
        return np.array([np.interp(np.log(fine_q), np.log(Q), c) for c in z.T]).T
    # one surface and two surfaces are interpolated apart, so that the switch stays sharp
    Z = dict(spheres=np.minimum(surface(["one_sphere"]), surface(["own_spheres"])),
             optimised=np.minimum(surface(["multipole_separate", "own_spheres"]), surface(
                 ["multipole_common", "cassini", "levels", "one_sphere"])))
    div = LinearSegmentedColormap.from_list(
        "div", ["#9dc8f7", "#338ced", "#1757ac", "#383835", "#a8481a", "#e76624", "#ffb08a"],
        N=1024)
    norm = TwoSlopeNorm(1, .93, 1.014)
    for k, (key, t) in enumerate((("spheres", "Best round spheres"),
                                  ("optimised", "Best surface of any kind tried"))):
        z = Z[key]
        ax = f.add_axes([.095 + .275 * k, .29, .245, .475])
        m = ax.pcolormesh(fine_d, fine_q, z, cmap=div, norm=norm, shading="gouraud",
                          rasterized=True)
        cs = ax.contour(fine_d, fine_q, z, [.9, .95, .98, .99], colors=INK, linewidths=1.3)
        ax.clabel(cs, fmt="%.2f", fontsize=13)
        if z.max() > 1.0005:
            cs = ax.contour(fine_d, fine_q, z, [1.0005, 1.005], colors=INK, linewidths=[2.6, 1.3])
            ax.clabel(cs, fmt={1.0005: "1.0005", 1.005: "1.005"}, fontsize=13,
                      manual=[(.31, .2), (.46, .4)])
        for v, lab, ha, x in ((.61, "0.61 M", "right", .6), (1 / 2**.5, "M/√2", "left", .717)):
            ax.axvline(v, color=INK, lw=1.8, ls=(0, (6, 4)))
            ax.text(x, .0115, lab, size=13.5, ha=ha, va="bottom")
        ax.set(yscale="log", xlim=(.02, 1.1), ylim=(.01, 1), xlabel="distance d / M",
               xticks=[.2, .4, .6, .8, 1])
        ax.set_yticks([.01, .1, 1], ["1 : 100", "1 : 10", "1 : 1"] if k == 0 else [""] * 3)
        ax.minorticks_off()
        ax.grid(False)
        if k == 0:
            ax.set_ylabel("mass ratio α₁ : α₂")
        ax.set_title(f"{t}\nlargest c: {z.max():.4f}", size=15.5, loc="left", pad=10,
                     linespacing=1.4)
    cx = f.add_axes([.095, .172, .52, .016])
    cb = f.colorbar(m, cax=cx, orientation="horizontal", extend="min")
    cb.set_ticks([.93, .95, .97, .99, 1, 1.005, 1.01],
                 labels=["0.93", "0.95", "0.97", "0.99", "1", "1.005", "1.01"])
    cb.outline.set_visible(False)
    bx = f.add_axes([.69, .29, .285, .475])
    d = np.linspace(0, .61, 400)
    bx.plot([0, 2**-.5, 2**-.5, 1.1], [c_any, c_any, 1, 1], color=ORANGE)
    bx.plot(np.r_[d, .61, 1.1], np.r_[np.minimum.reduce([np.sqrt(1 + d * d), centred(2 * d), 49 / 48 + 0 * d]), 1, 1], color=AQUA,
            lw=3.4)
    w = Z["spheres"].max(0)
    bx.plot(fine_d, w, color=BLUE, lw=2.8)
    bx.set(xlim=(0, 1.1), ylim=(.99, 1.075), xlabel="distance d / M",
           xticks=[0, .2, .4, .6, .8, 1], yticks=[1, 1.02, 1.04, 1.06])
    bx.set_title("Worst case over the mass ratio", size=15.5, loc="left", pad=10)
    bx.text(.02, c_any + .0015, "orange: 1.0566, then 1 from 0.707 M (M3′, M3)", size=14,
            va="bottom")
    bx.text(.735, 1.053, "green: 49/48 (M11),\nless for close holes,\n1 from 0.61 M (M8)", size=14, va="top",
            linespacing=1.3)
    bx.annotate("round spheres,\nnumerics", (.585, 1.0135), (.76, 1.022), size=14, color=INK2,
                linespacing=1.3, va="center", arrowprops=dict(arrowstyle="-", color=INK2, lw=1.3))
    save(f, "capacity_constant_landscape")


if __name__ == "__main__":
    FIGS = dict(merging_holes=merging_holes, isometric_embedding=isometric_embedding,
                separation_thresholds=separation_thresholds,
                any_distance_constant=any_distance_constant, spin=spin,
                second_variation=second_variation,
                optimal_enclosing_surfaces=optimal_enclosing_surfaces,
                capacity_constant_landscape=capacity_constant_landscape)
    p = argparse.ArgumentParser()
    p.add_argument("name", choices=list(FIGS))
    p.add_argument("--preview", action="store_true")
    o = p.parse_args()
    DPI = 120 if o.preview else 480
    FIGS[o.name]()
