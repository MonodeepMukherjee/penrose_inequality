"""8K figure (7680 x 4320): ray-traced least-area-type surfaces of two equal black holes.

    OMP_NUM_THREADS=1 python3 scripts/figures8k/three_d_horizons.py [--preview PATH]

Surfaces: the optimised axisymmetric star-shaped ones of scripts/make_figures.py, recomputed here.
Each area is a numerical upper bound for the least enclosing area. Nothing here is a proof.
"""
import argparse
import os
import sys
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from numpy.polynomial import legendre as L
from scipy.ndimage import binary_dilation
from scipy.optimize import brentq
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from make_figures import OUT, LinearSegmentedColormap, Image, common, plt, separate  # noqa: E402

BG, INK, INK2 = "#0b0e1a", "#f4f6ff", "#b9c1dc"
CMAP = LinearSegmentedColormap.from_list(
    "psi4", ["#2f5bff", "#8a3dff", "#e0309f", "#ff5a4a", "#ffa01f", "#ffe95a"], N=2048)
LUT = CMAP(np.linspace(0, 1, 2048))[:, :3].astype("f4")
BGC = np.array([11, 14, 26], "f4") / 255
VMIN, VMAX = 14.0, 150.0
SCALE = 3.0                                 # inches per M, the same for every group
EL, YAW, FLOOR = np.radians(13), np.radians(27), -.68
CUT = np.radians(56)            # half-angle of the round window in the third surface
FW = np.array([np.sin(YAW) * np.cos(EL), np.cos(YAW) * np.cos(EL), -np.sin(EL)], "f4")
RT = np.array([np.cos(YAW), -np.sin(YAW), 0], "f4")
UP = np.cross(RT, FW).astype("f4")
MU = np.linspace(-1, 1, 4097)
CX, CY = (3.05, 8.2, 12.95), 5.3            # group centres, inches


def unit(v):
    return (v / np.linalg.norm(v)).astype("f4")


KEY = unit(-.6 * RT + .85 * UP - .6 * FW)
WIN = unit(-FW + .12 * UP + .13 * RT)       # direction of the window
FILL = unit(.8 * RT - .25 * UP - .45 * FW)


class Surf:
    """Surface r = R(mu) about (x0, 0, 0), axis along x. Lengths in M (make_figures has M = 2)."""

    def __init__(self, c, x0, flip=False):
        r = np.exp(L.legval(-MU if flip else MU, c)) / 2
        self.x0, self.R = np.float32(x0), r.astype("f4")
        self.dR, self.max = np.gradient(r, MU).astype("f4"), float(r.max()) * 1.001

    def look(self, tab, mu):
        s = np.clip((mu + 1) * 2048, 0, 4095.99)
        i = s.astype("i4")
        return tab[i] + (s - i) * (tab[i + 1] - tab[i])

    def F(self, o, v, t):
        x, y, z = (o[i] + t * v[i] for i in range(3))
        x = x - self.x0
        r = np.sqrt(x * x + y * y + z * z) + 1e-9
        return r - self.look(self.R, x / r)

    def cross(self, o, v):
        """First and last crossing along each ray (nan if none)."""
        n = o.shape[1]
        out = np.full((2, n), np.nan, "f4")
        ox = o[0] - self.x0
        b = ox * v[0] + o[1] * v[1] + o[2] * v[2]
        disc = b * b - (ox**2 + o[1]**2 + o[2]**2) + self.max**2
        k = np.flatnonzero(disc > 0)
        if not len(k):
            return out
        o, q, b = o[:, k], np.sqrt(disc[k]), b[k]
        t0, N = -b - q, 40
        dt = 2 * q / N
        first, last = np.full(len(k), -1), np.full(len(k), -1)
        prev = np.zeros(len(k), bool)
        for i in range(1, N + 1):
            cur = self.F(o, v, t0 + i * dt) < 0 if i < N else np.zeros(len(k), bool)
            ch = cur != prev
            first[ch & (first < 0)] = i
            last[ch] = i
            prev = cur
        # rays that graze between samples: test the point closest to the surface's centre
        miss = np.flatnonzero(first < 0)
        g = miss[self.F(o[:, miss], v, -b[miss]) < 0]
        for j, (w, sgn) in enumerate(((first, 1), (last, -1))):
            h = np.r_[np.flatnonzero(w > 0), g]
            hi = t0[h] + np.maximum(w[h], 0) * dt[h]
            lo = hi - dt[h]
            if len(g):
                lo[-len(g):] = -b[g] - (q[g] if sgn > 0 else 0)
                hi[-len(g):] = -b[g] + (0 if sgn > 0 else q[g])
            oh = o[:, h]
            for _ in range(15):
                m = (lo + hi) / 2
                up = (self.F(oh, v, m) > 0) == (sgn > 0)
                lo, hi = np.where(up, m, lo), np.where(up, hi, m)
            out[j, k[h]] = (lo + hi) / 2
        return out

    def normal(self, p):
        x = p[0] - self.x0
        r = np.sqrt(x * x + p[1]**2 + p[2]**2)
        mu = x / r
        g = self.look(self.dR, mu) / r              # grad mu = (e_x - mu n) / r
        n = np.stack([x / r - g * (1 - mu * mu), p[1] / r * (1 + g * mu), p[2] / r * (1 + g * mu)])
        return n / np.sqrt((n * n).sum(0))


def psi4(p, d):
    u = 1
    for s in (-1, 1):
        u = u + .25 / np.sqrt((p[0] - s * d / 2)**2 + p[1]**2 + p[2]**2)
    return u**4


def paint(s, p, v, d, inside=False):
    n = s.normal(p)
    nv = -(n * v[:, None]).sum(0)
    n, nv = n * np.sign(nv), abs(nv)
    f = np.log(psi4(p, d) / VMIN)
    col = LUT[np.clip(f / np.log(VMAX / VMIN) * 2047, 0, 2047).astype("i4")]
    # iso-lines of psi^4 every 10 per cent, constant width on the surface
    e, w = 2e-3, np.log(1.1)
    g = 0
    for i in range(3):
        q = np.repeat(p[:, None], 2, 1)
        q[i] += np.array([[e], [-e]], "f4")
        h = np.log(psi4(q, d))
        gi = (h[0] - h[1]) / (2 * e)
        g = g + gi * gi if i else gi * gi
        gn = gn + gi * n[i] if i else gi * n[i]
    g = np.sqrt(np.maximum(g - gn * gn, 1e-8))
    off = abs((f / w + .5) % 1 - .5) * w / g
    ln = np.clip((.0042 - off) / .0016, 0, 1) * np.clip(nv * 4, 0, 1)
    dif = .34 + .72 * np.clip(KEY @ n, 0, 1) + .26 * np.clip(FILL @ n, 0, 1)
    hv = unit(KEY - v)
    sp = .5 * np.clip(hv @ n, 0, 1)**70
    col = col + (.55 * ln)[:, None] * (1 - col)
    if inside:
        return col * (.30 + .30 * dif)[:, None]
    rim = .30 * (1 - nv)**3
    return np.clip(col * dif[:, None] + sp[:, None] + rim[:, None] * np.array([.6, .75, 1]), 0, 1)


def bodies(G, o, v):
    """Colour, opacity and a hit code for rays o + t v (before the floor)."""
    n, d = o.shape[1], G["d"]
    col, al, tb = np.zeros((n, 3), "f4"), np.zeros(n, "f4"), np.full(n, 9e9, "f4")
    code = np.zeros(n, "i4")
    for j, s in enumerate(G["solid"]):
        t = s.cross(o, v)[0]
        h = np.flatnonzero(np.nan_to_num(t, nan=9e9) < tb)
        col[h], al[h], tb[h], code[h] = paint(s, o[:, h] + t[h] * v[:, None], v, d), 1, t[h], j + 1
    if G.get("shell"):
        s, cut = G["shell"], G["cut"]
        a, b = s.cross(o, v)
        h = np.flatnonzero(~np.isnan(a))
        p, q = o[:, h] + a[h] * v[:, None], o[:, h] + b[h] * v[:, None]
        if cut:                                     # opaque, with a window facing the viewer
            def ang(p):                             # signed distance from the window's edge
                r = np.sqrt((p * p).sum(0))
                return (np.arccos(np.clip(WIN @ p / r, -1, 1)) - CUT) * r
            e1, e2 = ang(p), ang(q)
            op = e1 > 0
            k = h[op]
            col[k], al[k], code[k] = paint(s, p[:, op], v, d), 1, 10
            bk = ~op & (al[h] == 0) & (e2 > 0)
            k = h[bk]
            col[k], al[k], code[k] = paint(s, q[:, bk], v, d, True), 1, 11
            rim = h[abs(e1) < .007]
            col[rim], code[rim] = np.array([.93, .96, 1]), 12
        else:                                       # glass
            nr = s.normal(p)
            nv = abs((nr * v[:, None]).sum(0))
            f = np.log(psi4(p, d) / VMIN) / np.log(VMAX / VMIN)
            c = LUT[np.clip(f * 2047, 0, 2047).astype("i4")] * .55 + np.array([.16, .3, .45])
            w = .13 + .80 * (1 - nv)**2.6
            sp = .35 * np.clip(unit(KEY - v) @ nr, 0, 1)**90
            col[h] = np.clip(col[h] * (1 - w)[:, None] + c * w[:, None] + sp[:, None], 0, 1)
            al[h] = 1 - (1 - al[h]) * (1 - np.clip(w + sp, 0, 1))
            code[h] += 20
    return col, al, code


def shade(G, X, Y):
    """X, Y: screen coordinates in M about the group's centre."""
    o = X * RT[:, None] + Y * UP[:, None] - 6 * FW[:, None]
    out = np.zeros((len(X), 3), "f4")               # light added to the background
    col, al, code = bodies(G, o, FW)
    see = np.flatnonzero(al < 1)
    t = (FLOOR - o[2, see]) / FW[2]
    p = o[:, see] + t * FW[:, None]
    dist = np.sqrt(np.maximum(abs(p[0]) - G["d"] / 2, 0)**2 + p[1]**2)
    fade = np.exp(-(dist / .62)**2) * np.clip((1.25 - dist) / .3, 0, 1)
    fade = fade * np.clip((G["half"] - abs(X[see])) / .22, 0, 1)
    fade = fade * np.clip((Y[see] * SCALE + CY - 2.95) / .45, 0, 1)
    u = psi4(p, G["d"])**.25
    e = 1e-3
    gr = np.sqrt(sum(((psi4(p + np.array([[e * (i == 0)], [e * (i == 1)], [0]], "f4"), G["d"])**.25
                       - u) / e)**2 for i in (0, 1))) + 1e-4
    off = abs((u / .05 + .5) % 1 - .5) * .05 / gr
    ln = np.clip((.007 - off) / .003, 0, 1)
    fl = (.07 + .85 * ln)[:, None] * np.array([.25, .62, 1.0]) * fade[:, None]
    out[see] = np.clip(BGC + fl, 0, 1)
    return out * (1 - al)[:, None] + col, code


def render(groups, ppi):
    W, H = 16 * ppi, 9 * ppi
    img = np.tile(BGC, (H, W, 1))
    px = 1 / (SCALE * ppi)
    edges = [0, 5.85, 10.55, 16]
    for g, G in enumerate(groups):
        G["half"] = min(CX[g] - edges[g], edges[g + 1] - CX[g]) / SCALE
        x0, x1 = (int(round(edges[g + i] * ppi)) for i in (0, 1))
        y0, y1 = int(.85 * ppi), int(6.15 * ppi) + int(1.3 * ppi)

        def job(rows, g=g, G=G, x0=x0, x1=x1):
            X = ((np.arange(x0, x1) + .5) / ppi - CX[g]) / SCALE
            Y = (9 - (rows + .5) / ppi - CY) / SCALE
            n = (len(rows), len(X))
            X, Y = (a.astype("f4").ravel() for a in np.meshgrid(X, Y))
            c, code = shade(G, X, Y)
            m = code.reshape(n)
            e = np.zeros(n, bool)
            e[:, 1:] |= m[:, 1:] != m[:, :-1]
            e[1:] |= m[1:] != m[:-1]
            k = np.flatnonzero(binary_dilation(e))  # antialias edges with 16 samples
            if len(k):
                acc = 0
                for a in range(4):
                    for b in range(4):
                        acc = acc + shade(G, X[k] + (a - 1.5) / 4 * px,
                                          Y[k] + (b - 1.5) / 4 * px)[0]
                c[k] = acc / 16
            img[rows[0]:rows[-1] + 1, x0:x1] = c.reshape(*n, 3)
        with ThreadPoolExecutor(2) as ex:
            list(ex.map(job, np.array_split(np.arange(y0, y1), max(6, (y1 - y0) // 70))))
    return (np.clip(img, 0, 1) * 255 + .5).astype("u1")


def main(path, ppi):
    ds = (1.3, .7, .5)
    sep, com = [separate(2 * d) for d in ds], [common(2 * d) for d in ds]
    star = brentq(lambda d: separate(2 * d)[0] - common(2 * d)[0], .55, .68, xtol=1e-5)
    groups = []
    for d, s, c in zip(ds, sep, com):
        groups.append(dict(d=d, solid=[Surf(s[1], d / 2), Surf(s[1], -d / 2, True)],
                           shell=Surf(c[1], 0) if c else None, cut=bool(c and c[0] < s[0])))
        x = np.linspace(-1, 1, 2001)
        for nm, S in (("single", groups[-1]["solid"][0]), ("common", groups[-1]["shell"])):
            if S:
                r = S.look(S.R, x)
                q = psi4(np.stack([S.x0 + r * x, r * np.sqrt(1 - x * x), 0 * x]), d)
                print(d, nm, "A/16piM^2 =", (s if nm == "single" else c)[0],
                      "psi^4 in", q.min(), q.max())
    print("crossover d/M =", star)
    img = render(groups, ppi)
    plt.rcParams.update({"axes.grid": False, "figure.facecolor": BG, "savefig.facecolor": BG,
                         "text.color": INK})
    f = plt.figure(figsize=(16, 9))
    ax = f.add_axes([0, 0, 1, 1])
    ax.imshow(img, extent=[0, 16, 0, 9], interpolation="none")
    ax.set(xlim=(0, 16), ylim=(0, 9))
    ax.axis("off")

    def T(x, y, s, size=16, c=INK, w="normal", **k):
        ax.text(x, y, s, size=size, color=c, weight=w, **k)
    T(.6, 8.42, "Two black holes, then one: least-area surfaces in 3D", 31, w="bold", va="center")
    T(.6, 7.87, f"Numerically, within about {star:.2f} M one common surface beats two separate "
      "ones. Colour: ψ⁴, the area magnification.", 18, INK2, va="center")
    left = (.75, 6.1, 11.0)
    txt = [("Far apart", "Two separate surfaces.\nNo common one found."),
           ("Near", "Two surfaces still win. The glass\none around both has more area."),
           ("Merged", "The common surface wins.\nCut open: the two single ones.")]
    for i, (x, (h, t)) in enumerate(zip(left, txt)):
        T(x, 2.72, h, 23, w="bold", va="baseline")
        T(x + 4.1, 2.72, f"d = {ds[i]:g} M", 21, INK, va="baseline", ha="right")
        for k, ln in enumerate(t.split("\n")):
            T(x, 2.3 - .3 * k, ln, 16, INK2, va="baseline")
        # area gauge, from 0.5 to 1.15
        gx = lambda a, x=x: x + (a - .5) / .65 * 3.35
        ax.plot([gx(.5), gx(1.15)], [1.31] * 2, color="#3a4468", lw=3)
        ax.plot([gx(1)] * 2, [1.15, 1.47], color=INK, lw=2.4)
        T(gx(1), 1.10, "1", 15, INK2, ha="center", va="top")
        T(gx(.5), 1.10, "0.5", 15, INK2, ha="left", va="top")
        cand = [("two", sep[i][0], "#ff9d2e")]
        if com[i]:
            cand.append(("one", com[i][0], "#4fd8ff"))
        best = min(c[1] for c in cand)
        for nm, a, c in cand:
            ax.plot(gx(a), 1.31, "o", ms=14 if a == best else 10, mfc=c if a == best else BG,
                    mec=c, mew=2.6, zorder=5)
            lo = a == min(q[1] for q in cand)
            dx = 0 if len(cand) == 1 else (-.08 if lo else .08)
            T(gx(a) + dx, 1.53, f"{nm}: {a:.4f}", 16, INK, "bold" if a == best else "normal",
              ha="center" if len(cand) == 1 else ("right" if lo else "left"), va="bottom")
    T(.6, .58, "Dots: total area / 16πM² (filled = smallest found; 1 = Penrose bound, a theorem "
      "for these data, Bray 2001). Lengths in units of the mass M, same scale throughout.",
      14, INK2, va="center")
    T(.6, .27, "Numerics, not a proof: equal masses, axisymmetric star-shaped surfaces, so areas "
      "are upper bounds. Lines on surfaces: ψ⁴ in 10% steps. Floor: level curves of ψ.",
      14, INK2, va="center")
    cb = f.add_axes([10.9 / 16, 7.12 / 9, 4.3 / 16, .2 / 9])
    cb.imshow(np.linspace(0, 1, 2048)[None], aspect="auto", cmap=CMAP,
              extent=[np.log(VMIN), np.log(VMAX), 0, 1])
    tk = [15, 25, 50, 100, 150]
    cb.set(yticks=[], xticks=np.log(tk))
    cb.set_xticklabels(tk, size=15, color=INK2)
    cb.tick_params(pad=4)
    cb.spines[:].set_visible(False)
    T(10.72, 7.22, "ψ⁴", 20, w="bold", ha="right", va="center")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    f.savefig(path, dpi=ppi)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    a = argparse.ArgumentParser()
    a.add_argument("--preview", metavar="PATH", help="write 1920 x 1080 to PATH instead")
    a = a.parse_args()
    if a.preview:
        main(os.path.abspath(a.preview), 120)
    else:
        main(os.path.join(OUT, "three_d_horizons.png"), 480)
