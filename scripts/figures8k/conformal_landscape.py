"""8K hero image: log(psi) for five Brill-Lindquist holes, drawn as a landscape.

    python3 scripts/figures8k/conformal_landscape.py [--preview PATH]

The height is H log psi(x, y, 0) with psi = 1 + sum a_i / |x - c_i|, evaluated exactly at every
pixel. The rings are the z = 0 sections of area-stationary surfaces found numerically
(r = exp(sum c_lm Y_lm), l <= LMAX, minimising int psi^4 dH^2). The least of a few candidate
families is an upper bound on the least enclosing area. The figure illustrates; it proves nothing.
"""
import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import argparse
import numpy as np
from scipy.optimize import minimize
from scipy.special import assoc_legendre_p_all
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.colors import LinearSegmentedColormap, to_rgb
from PIL import Image, ImageFilter

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2 = "#0b0e1a", "#f4f6ff", "#b9c1dc"
RING = "#35f2d0"
plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "dejavusans"})

# ---------------------------------------------------------------- data: five holes in z = 0
A = np.array([1.00, .55, .45, .80, .35])
C = np.array([[-3.7, 1.3], [-.33, -1.37], [.35, -1.45], [3.0, 1.9], [4.0, -1.5]])
PAIR = (1, 2)
S = A.sum()


def psi_grad(x, y, z2=0.):
    """psi, d_x psi, d_y psi and -d_z psi / z at height z with z^2 = z2."""
    p, gx, gy, gz = 1., 0., 0., 0.
    for a, (cx, cy) in zip(A, C):
        dx, dy = x - cx, y - cy
        q = 1 / np.sqrt(dx * dx + dy * dy + z2)
        t = a * q**3
        p, gx, gy, gz = p + a * q, gx - t * dx, gy - t * dy, gz + t
    return p, gx, gy, gz


# ---------------------------------------------------------------- stationary surfaces
LMAX = 14


def basis(nt, nphi):
    """Harmonics even in z on a Gauss x uniform grid: values, d_theta, d_phi / sin, weights."""
    x, w = np.polynomial.legendre.leggauss(nt)
    ph = 2 * np.pi * np.arange(nphi) / nphi
    st = np.sqrt(1 - x * x)
    P = assoc_legendre_p_all(LMAX, LMAX, x, norm=True, diff_n=1)
    Y, T, F = [], [], []
    for l in range(LMAX + 1):
        for m in range(l % 2, l + 1, 2):        # l + m even: symmetric under z -> -z
            p, dp = P[0][l, m], -st * P[1][l, m]
            for tr, dtr in ((np.cos, lambda u: -np.sin(u)), (np.sin, np.cos))[:1 + (m > 0)]:
                Y.append(np.outer(p, tr(m * ph)).ravel())
                T.append(np.outer(dp, tr(m * ph)).ravel())
                F.append(np.outer(p / st, m * dtr(m * ph)).ravel())
    W = np.outer(w, np.full(nphi, 2 * np.pi / nphi)).ravel()
    n = np.stack([np.outer(st, np.cos(ph)), np.outer(st, np.sin(ph)),
                  np.outer(x, np.ones(nphi))]).reshape(3, -1)
    return np.array(Y), np.array(T), np.array(F), W, n


def area(c, o, G):
    """int psi^4 dH^2 and its gradient for r = exp(c . Y) about (o, 0)."""
    Y, T, F, w, n = G
    r, t, f = np.exp(np.clip(c @ Y, -8, 4)), c @ T, c @ F
    X = r * n
    p, gx, gy, gz = psi_grad(o[0] + X[0], o[1] + X[1], X[2]**2)
    dr = gx * X[0] + gy * X[1] - gz * X[2]**2   # r d_r psi
    s = np.sqrt(1 + t * t + f * f)
    e = w * p**4 * r * r
    return (e * s).sum(), Y @ (e * s * (2 + 4 * dr / p)) + T @ (e * t / s) + F @ (e * f / s)


def section(c, phi):
    """r(phi) in the plane z = 0 and dr/dphi / r."""
    P = assoc_legendre_p_all(LMAX, LMAX, 0., norm=True)[0]
    W, D, k = 0., 0., 0
    for l in range(LMAX + 1):
        for m in range(l % 2, l + 1, 2):
            p = P[l, m]
            W, D, k = W + c[k] * p * np.cos(m * phi), D - c[k] * p * m * np.sin(m * phi), k + 1
            if m:
                W, D = W + c[k] * p * np.sin(m * phi), D + c[k] * p * m * np.cos(m * phi)
                k += 1
    return np.exp(W), D


def solve(o, r0, inside, G, G2):
    c0 = np.zeros(len(G[0]))
    c0[0] = np.log(r0) / G[0][0][0]
    s = minimize(area, c0, args=(o, G), jac=True, method="L-BFGS-B",
                 options=dict(maxiter=600, maxfun=900, ftol=1e-15, gtol=1e-7, maxcor=30))
    fine = area(s.x, o, G2)[0]
    d = C - o
    enc = np.hypot(*d.T) < section(s.x, np.arctan2(d[:, 1], d[:, 0]))[0]
    ok = (set(np.flatnonzero(enc)) == set(inside) and abs(fine / s.fun - 1) < 1e-5
          and abs(s.jac).max() < 1e-4 * s.fun)
    print(f"  holes {inside}: area/16piM^2 {fine / (64 * np.pi * S * S):.6f}  quadrature "
          f"{fine / s.fun - 1:+.1e}  |grad|/area {abs(s.jac).max() / s.fun:.1e}  "
          f"{'ok' if ok else 'REJECTED'}", flush=True)
    return dict(o=np.array(o), c=s.x, A=fine, inside=inside, ok=ok)


def surfaces():
    G, G2 = basis(36, 64), basis(70, 128)
    one = [solve(C[i], .6 * A[i], [i], G, G2) for i in range(5)]
    o = A[list(PAIR)] @ C[list(PAIR)] / A[list(PAIR)].sum()
    two = solve(o, 1., list(PAIR), G, G2)
    return one, two



# ---------------------------------------------------------------- renderer
CAP = 12.                                       # the surface is cut where psi = CAP
H, CAM, FOC, SHIFT = 1.06, (.15, -12.5, 5.7), 1.02, .678
FLAT = (1.25, 1.5, 2., 3., 4., 6., 8.)          # contour levels of psi
RAMP = LinearSegmentedColormap.from_list("land", [
    (0, "#141a52"), (.10, "#2b2a9c"), (.22, "#6a2bd6"), (.36, "#c52bc4"), (.52, "#ff3f7f"),
    (.68, "#ff7a3c"), (.84, "#ffc53a"), (1, "#fff6cf")], N=4096)
LUT = RAMP(np.linspace(0, 1, 4096))[:, :3].astype(np.float32)


def project(x, y, z):
    """World to image: units of the image width, origin bottom left."""
    d = np.asarray(y) - CAM[1]
    return .5 + FOC * (np.asarray(x) - CAM[0]) / d, SHIFT + FOC * (np.asarray(z) - CAM[2]) / d


def height(x, y):
    return H * np.log(np.minimum(psi_grad(x, y)[0], CAP))


def smooth(t):
    t = np.clip(t, 0, 1)
    return t * t * (3 - 2 * t)


def column(u, v, px, rings):
    """Colours (len(v), 3) and ring light for image column u. Exact perspective: with a level
    camera and a shifted lens, the column is a vertical plane, so visibility is a running max."""
    d = 1 / np.linspace(1 / 6., 1 / 75., 9000)
    k = (u - .5) / FOC
    vv = project(0, d + CAM[1], height(CAM[0] + k * d, d + CAM[1]))[1]
    m = np.maximum.accumulate(vv)
    new = np.r_[True, vv[1:] > m[:-1]]
    D = np.interp(v, vv[new], d[new], right=np.inf)
    hit = np.isfinite(D)
    col = np.zeros((len(v), 3), np.float32) + np.array(to_rgb(BG), np.float32)
    glow = np.zeros(len(v), np.float32)
    D = D[hit]
    x, y = CAM[0] + k * D, D + CAM[1]
    p, gx, gy, _ = psi_grad(x, y)
    zr = CAM[2] + (v[hit] - SHIFT) * D / FOC     # height on the ray, exact also on steep walls
    lp = np.clip(zr / H, 0, np.log(CAP))
    top = p >= CAP
    gx, gy = H * gx / p * ~top, H * gy / p * ~top
    g = np.hypot(gx, gy)
    nn = np.sqrt(1 + g * g)
    nx, ny, nz = -gx / nn, -gy / nn, 1 / nn
    vx, vy, vz = -k * D, -D, CAM[2] - zr
    q = np.sqrt(vx * vx + vy * vy + vz * vz)
    vx, vy, vz = vx / q, vy / q, vz / q
    lx, ly, lz = -.56, -.42, .71
    dif = np.clip(nx * lx + ny * ly + nz * lz, 0, 1)
    hx, hy, hz = lx + vx, ly + vy, lz + vz
    hn = np.sqrt(hx * hx + hy * hy + hz * hz)
    spec = np.clip((nx * hx + ny * hy + nz * hz) / hn, 0, 1)**38
    rim = (1 - np.clip(nx * vx + ny * vy + nz * vz, 0, 1))**3
    t = np.clip((lp - np.log(1.12)) / (np.log(CAP) - np.log(1.12)), 0, 1)
    base = LUT[(t * 4095).astype(int)]
    c = base * (.30 + .85 * dif + .55 * t)[:, None] + (.30 * spec + .10 * rim)[:, None]
    sl, W = (v[hit] - SHIFT) / FOC, D / FOC      # derivatives of the hit point in the image
    den = np.minimum(sl - gx * k - gy, -1e-3)
    Du, Dv = gx * W / den, -W / den
    zu, zv = sl * Du, sl * Dv + W
    for L in FLAT:                              # contours of psi, constant width on screen
        e = np.abs(zr - H * np.log(L)) / np.maximum(np.hypot(zu, zv), 1e-12) / px
        line = 1 - smooth((e - (.45 if L in (2., 4.) else .2)) / .55)
        c += (.55 * line * ~top)[:, None] * (.35 + .65 * base)
    fog = smooth((D - 15.5) / 17.) + smooth((np.abs(x) - 6.3) / 4.2)
    fog = np.clip(fog, 0, 1)[:, None]
    c = c * (1 - fog) + np.array(to_rgb(BG)) * fog
    for s in rings:                             # distance to each ring, measured on the surface
        rx, ry = x - s["o"][0], y - s["o"][1]
        r = np.hypot(rx, ry)
        near = r < 2.5
        R, dR = section(s["c"], np.arctan2(ry[near], rx[near]))
        e = np.full(len(r), 9.)
        co, si = rx[near] / r[near], ry[near] / r[near]
        fx, fy = co + dR * si, si - dR * co     # gradient of r - R(phi) on the ring
        fu = fx * (W + k * Du)[near] + fy * Du[near]
        fv = (fx * k + fy) * Dv[near]
        e[near] = np.abs(r[near] - R) / np.maximum(np.hypot(fu, fv), 1e-9) / px
        flat = np.abs(r[near] - R) / (W[near] * px) / 2.6      # no spurs near the silhouette
        e[near] = np.maximum(e[near], flat)
        a = 1 - smooth((e - 1.5) / .7)
        c = c * (1 - a[:, None]) + a[:, None] * np.array(to_rgb(RING)) * 1.05
        c += (.55 * (1 - smooth((e - .3) / .7)))[:, None]
        glow[hit] += a
    col[hit] = c
    return np.clip(col, 0, 1), glow


def render(w, rings):
    h = w * 9 // 16
    img, glow = np.empty((h, w, 3), np.uint8), np.empty((h, w), np.uint8)
    v = (np.arange(h) + .5) / w
    for i in range(w):
        c, g = column((i + .5) / w, v, 1e-3, rings)
        img[::-1, i] = np.rint(255 * c)
        glow[::-1, i] = np.rint(255 * np.clip(g, 0, 1))
    return img, glow


def bloom(img, glow):
    """Soft light: blurred ring light, blurred summit light and beams above the cut spires."""
    h, w = glow.shape
    sw, sh = 1920, 1080
    ring = Image.fromarray(glow).resize((sw, sh), Image.BOX)
    small = np.asarray(Image.fromarray(img).resize((sw, sh), Image.BOX), np.float32) / 255
    hot = np.clip(small[..., 1] - .72, 0, 1) * (small[..., 0] > .9) * 3
    hot = Image.fromarray(np.uint8(255 * np.clip(hot, 0, 1)))

    def blur(im, r):
        return np.asarray(im.filter(ImageFilter.GaussianBlur(r)), np.float32) / 255
    g1 = .9 * blur(ring, 7) + .9 * blur(ring, 22)
    g2 = .55 * blur(hot, 10) + .9 * blur(hot, 40)
    yy, xx = np.mgrid[0:sh, 0:sw].astype(np.float32)
    beam = np.zeros((sh, sw), np.float32)
    for a, (x, y) in zip(A, C):
        u, v = project(x, y, H * np.log(CAP))
        up = (sh - v * sw) - yy
        half = .8 * a / (CAP - 1) * FOC / (y - CAM[1]) * sw
        beam += np.exp(-((xx - u * sw) / (half + 1.5))**2) * (up > 0) * np.exp(-up / 24) * .7
    for k in range(3):
        add = g1 * to_rgb(RING)[k] * .8 + g2 * to_rgb("#ff9a3c")[k] + beam * to_rgb("#ffe9a8")[k]
        add = np.asarray(Image.fromarray(add).resize((w, h), Image.BICUBIC))
        ch = img[..., k].astype(np.float32) / 255
        img[..., k] = np.rint(255 * (1 - (1 - ch) * np.exp(-add)))
    return img


def finish(img):
    """Darken the strip under the lettering and smooth pixel steps along silhouettes."""
    h = len(img)
    y = (h - .5 - np.arange(h)) / (h * 16 / 9)          # height in units of the width
    k = (.72 * (1 - smooth((y - .09) / .05)))[:, None].astype(np.float32)
    for j in range(3):
        ch = img[..., j].astype(np.float32)
        img[..., j] = np.rint(ch * (1 - k) + 255 * to_rgb(BG)[j] * k)
    g = img.sum(2, dtype=np.int16)
    e = np.zeros(g.shape, bool)
    for s in (np.s_[:-1], np.s_[1:]):
        e[s] |= np.abs(np.diff(g, axis=0)) > 90
        e[:, s] |= np.abs(np.diff(g, axis=1)) > 90
    soft = np.asarray(Image.fromarray(img).filter(ImageFilter.GaussianBlur(.8)))
    img[e] = soft[e]
    return img


# ---------------------------------------------------------------- lettering
def letters(w, one, two):
    f = plt.figure(figsize=(16, 9), dpi=w // 16)
    f.patch.set_alpha(0)
    ax = f.add_axes([0, 0, 1, 1])
    ax.set(xlim=(0, 1), ylim=(0, 9 / 16))
    ax.axis("off")
    tx = ax.text
    tx(.035, .534, "Five black holes as a landscape", size=39, weight="bold", color=INK,
       va="center")
    tx(.035, .4985, "Height is log ψ. Where two holes crowd together, one ring around both "
       "has less area than two.", size=16.5, color=INK2, va="center")
    unit = 64 * np.pi * S * S                   # 16 pi M^2 with M = 2S
    rest = [one[0], two, one[3], one[4]]
    dark = [pe.withStroke(linewidth=4, foreground="#1a0f45")]
    for i, s, u, v in LABELS:
        s = two if s == "pair" else one[s]
        mass = A[s["inside"]].sum() / S
        name = "pair, " if len(s["inside"]) > 1 else ""
        tx(u, v, f"{name}{mass:.0%} of M", size=17, weight="bold", color=INK,
           ha="center", va="center", path_effects=dark)
        tx(u, v - .0175, f"area {s['A'] / unit:.3f}", size=16, color="#8dffe9", ha="center",
           va="center", weight="bold", path_effects=dark)
    low = (A**2).sum() / S**2
    sep, least = sum(s["A"] for s in one) / unit, sum(s["A"] for s in rest) / unit
    print(f"lower {low:.4f}  rings drawn {least:.4f}  five separate {sep:.4f}  upper 1")
    print(f"pair together {two['A'] / unit:.4f}  apart {(one[1]['A'] + one[2]['A']) / unit:.4f}")
    # scale of areas
    x0, x1, y = .06, .94, .066
    ax.plot([x0, x1], [y, y], color="#4a5485", lw=3, solid_capstyle="round")
    X = lambda t: x0 + (x1 - x0) * t
    ax.plot([X(low), X(1)], [y, y], color="#8d7bff", lw=7, solid_capstyle="round", alpha=.55)
    for t, c, big, small in (
            (low, "#ffc53a", f"{low:.3f}", "floor: sum of (mass share)²"),
            (least, RING, f"{least:.3f}", f"the four rings drawn (five separate: {sep:.3f})"),
            (1, "#ff5d8f", "1", "ceiling: 16πM²")):
        ax.plot([X(t)], [y], "o", ms=15, color=c, mec=BG, mew=2.5)
        ha = "right" if t == 1 else "center"
        tx(X(t) + .006 * (t == 1), y + .021, big, size=21, weight="bold", color=INK, ha=ha,
           va="center")
        tx(X(t) + .006 * (t == 1), y - .0185, small, size=14.5, color=INK2, ha=ha, va="center")
    tx(x0 - .004, y - .0185, "0", size=14.5, color=INK2, va="center")
    tx(x0 - .004, y + .021, "Total area ÷ 16πM²", size=15, color=INK2, va="center")
    tx(.035, .0165, "Theorems for the least enclosing area (K = 0): floor (Lean, LowerBound.lean), "
       "ceiling (Bray 2001).  Numerics: ring areas, upper bounds on it.  Schematic: lighting.  "
       f"Peaks cut at ψ = {CAP:.0f}.", size=12.5, color=INK2,
       va="center")
    # colour key
    kx, ky, kw = .745, .5285, .215
    grad = RAMP(np.linspace(0, 1, 1200))[None]
    ax.imshow(grad, extent=(kx, kx + kw, ky - .005, ky + .005), aspect="auto", zorder=3)
    ax.set(xlim=(0, 1), ylim=(0, 9 / 16))
    for L in (1.5, 2, 3, 4, 6, 8, 12):
        t = np.log(L / 1.12) / np.log(CAP / 1.12)
        tx(kx + kw * t, ky - .0165, f"{L:g}", size=14, color=INK2, ha="center", va="center")
    tx(kx - .008, ky, "ψ", size=20, color=INK, ha="right", va="center")
    f.canvas.draw()
    im = Image.fromarray(np.asarray(f.canvas.buffer_rgba()).copy())
    plt.close(f)
    return im


# index, surface, place in the image (units of its width)
LABELS = [(0, 0, .2135, .296), (1, "pair", .484, .206), (2, 3, .703, .319),
          (3, 4, .857, .2215)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH")
    path = ap.parse_args().preview
    w = 1920 if path else 7680
    path = path or os.path.join(ROOT, "docs", "figures", "conformal_landscape.png")
    one, two = surfaces()
    if not all(s["ok"] for s in one + [two]):
        raise SystemExit("a surface was rejected")
    img = bloom(*render(w, [one[0], two, one[3], one[4]]))
    im = Image.fromarray(finish(img))
    top = letters(w, one, two)
    im.paste(top, (0, 0), top)
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


if __name__ == "__main__":
    main()
