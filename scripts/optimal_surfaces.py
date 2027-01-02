"""Non-spherical surfaces around 2 to 6 Brill-Lindquist holes, mostly closer than M/sqrt(2).

psi = 1 + sum a_i/|x - c_i|, S = sum a_i = 1, M = 2S. All ratios are area/(16 pi M^2), and the
constant of a surface is the square root. Every surface encloses all the punctures, so each area is
an upper bound (up to quadrature error) for the least enclosing area. Classes of surfaces:
  spheres    round: one about all the holes, or one about each puncture (the class of M3)
  levels     level sets of psi, with one or two components
  cassini    two holes: rotated Cassini ovals; more holes: |x - f_1|...|x - f_n| = const, with
             foci on the lines to the holes
  multipole  r = exp(sum c_lm Y_lm), about all the holes or about each one (two holes)
  clusters   three or more holes: one surface about each block of a partition of the holes, round
             or multipole. The blocks' surfaces may meet: the boundary of the union has no more
             area than their sum
(a) two holes on a grid of distances and mass ratios; (b) 2 to 6 holes in 3D; (c) the one-variable
inequalities and the constants proved in CloserStill.lean and EnclosingSphere.lean.
By Bray's theorem the least area has ratio <= 1. This is numerical evidence, not a proof.
"""
import json
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import minimize, minimize_scalar
from scipy.special import gammaln, lpmv

M3, M3_NEW = 2**-.5, .61                        # least d/M of the two sharp theorems
C_ANY, C_TWO = (27 * 7**.5 / 64)**.5, 1.0773     # FluxConstant, EnclosingSphere


# ------------------------------------------------------------- two holes, axisymmetric surfaces
def axis_grid(n, nl):
    x, w = L.leggauss(n)
    I = np.eye(nl)
    return x, w, np.array([L.legval(x, e) for e in I]), \
        np.array([L.legval(x, L.legder(e)) if k else 0 * x for k, e in enumerate(I)])


NL = 21
COARSE, FINE = axis_grid(120, NL), axis_grid(1200, NL)


def u2(a, z, r, x):
    """Potential of masses a at heights z, and its r- and x-derivatives, in polar coordinates."""
    u = ur = ux = 0
    for ai, zi in zip(a, z):
        d2 = r * r - 2 * r * zi * x + zi * zi
        t = ai / d2**1.5
        u, ur, ux = u + t * d2, ur - t * (r - zi * x), ux + t * r * zi
    return u, ur, ux


def area2(a, z, r, slope, G):
    """Ratio for r(x) about the origin, slope = r'(x)/r(x)."""
    u = u2(a, z, r, G[0])[0]
    return G[1] @ ((1 + u)**4 * r * r * np.sqrt(1 + (1 - G[0]**2) * slope**2)) / 32


def star2(a, z, start):
    """Least area among r = exp(c.P); punctures with z inside must stay inside."""
    def f(c, G=COARSE):
        x, w, P, dP = G
        v, dv = np.clip(c @ P, -14, 4), c @ dP
        r = np.exp(v)
        u, ur, _ = u2(a, z, r, x)
        s = np.sqrt(1 + (1 - x * x) * dv * dv)
        p4 = (1 + u)**4 * r * r
        g = p4 * s * (2 + 4 * ur * r / (1 + u))
        return w @ (p4 * s) / 32, (P @ (w * g) + dP @ (w * p4 * (1 - x * x) * dv / s)) / 32
    s = minimize(f, start, jac=True, method="BFGS", options=dict(gtol=1e-8, maxiter=250))
    fine, coarse = f(s.x, FINE)[0], s.fun
    return (fine if abs(fine - coarse) < 1e-3 else np.inf), s.x


def ends(c):
    """Radii towards +z and -z."""
    return np.exp(c.sum()), np.exp(c @ (-1.)**np.arange(NL))


def one_sphere(a, z):
    """Best round sphere about both punctures: centre and radius."""
    def f(t):
        r = np.exp(t[1])
        if r <= 1.0001 * np.abs(z - t[0]).max():
            return 9.
        return area2(a, z - t[0], r, 0, COARSE)
    d = z[1] - z[0]
    s = min((minimize(f, [z0, np.log(1 + d)], method="Nelder-Mead",
                      options=dict(xatol=1e-7, fatol=1e-10)) for z0 in (z.mean(), a @ z)),
            key=lambda s: s.fun)
    r = np.exp(s.x[1])
    return area2(a, z - s.x[0], r, 0, FINE), s.x[0], r


def own_spheres(a, z):
    """Best disjoint round spheres centred at the punctures."""
    A, r, d = 0, [], z[1] - z[0]
    for i in (0, 1):
        s = minimize_scalar(lambda r: area2(a, z - z[i], r, 0, COARSE), method="bounded",
                            bounds=(1e-3 * a[i], min(a[i], .99 * d)), options=dict(xatol=1e-10))
        A, r = A + area2(a, z - z[i], s.x, 0, FINE), r + [s.x]
    return (A if sum(r) < d else np.inf), r


def cassini(a, z):
    """Best rotated Cassini oval: foci z0 +- e, product of distances b^2 > e^2."""
    def profile(t, G):
        x, e2 = G[0], np.exp(2 * t[1])
        b4 = (e2 * (1 + np.exp(t[2])))**2
        q = np.sqrt(b4 - 4 * e2 * e2 * x * x * (1 - x * x))
        R = e2 * (2 * x * x - 1) + q
        return np.sqrt(R), (4 * e2 * x - 4 * e2 * e2 * (x - 2 * x**3) / q) / (2 * R)

    def f(t, G=COARSE):
        if not (-9 < t[1] < 2 and -9 < t[2] < 14):
            return 9.
        reach = np.exp(t[1]) * np.sqrt(2 + np.exp(t[2]))
        if reach <= 1.0001 * np.abs(z - t[0]).max():
            return 9.
        return area2(a, z - t[0], *profile(t, G), G)
    _, z0, r = one_sphere(a, z)
    best = min((minimize(f, [z0, np.log(k * r), 2 * np.log(1 / k)], method="Nelder-Mead",
                         options=dict(xatol=1e-6, fatol=1e-10, maxiter=900)) for k in (.2, .6)),
               key=lambda s: s.fun)
    v = f(best.x, FINE)
    return (v if abs(v - best.fun) < 3e-3 else np.inf), best.x


def level_profile(a, z, t, G):
    """{u = t} about the origin by bisection; None if a ray meets it more than once."""
    x = G[0]
    lo, hi = np.full_like(x, 1e-7), np.full_like(x, 1 / t + np.abs(z).max() + 1e-9)
    rr = np.geomspace(1e-5, hi[0], 160)[:, None]
    if (np.diff(u2(a, z, rr, x)[0] > t, axis=0) != 0).sum(0).max() > 1:
        return None
    for _ in range(60):
        m = (lo + hi) / 2
        up = u2(a, z, m, x)[0] > t
        lo, hi = np.where(up, m, lo), np.where(up, hi, m)
    _, ur, ux = u2(a, z, lo, x)
    return lo, -ux / ur / lo


def levels(a, z):
    """Best level set of psi; one component about the saddle or two about the punctures."""
    d = z[1] - z[0]
    k = (a[1] / a[0])**.5
    saddle = z[0] + d / (1 + k)                          # equal and opposite pulls on the axis
    us = a @ (1 / np.abs(saddle - z))

    def f(lt, G=COARSE):
        t, tot = np.exp(lt), 0
        for z0 in ([saddle] if t < us else z):
            p = level_profile(a, z - z0, t, G)
            if p is None:
                return 9.
            tot += area2(a, z - z0, *p, G)
        return tot
    T = np.log(np.geomspace(.45, 2.2, 15))
    V = [f(t) for t in T]
    i = int(np.argmin(V))
    s = minimize_scalar(f, bounds=(T[max(i - 1, 0)], T[min(i + 1, 14)]), method="bounded",
                        options=dict(xatol=1e-5))
    t = s.x if s.fun < V[i] else T[i]
    v = f(t, FINE)
    return (v if v < 9 and abs(v - f(t)) < 3e-3 else np.inf), float(np.exp(t))


def two_holes(task):
    """All classes for masses q, 1 - q at distance d_M * M; optionally the surfaces too."""
    q, dM, keep = task
    a, z = np.array([q, 1 - q]), np.array([0, 2 * dM])
    o = dict(q=q, mass_ratio=q / (1 - q), d_over_M=dM)
    A1, z0, R = one_sphere(a, z)
    Ap, rs = own_spheres(a, z)
    Ac, tc = cassini(a, z)
    Al, tl = levels(a, z)
    common, cbest, zbest = np.inf, None, None
    for zc in {float(z0), float(z.mean())}:                       # multipoles about all the holes
        reach = np.abs(z - zc).max()
        v, c = star2(a, z - zc, np.eye(NL)[0] * np.log(max(R, 1.02 * reach)))
        up, down = ends(c)
        if up > z[1] - zc and down > zc - z[0] and v < common:
            common, cbest, zbest = v, c, zc
    (v1, c1), (v2, c2) = (star2(a, z - z[i], np.eye(NL)[0] * np.log(rs[i])) for i in (0, 1))
    two = v1 + v2 if ends(c1)[0] + ends(c2)[1] < z[1] else np.inf
    o.update(one_sphere=A1, own_spheres=Ap, cassini=Ac, levels=Al, multipole_common=common,
             multipole_separate=two)
    o["spheres"] = min(A1, Ap)
    o["optimised"] = min(common, two, Ac, o["spheres"], Al)
    w = sum(a[i]**2 * a[j] / (a[i] + 27 / 16 * abs(z[i] - z[j])) for i in (0, 1) for j in (0, 1))
    o["lower_bound"] = w                              # interaction_le_enclosingCapacity
    assert w <= o["optimised"] + 1e-6, o
    if keep:
        o["shapes"] = dict(sphere=[z0, R], own=rs, cassini=list(tc), level=tl,
                           common=None if cbest is None else [zbest, cbest.tolist()],
                           separate=[c1.tolist(), c2.tolist()])
    return {k: (None if isinstance(v, float) and not np.isfinite(v) else v)
            for k, v in o.items()}


# ------------------------------------------------------------------- 2 to 6 holes in 3D
def sphere_grid(nt, np_, lmax):
    """Directions, weights (mean 1), and real harmonics with their angular derivatives."""
    x, w = L.leggauss(nt)
    ph = 2 * np.pi * (np.arange(np_) + .5) / np_
    X, F = (t.ravel() for t in np.meshgrid(x, ph, indexing="ij"))
    s = np.sqrt(1 - X * X)
    W = np.repeat(w, np_) / (2 * np_)
    Y, Yt, Yp = [], [], []
    for l in range(lmax + 1):
        for m in range(l + 1):
            n = np.exp(.5 * (np.log((2 * l + 1) * (1 + (m > 0))) + gammaln(l - m + 1)
                             - gammaln(l + m + 1)))
            p = n * lpmv(m, l, X)
            pm = n * lpmv(m, l - 1, X) if l > m else 0 * X
            dt = (l * X * p - (l + m) * pm) / s                          # d/dtheta
            for c, dc in ((np.cos, lambda t: -np.sin(t)), (np.sin, np.cos))[:1 + (m > 0)]:
                Y.append(p * c(m * F)); Yt.append(dt * c(m * F)); Yp.append(p * m * dc(m * F) / s)
    return np.c_[s * np.cos(F), s * np.sin(F), X], W, *map(np.array, (Y, Yt, Yp))


LM = 8
G3, F3 = sphere_grid(22, 44, LM), sphere_grid(60, 120, LM)


def pot(a, c, X):
    v = X[:, None] - c[None]
    d = np.linalg.norm(v, axis=2)
    return (a / d).sum(1), -((a / d**3)[..., None] * v).sum(1)


def star3(a, c, lr):
    """Least area among r = exp(sum c_lm Y_lm) about the origin."""
    def f(k, G=G3):
        U, W, Y, Yt, Yp = G
        v, vt, vp = np.clip(k @ Y, -14, 4), k @ Yt, k @ Yp
        r = np.exp(v)
        u, g = pot(a, c, r[:, None] * U)
        s = np.sqrt(1 + vt * vt + vp * vp)
        p4 = W * (1 + u)**4 * r * r / 16
        h = p4 * s * (2 + 4 * (g * U).sum(1) * r / (1 + u))
        return (p4 * s).sum(), Y @ h + Yt @ (p4 * vt / s) + Yp @ (p4 * vp / s)
    k0 = np.zeros((LM + 1)**2)
    k0[0] = lr
    s = minimize(f, k0, jac=True, method="L-BFGS-B", options=dict(maxiter=400, gtol=1e-7))
    return f(s.x, F3)[0], s.fun, s.x


def harmonics_at(U, k):
    """The expansion k at single directions U."""
    x, F = np.clip(U[:, 2], -1, 1), np.arctan2(U[:, 1], U[:, 0])
    out, i = 0, 0
    for l in range(LM + 1):
        for m in range(l + 1):
            n = np.exp(.5 * (np.log((2 * l + 1) * (1 + (m > 0))) + gammaln(l - m + 1)
                             - gammaln(l + m + 1)))
            for t in (np.cos, np.sin)[:1 + (m > 0)]:
                out, i = out + k[i] * n * lpmv(m, l, x) * t(m * F), i + 1
    return out


def implicit3(phi, a, c, hi, G):
    """Ratio of {phi = 0} about the origin (phi > 0 inside); inf if not star-shaped."""
    U, W = G[:2]
    lo, hi = np.full(len(U), 1e-6), np.full(len(U), hi)
    sg = np.array([phi(t * U)[0] > 0 for t in np.linspace(.01, 1, 40) * hi[0]])
    if not sg[0].all() or sg[-1].any() or (np.diff(sg, axis=0) != 0).sum(0).max() > 1:
        return np.inf
    for _ in range(40):
        m = (lo + hi) / 2
        up = phi(m[:, None] * U)[0] > 0
        lo, hi = np.where(up, m, lo), np.where(up, hi, m)
    X = lo[:, None] * U
    g = phi(X)[1]
    return W @ ((1 + pot(a, c, X)[0])**4 * lo**2 * np.linalg.norm(g, axis=1)
                / np.abs((g * U).sum(1))) / 16


def partitions(s):
    if not s:
        yield []
        return
    for p in partitions(s[1:]):
        yield [(s[0],)] + p
        for i, b in enumerate(p):
            yield p[:i] + [(s[0],) + b] + p[i + 1:]


def clusters(a, c):
    """Best partition with round spheres; then multipoles for the best three partitions."""
    cache = {}

    def block(b):
        if b not in cache:
            i = list(b)
            p = a[i] @ c[i] / a[i].sum()
            cc = c - p
            reach = np.linalg.norm(cc[i], axis=1).max()
            g = lambda r: G3[1] @ (1 + pot(a, cc, r * G3[0])[0])**4 * r * r / 16
            lo = max(1.05 * reach, 1e-3 * a[i].sum())
            t = minimize_scalar(g, bounds=(lo, lo + 2 * a[i].sum()), method="bounded")
            # recomputed on the fine grid, as the sphere may pass close to a puncture
            v = F3[1] @ (1 + pot(a, cc, t.x * F3[0])[0])**4 * t.x**2 / 16
            cache[b] = (v if abs(v - t.fun) < 2e-3 else np.inf, t.x, cc, i)
        return cache[b]
    ps = sorted((p for p in partitions(tuple(range(len(a)))) if 1 < len(p)),
                key=lambda p: sum(block(b)[0] for b in p))
    star = {}

    def deform(b):
        v, r, cc, i = block(b)
        if b not in star:
            fine, coarse, k = star3(a, cc, np.log(r))
            rc = np.linalg.norm(cc[i], axis=1)
            ok = all(t < 1e-9 or np.exp(harmonics_at(x[None] / max(t, 1e-12), k)[0]) > t
                     for x, t in zip(cc[i], rc))
            star[b] = min(v, fine if ok and abs(fine - coarse) < 2e-3 else np.inf)
        return star[b]
    return sum(block(b)[0] for b in ps[0]), min(sum(deform(b) for b in p) for p in ps[:3]), \
        len(min(ps[:3], key=lambda p: sum(deform(b) for b in p)))


def many(task):
    """One, or separate, round spheres; level set; n-focal oval; multipoles. Centre: a fixed p."""
    n, name, a, c, dM = task
    a, c = np.array(a), np.array(c)
    best = None
    mid = (c.max(0) + c.min(0)) / 2
    ball = minimize(lambda p: np.linalg.norm(c - p, axis=1).max(), mid, method="Nelder-Mead").x
    for p in (a @ c, ball):
        cc = c - p
        dmax = np.linalg.norm(cc, axis=1).max()
        U, W = F3[:2]
        s = minimize_scalar(lambda r: W @ (1 + pot(a, cc, r * U)[0])**4 * r * r / 16,
                            bounds=(1.03 * dmax, 1.03 * dmax + 3), method="bounded")
        if best is None or s.fun < best[0]:
            best = (s.fun, s.x, cc, dmax)
    one, R, cc, dmax = best
    own = []
    for i in range(n):
        ci = np.delete(c, i, 0) - c[i]
        b = np.delete(a, i)
        t = minimize_scalar(lambda r: W @ (1 + a[i] / r + pot(b, ci, r * U)[0])**4 * r * r / 16,
                            bounds=(1e-3 * a[i], a[i]), method="bounded")
        own.append((t.fun, t.x))
    D = np.linalg.norm(c[:, None] - c[None], axis=2) + 9 * np.eye(n)
    r = np.array([t[1] for t in own])
    sep = sum(t[0] for t in own) if (r[:, None] + r[None] < D).all() else np.inf

    def level(t, G=G3):
        def phi(X):
            u, g = pot(a, cc, X)
            return u - t, g
        return implicit3(phi, a, cc, 1.05 / t + dmax, G)

    def oval(v, G=G3):
        f = max(v[1], 1e-3) * cc
        def phi(X):
            y = X[:, None] - f[None]
            d2 = (y**2).sum(2)
            return v[0] - np.log(d2).mean(1) / 2, -(y / d2[..., None]).mean(1)
        hit = phi(cc * 1.0001)[0]
        return implicit3(phi, a, cc, np.exp(v[0]) + 2 * dmax, G) if (hit > 0).all() else np.inf
    T = np.geomspace(.5, 1.3, 9)
    lev = min(level(t) for t in T)
    lev = level(T[int(np.argmin([level(t) for t in T]))], F3) if np.isfinite(lev) else np.inf
    e = min(((oval((np.log(R) + j, k)), j, k) for j in (-.1, -.03, .03, .1, .2)
             for k in (.3, .6, .9, 1.1)), key=lambda t: t[0])
    ov = oval((np.log(R) + e[1], e[2]), F3) if np.isfinite(e[0]) else np.inf
    fine, coarse, k = star3(a, cc, np.log(R))
    rc = np.linalg.norm(cc, axis=1)
    inside = all(ri < 1e-9 or np.exp(harmonics_at((ci / max(ri, 1e-12))[None], k)[0]) > ri
                 for ci, ri in zip(cc, rc))
    mp = fine if inside and abs(fine - coarse) < 2e-3 else np.inf
    low = sum(a[i]**2 * a[j] / (a[i] + 27 / 16 * np.linalg.norm(c[i] - c[j]))
              for i in range(n) for j in range(n))
    cr, cm, blocks = clusters(a, c)
    v = dict(one_sphere=one, own_spheres=sep, levels=lev, cassini=ov, multipole=mp,
             clusters_round=cr, clusters_multipole=cm)
    assert low <= min(v.values()) + 1e-6, (v, low)
    return dict(n=n, masses=name, alpha=a.tolist(), d_over_M=dM, blocks=blocks,
                optimised=float(min(v.values())), lower_bound=float(low),
                **{k: float(t) if np.isfinite(t) else None for k, t in v.items()})


def layout(n):
    o = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1.]])
    if n == 5:
        t = 2 * np.pi * np.arange(3) / 3
        c = np.r_[np.c_[np.cos(t), np.sin(t), 0 * t], [[0, 0, 2**.5], [0, 0, -2**.5]]]
    else:
        c = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1.]])[:n] if n < 5 else o
    return c / np.linalg.norm(c[:, None] - c[None], axis=2)[np.triu_indices(n, 1)].min()


# ------------------------------------------------------------------------ the proved bounds
def mean_bound(A, b, e, q):
    return A**4 + 4 * A**3 * b * e + 3 * A**2 * b**2 * (e * e + q) + 4 * A * b**3 * e * q \
        + b**4 * q * q


def proved_two(dM):
    """Constant for two holes from conformalSphereArea_enclosing_le, best radius (S = 1)."""
    if dM >= M3_NEW:
        return 1.
    f = lambda r: r * r * mean_bound(1, 1, 1 / r, 1 / (r * r - dM * dM)) / 16
    return minimize_scalar(f, bounds=(dM + .05, 4), method="bounded").fun**.5


def check_proofs():
    x = np.linspace(0, 1, 200001)
    w = (9 - 4 * x) / 5
    g = x**2 / (16 * w**2) * mean_bound(1 + w, 1 - x, 50 / 61, w**2 / (1.22**2 * w**2 - x**2))
    y = x[x <= .5]
    p = y**2 * (3.315 - 2.95 * y + .64 * y**2)
    gap = float((p - g[:len(y)]).min()), float((1 - p - g[::-1][:len(y)]).min())
    assert min(gap) > -1e-12, gap
    c = 1.4 * mean_bound(1, 1, 1 / 1.4, 1 / (1.4**2 - .61**2))**.5 / 4
    assert C_ANY < c < C_TWO
    d = np.linspace(1e-3, M3_NEW, 300)
    t = np.array([proved_two(v) for v in d])
    assert (t <= np.sqrt(1 + d * d) + 1e-12).all() and t[:-1].max() < C_TWO
    return dict(min_gap_small=gap[0], min_gap_large=gap[1], two_hole_constant=c)


def main():
    proofs = check_proofs()
    DM = np.r_[.02, .05, np.arange(.1, .96, .05), np.arange(.56, .6, .01), .61, M3, 1.1]
    DM = np.unique(np.round(DM, 6))
    RATIO = np.sort(np.r_[np.geomspace(.01, 1, 11), .25])
    grid = [(r / (1 + r), float(d), False) for r in RATIO for d in DM]
    show = [(q, d, True) for q in (.5, .2) for d in (.2, .45, .58, .8)]
    rng = np.random.default_rng(1)
    tasks = []
    for n in range(2, 7):
        for dM in (.01, .1, .2, .3, .45, .6, M3):
            for name in ("equal", "one dominant", "random"):
                a = np.full(n, 1 / n)
                if name == "one dominant":
                    a = np.r_[.8, np.full(n - 1, .2 / (n - 1))]
                c = layout(n)
                if name == "random":
                    a, c = rng.dirichlet(np.ones(n)), rng.normal(size=(n, 3))
                    c /= np.linalg.norm(c[:, None] - c[None], axis=2)[np.triu_indices(n, 1)].min()
                tasks.append((n, name, a.tolist(), (2 * dM * c).tolist(), dM))
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        two = pool.map_async(two_holes, grid + show, chunksize=4)
        nh = pool.map(many, tasks, chunksize=2)
        two = two.get()
    shapes, two = two[len(grid):], two[:len(grid)]
    # quoted in the docs; all of these are areas of explicit surfaces
    top = max(two + nh, key=lambda t: t["optimised"])
    summary = dict(proofs=proofs, two_hole_cases=len(two), many_hole_cases=len(nh),
                   largest_optimised_constant=top["optimised"]**.5,
                   largest_two_hole_constant=max(t["optimised"] for t in two)**.5,
                   largest_two_hole_round=max(t["spheres"] for t in two)**.5)
    by_n = []
    for n in range(2, 7):
        s = [t for t in nh if t["n"] == n]
        rnd = [min(t[k] for k in ("one_sphere", "own_spheres", "clusters_round") if t[k])
               for t in s]
        by_n.append(dict(n=n, cases=len(s), round=max(rnd)**.5,
                         optimised=max(t["optimised"] for t in s)**.5,
                         above_one=sum(t["optimised"] > 1 + 1e-4 for t in s),
                         multipole_wins=sum(
                             t["optimised"] in (t["multipole"], t["clusters_multipole"])
                             for t in s)))
    summary["by_n"] = by_n
    os.makedirs("benchmarks", exist_ok=True)
    json.dump(dict(summary=summary, two_holes=two, shapes=shapes, many_holes=nh),
              open("benchmarks/optimal_surfaces.json", "w"), indent=1)
    print(json.dumps(summary, indent=1))
    worst = max(t["spheres"] for t in two)**.5
    assert worst < C_TWO, worst
    bad = [t for t in two + nh if t["optimised"] > 1 + 1e-4]
    for t in bad:
        print("above 1 in every class tried:", {k: v for k, v in t.items() if k != "alpha"})
    return len(two), len(nh), bad


if __name__ == "__main__":
    a, b, bad = main()
    print(f"[{'FAIL' if bad else 'PASS'}] {a} two-hole and {b} many-hole cases; "
          f"{len(bad)} without a surface of ratio <= 1")
    raise SystemExit(bool(bad))
