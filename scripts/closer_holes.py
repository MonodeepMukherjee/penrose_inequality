"""Brill-Lindquist holes at distance >= sqrt(2) S = M/sqrt(2): area of explicit spheres.

psi = 1 + sum a_i/|x - c_i|, S = sum a_i = 1, M = 2S, target 64 pi S^2 = 16 pi M^2. The sphere
about c_i has radius a_i/(1 + h_i), h_i = (S - a_i)/sqrt(2S^2 - a_i^2). Checked separately:
(a) the mean of |c + rw - c'|^-4 over the unit sphere is (d^2 - r^2)^-2;
(b) sum x_i^2 (1 + h(x_i))^2 <= 1 on the simplex, and its failure for any smaller distance;
(c) true areas of the spheres in 3D against the proof's bound;
(d) two holes: the distance at which each argument stops working.
All ratios are area / (16 pi M^2). Numerical evidence, not a proof.
"""
import json
import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar

rng = np.random.default_rng(0)
R2 = 2**.5


def h(x, D=R2):
    return (1 - x) / np.sqrt(D * D - x * x)


def bound(x, D=R2):
    return np.sum((x * (1 + h(x, D)))**2, axis=-1)


# (a) the mean identity ----------------------------------------------------------------------
GX, GW = np.polynomial.legendre.leggauss(400)
err = 0
for r in (.05, .3, .7, .9):
    m = GW @ (1 + r * r - 2 * r * GX)**-2. / 2
    err = max(err, abs(m * (1 - r * r)**2 - 1))
assert err < 1e-10, err

# (b) the algebraic inequality ---------------------------------------------------------------
alg = []
for n in range(2, 9):
    top = away = 0
    for conc in (.03, .1, .3, 1, 3, 10):
        x = rng.dirichlet(np.full(n, conc), 40000)
        F = bound(x)
        top = max(top, float(F.max()))
        away = max(away, float(F[x.max(1) < .9].max(initial=0)))

    def neg(t):
        e = np.exp(t - t.max())
        return -bound(e / e.sum())
    for _ in range(12):
        s = minimize(neg, rng.normal(0, 2, n), method="Nelder-Mead",
                     options=dict(maxiter=600, xatol=1e-10, fatol=1e-15))
        top = max(top, -s.fun)
    alg.append(dict(n=n, max_found=top, max_found_all_x_below_0_9=away,
                    equal_masses=float(bound(np.full(n, 1 / n)))))
    assert top <= 1 + 1e-12 and away < 1, (n, top, away)
# f(x)/x increases on [0, 1/2], so masses below the largest may be merged; then check n = 2
y = np.linspace(1e-6, .5, 100001)
assert (np.diff(y * (1 + h(y))**2) > 0).all()
y = np.geomspace(1e-5, .5, 100001)
gap = (1 - bound(np.stack([y, 1 - y], -1))) / y**2
assert gap.min() > 0
# any smaller distance breaks this bound (near one dominant mass), so sqrt(2) is its limit
t = np.geomspace(1e-5, .5, 4001)
below = {str(D): float(bound(np.stack([t, 1 - t], -1), D).max()) for D in (1.41, 1.4, 1.35, 1.3)}
assert min(below.values()) > 1

# (c) true areas in 3D -----------------------------------------------------------------------
NT, NP = 44, 88
ct, wt = np.polynomial.legendre.leggauss(NT)
ph = 2 * np.pi * np.arange(NP) / NP
st = np.sqrt(1 - ct**2)
W = np.stack([np.outer(st, np.cos(ph)), np.outer(st, np.sin(ph)), np.outer(ct, 1 + 0 * ph)], -1)
W, wq = W.reshape(-1, 3), np.repeat(wt, NP) / (2 * NP)


def true_ratio(c, a, r):
    tot = 0
    for ci, ri in zip(c, r):
        X = ci + ri * W
        psi = 1 + sum(aj / np.linalg.norm(X - cj, axis=1) for aj, cj in zip(a, c))
        tot += ri**2 * (wq @ psi**4) / 16
    return tot


def layout(kind, n):
    if kind == "line":
        return np.outer(np.arange(n), [.6, 0, .8])
    if kind == "regular":                   # segment, triangle, tetrahedron, bipyramid, octahedron
        o = np.array([[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1.]])
        tet = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1.]])
        if n == 5:
            an = 2 * np.pi * np.arange(3) / 3
            return np.r_[np.c_[np.cos(an), np.sin(an), 0 * an], [[0, 0, R2], [0, 0, -R2]]]
        return tet[:n] if n <= 4 else o
    if kind == "clustered":                   # two tight groups
        return rng.normal(size=(n, 3)) + 6 * (np.arange(n) % 2)[:, None]
    if kind == "surrounded":                  # the others at equal distance from the first hole
        v = rng.normal(size=(n, 3)); v /= np.linalg.norm(v, axis=1)[:, None]; v[0] = 0
        return v
    return rng.uniform(size=(n, 3))


def masses(kind, n):
    if kind == "equal":
        return np.full(n, 1 / n)
    if kind == "extreme":
        a = 10**rng.uniform(-5, 0, n); a[0] = 1 + 10**rng.uniform(0, 2)
        return a / a.sum()
    return rng.dirichlet(np.full(n, {"flat": 1, "skew": .3}[kind]))


three_d, tight = [], 0
for n in range(2, 7):
    for lk in ("line", "regular", "clustered", "surrounded", "random"):
        for mk in ("equal", "flat", "skew", "extreme"):
            best = None
            for _ in range(1 if mk == "equal" and lk in ("line", "regular") else 9):
                c, a = layout(lk, n), masses(mk, n)
                d = np.linalg.norm(c[:, None] - c[None], axis=2)[np.triu_indices(n, 1)].min()
                c = c * R2 / d
                r = a / (1 + h(a))
                A, B = true_ratio(c, a, r), bound(a)
                assert A <= B * (1 + 1e-11) and B <= 1 + 1e-12, (n, lk, mk, A, B)
                assert np.sort(r)[-2:].sum() < R2
                tight = max(tight, A / B)
                if best is None or A > best["ratio"]:
                    best = dict(n=n, layout=lk, masses=mk, ratio=A, bound=float(B),
                                largest_mass=a.max())
            three_d.append(best)


# (d) two holes ------------------------------------------------------------------------------
def sphere(a, b, r, d):
    """Exact area/(16 pi M^2) of the sphere of radius r about a, with mass b at distance d."""
    A = 1 + a / r
    m = (1, 1 / d, np.log((d + r) / (d - r)) / (2 * d * r), 1 / (d * (d * d - r * r)),
         1 / (d * d - r * r)**2)
    return r * r * sum(k * A**(4 - j) * b**j * m[j] for j, k in enumerate((1, 4, 6, 4, 1))) / 16


def optimal(q, d):
    """Best radii, kept disjoint."""
    def one(a, b):
        s = minimize_scalar(lambda r: sphere(a, b, r, d), bounds=(1e-4 * a, min(a, .999 * d)),
                            method="bounded", options=dict(xatol=1e-12))
        return s.fun, s.x
    (A1, r1), (A2, r2) = one(q, 1 - q), one(1 - q, q)
    return (A1 + A2, r1, r2) if r1 + r2 < d else (np.inf, r1, r2)


NL = 40
PX, PW = np.polynomial.legendre.leggauss(160)
I = np.eye(NL)
P = np.array([np.polynomial.legendre.legval(PX, I[l]) for l in range(NL)])
DP = np.array([np.polynomial.legendre.legval(PX, np.polynomial.legendre.legder(I[l]))
               for l in range(NL)])


def star(a, b, d, r0):
    """Least area among star-shaped surfaces about a; also its reach towards the other hole."""
    def f(c):
        w, dw = np.clip(c @ P, -12, 3), c @ DP
        r = np.exp(w)
        d2 = r * r - 2 * r * d * PX + d * d
        psi, dpsi = 1 + a / r + b / np.sqrt(d2), -a / r**2 - b * (r - d * PX) / d2**1.5
        s = np.sqrt(1 + (1 - PX**2) * dw**2)
        g = (4 * psi**3 * dpsi * r + 2 * psi**4) * r * r * s
        gd = psi**4 * r * r * (1 - PX**2) * dw / s
        return PW @ (psi**4 * r * r * s) / 32, (P @ (PW * g) + DP @ (PW * gd)) / 32
    s = minimize(f, np.log(r0) * I[0], jac=True, method="BFGS", options=dict(gtol=1e-9))
    return s.fun, np.exp(s.x.sum())


def deformed(q, d):
    _, r1, r2 = optimal(q, d)
    (A1, t1), (A2, t2) = star(q, 1 - q, d, r1), star(1 - q, q, d, r2)
    return A1 + A2 if t1 + t2 < d else np.inf


def last_bad(f, lo, hi=3.2, n=140):
    """Largest D in [lo, hi] with f(D) = 1, or None if f < 1 throughout."""
    D = np.linspace(hi, lo, n)
    for p, c in zip(D, D[1:]):
        if f(c) > 1:
            return brentq(lambda z: min(f(z), 9) - 1, c, p, xtol=1e-10)
    return None


def half(z):
    return None if z is None else z / 2          # D = d/S, and d/M = D/2


# the exact two-hole area agrees with the 3D quadrature
q, d = .3, 1.45
a = np.array([q, 1 - q]); r = a / (1 + h(a))
ex = sphere(q, 1 - q, r[0], d) + sphere(1 - q, q, r[1], d)
assert abs(ex - true_ratio(np.array([[0, 0, 0], [0, 0, d]]), a, r)) < 1e-11

two = []
for q in (.001, .01, .02, .05, .1, .15, .2, .25, .3, .35, .4, .45, .5):
    a = np.array([q, 1 - q])
    iii = last_bad(lambda D: bound(a, D), 1.0001)
    iv = last_bad(lambda D: optimal(q, D)[0], .9)
    v = last_bad(lambda D: deformed(q, D), .9, 1.6, 40)
    two.append(dict(q=q, old_theorem=1.5, new_theorem=R2 / 2, bound_any_distance=half(iii),
                    best_spheres=half(iv), best_star_surfaces=half(v)))
    assert iii <= R2 + 1e-9 and iv <= iii + 1e-9 and v <= iv + 1e-9, two[-1]

curve = []
for dM in np.r_[np.arange(.52, 1, .02), np.arange(1, 3.01, .05)]:
    D, a = 2 * dM, np.array([.5, .5])
    o = optimal(.5, D)[0]
    old = 2 * sphere(.5, .5, .5, D)
    new = 2 * sphere(.5, .5, .5 / (1 + h(.5)), D)
    oldb = .5 * (1 + .5 / (2 * (D - .5)))**4     # the old proof's bound, sup of psi
    b = (2 + h(.5) + h(.5, D))**4 / (1 + h(.5))**2 / 32            # same radii, L4 estimate at D
    curve.append(dict(d_over_M=round(float(dM), 4), old_radii=old, new_radii=new,
                      optimised_radii=o if np.isfinite(o) else None, old_bound=oldb, new_bound=b,
                      bound_radii_fitted_to_d=float(bound(a, D))))
    assert o <= min(old, new) + 1e-12 and old <= oldb + 1e-12
    assert new <= b + 1e-12

assert abs(two[-1]["best_spheres"] - .6075) < 1e-3, two[-1]          # quoted in the docs
assert abs(two[-1]["best_star_surfaces"] - .6035) < 1e-3, two[-1]
json.dump(dict(l4_identity_max_rel_error=err, algebraic=alg, two_mass_min_gap=gap.min(),
               max_bound_below_sqrt2=below, three_d=three_d, max_area_over_bound=tight,
               two_holes=two, equal_mass_curve=curve),
          open("benchmarks/closer_holes.json", "w"), indent=1)
print(f"L4 identity error {err:.1e}; (1 - sum)/q^2 >= {gap.min():.4f}; below sqrt2: {below}")
for t in alg:
    print(t)
w = max(three_d, key=lambda t: t["ratio"])
print("largest true area", w, "largest area/bound", tight)
print("q      bound   spheres  star surfaces   (least d/M; old 1.5, new 0.7071)")
for t in two:
    print("{q:<6} {bound_any_distance:.5f} {best_spheres:.5f} {best_star_surfaces:.5f}".format(**t))
print(f"[PASS] {len(three_d)} families of 3D configurations, all areas <= bound <= 1")
