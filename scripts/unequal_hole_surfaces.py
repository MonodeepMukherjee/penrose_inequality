#!/usr/bin/env python3
"""Two holes of unequal mass: which enclosing surfaces have area at most 16 pi M^2?

Numerics only, not a proof. Units: M = 2, so the horizon of one hole of mass M is the unit
sphere. The holes are at 0 (mass share 1 - q) and 2a (share q <= 1/2), with a = d/M.
Each value is an area divided by 16 pi M^2. For d >= 0.61 M the sharp bound is a theorem (M8).

  ellipsoid  best ellipsoid of revolution around both holes, centre free on the axis
  explicit   half-axes 1 + 2.6 q(1-q) a^2, 1 - 1.5 q(1-q) a^2, centred at the centre of mass
  egg        best surface r = exp(sum_{l<=LMAX} c_l P_l(cos t)) about a free centre
  separate   best pair of disjoint spheres centred at the holes
"""
import json
import os
import sys
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from scipy.optimize import brentq, minimize

LMAX = 14
T, W = np.polynomial.legendre.leggauss(300)
Leg = np.polynomial.legendre.Legendre
V = np.array([Leg.basis(k)(T) for k in range(LMAX + 1)])
D = np.array([Leg.basis(k).deriv()(T) * np.ones_like(T) for k in range(LMAX + 1)])
T2, W2 = np.polynomial.legendre.leggauss(1200)
V2 = np.array([Leg.basis(k)(T2) for k in range(LMAX + 1)])
D2 = np.array([Leg.basis(k).deriv()(T2) * np.ones_like(T2) for k in range(LMAX + 1)])


def psi(rho2, z, q, a):
    return 1 + (1 - q) / np.sqrt(rho2 + z * z) + q / np.sqrt(rho2 + (z - 2 * a) ** 2)


def ellipsoid_area(p, q, a, t=T, w=W):
    P, B, c = p
    if P <= 0 or B <= 0 or c + P <= 2 * a or c - P >= 0:
        return 9.0
    z = c + P * t
    el = B * np.sqrt(P * P * (1 - t * t) + B * B * t * t)
    return float((w * psi(B * B * (1 - t * t), z, q, a) ** 4 * el).sum() / 32)


def explicit(q, a):
    m = q * (1 - q) * a * a
    return ellipsoid_area((1 + 2.6 * m, 1 - 1.5 * m, 2 * a * q), q, a, T2, W2)


def best_ellipsoid(q, a):
    o = dict(xatol=1e-9, fatol=1e-14, maxiter=1500)
    starts = ([1 + a * a, 1, 2 * a * q], [max(1, a + .55) + .05, .95, a])
    r = min((minimize(ellipsoid_area, s, args=(q, a), method="Nelder-Mead", options=o)
             for s in starts), key=lambda r: r.fun)
    return ellipsoid_area(r.x, q, a, T2, W2)


def egg_area(p, q, a, t=T, w=W, v=V, d=D):
    lr = p[1:] @ v
    if np.abs(lr).max() > 2 or p[0] + np.exp(p[1:].sum()) <= 2 * a:
        return 9.0
    r, rt = np.exp(lr), p[1:] @ d
    z = p[0] + r * t
    el = r * r * np.sqrt(1 + (1 - t * t) * rt * rt)
    return float((w * psi(r * r * (1 - t * t), z, q, a) ** 4 * el).sum() / 32)


def best_egg(q, a):
    best = 9.0
    for c, grow in ((2 * a * q, .02), (a * .5, .05), (a * .8, .1)):
        x = np.zeros(LMAX + 2)
        x[0], x[1] = c, np.log(max(1, 2 * a - c + grow))
        for _ in range(2):
            x = minimize(egg_area, x, args=(q, a), method="BFGS", options=dict(gtol=1e-9)).x
        # finer quadrature for the reported value
        best = min(best, egg_area(x, q, a, T2, W2, V2, D2))
    return best


def best_separate(q, a):
    d = 2 * a

    def one(r, m, o):
        return (W * (1 + m / r + o / np.sqrt(r * r + d * d - 2 * r * d * T)) ** 4).sum() * r * r / 32

    def f(p):
        r, s = np.abs(p)
        return 9.0 if r + s >= d or min(r, s) < 1e-9 else one(r, 1 - q, q) + one(s, q, 1 - q)

    o = dict(xatol=1e-9, fatol=1e-13, maxiter=800)
    return float(min(minimize(f, [x * d, y * d], method="Nelder-Mead", options=o).fun
                     for x, y in ((.8, .05), (.5, .3), (.6, .1), (.97, .01))))


def row(x):
    q, a = x
    return dict(light_share=q, d_over_M=a, ellipsoid=best_ellipsoid(q, a),
                explicit=explicit(q, a), egg=best_egg(q, a), separate=best_separate(q, a))


def ellipsoid_limit(q):
    """Largest grid a <= 0.61 up to which the best ellipsoid works at every grid point."""
    last = 0.0
    for a in np.arange(.04, .6101, .01):
        if best_ellipsoid(q, a) >= 1:
            return q, last
        last = round(float(a), 2)
    return q, last


def worst_ellipsoid(q):
    return max(best_ellipsoid(q, a) - 1 for a in np.arange(.2, .6101, .01))


def main():
    qs = (.005, .01, .03, .05, .1, .15, .2, .25, .3, .4, .5)
    grid = [(q, a) for q in qs for a in (.1, .2, .3, .4, .45, .48, .5, .52, .55, .58, .61)]
    with Pool(os.cpu_count()) as pool:
        rows = pool.map_async(row, grid, chunksize=1)
        lim = pool.map_async(ellipsoid_limit, qs)
        rows, lim = rows.get(), lim.get()
    q_all = brentq(worst_ellipsoid, .15, .35, xtol=1e-4)
    q_exp = brentq(lambda q: max(explicit(q, a) - 1 for a in np.arange(.02, .6101, .01)), .1, .5)
    gaps = [r for r in rows if min(r["egg"], r["separate"], r["ellipsoid"]) >= 1]
    for r in rows:
        print("q {light_share:<5} d/M {d_over_M:<4} ellipsoid {ellipsoid:.7f} explicit {explicit:.7f}"
              " egg {egg:.7f} separate {separate:.6f}".format(**r))
    print("ellipsoid works up to d/M =", dict(lim))
    print(f"ellipsoid works at every d <= 0.61 M from light share {q_all:.4f}; explicit: {q_exp:.4f}")
    with open("benchmarks/unequal_hole_surfaces.json", "w") as f:
        json.dump(dict(rows=rows, ellipsoid_limit=dict(lim), ellipsoid_share=q_all,
                       explicit_share=q_exp, uncovered=len(gaps)), f, indent=1)
        f.write("\n")
    print(f"[{'FAIL' if gaps else 'PASS'}] {len(rows) - len(gaps)} of {len(rows)} cases have an egg, an"
          " ellipsoid or two spheres of area < 16 pi M^2")
    for r in gaps:
        print("  none found:", r)
    return bool(gaps)


if __name__ == "__main__":
    sys.exit(main())
