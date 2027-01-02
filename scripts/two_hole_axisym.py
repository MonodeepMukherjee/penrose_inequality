"""Least enclosing area of two equal Brill-Lindquist holes, as a function of their distance d.

Data: psi = 1 + a/|x - c_1| + a/|x - c_2|, a = 1/4, so M = 1 and lengths are in units of M. All
areas are divided by 16 pi M^2. Two candidates are computed:
  common    one minimal sphere around both punctures, symmetric under z -> -z;
  separate  two mirror-image minimal spheres, one around each puncture.
The reported area is the smaller one. Method 1 shoots the geodesic ODE of the half plane (DOP853).
Method 2 is a Legendre-Galerkin Newton solver for r(theta), with its own area quadrature.

Checks (exit status 1 if one fails): the methods agree, both are stable under refinement, every
area lies between 1/2 (calibration) and 1 (Penrose), the reported surface is stable under
axisymmetric variations, scans find no further shooting solutions, the far-field formula holds.
Also found: the crossover distance, and the fold where the common surface ceases to exist.

Not proved: this is floating point, not interval arithmetic. The scans are finite. Stability is
tested only on axisymmetric modes. Why these two candidates suffice is an argument on paper.
K = 0 data only, where Bray (2001) proved the sharp inequality.
"""
import json
import math
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from numpy.polynomial import legendre as L
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar, root

A0 = .25
NORM = 16 * math.pi
PI = math.pi


# Method 1: shooting -----------------------------------------------------------------------------
def shoot(z0, d, up, stop, tol=1e-12, path=False):
    """Leave the axis at height z0 at a right angle, with outward normal up (+1) or down (-1).

    Unknowns (rho, z, phi, area), tangent (cos phi, up sin phi). Returns the state at z = stop,
    or None if the curve first comes back to the axis, turns away, or runs off.
    """
    b = d / 2

    def rhs(s, y):
        q, z, f = y[0], y[1], y[2]
        sn, cs = math.sin(f), math.cos(f)
        r1, r2 = math.hypot(q, z - b), math.hypot(q, z + b)
        u1, u2 = A0 / r1**3, A0 / r2**3
        p = 1 + A0 / r1 + A0 / r2
        pn = -((u1 + u2) * q * -sn + (u1 * (z - b) + u2 * (z + b)) * cs * up)
        return [cs, up * sn, -sn / q + 4 * pn / p, 2 * PI * q * p**4 / NORM]

    def hit(s, y):
        return y[1] - stop

    def axis(s, y):
        return y[0] - 1e-5

    hit.terminal = axis.terminal = True
    axis.direction = -1
    e = 1e-4
    t1, t2 = z0 - b, z0 + b
    p = 1 + A0 / abs(t1) + A0 / abs(t2)
    k = -2 * up * A0 * (t1 / abs(t1)**3 + t2 / abs(t2)**3) / p
    y0 = [e, z0 + up * k * e * e / 2, k * e, PI * e * e * p**4 / NORM]
    s = solve_ivp(rhs, (0, 12), y0, method="DOP853", rtol=tol, atol=tol * .01,
                  events=(hit, axis))
    if path:
        return s.y
    return s.y_events[0][0] if len(s.y_events[0]) else None


def common_defect(z0, d, tol=1e-12):
    y = shoot(z0, d, 1, 0., tol)
    return math.nan if y is None else y[2] + PI / 2


def scan(f, xs):
    """Roots of f bracketed on the grid; a local minimum above zero is refined before giving up."""
    xs, v = list(xs), [f(x) for x in xs]
    for i in range(len(xs) - 2, 0, -1):
        if 0 < v[i] < min(v[i - 1], v[i + 1], .1):
            m = minimize_scalar(f, bounds=(xs[i - 1], xs[i + 1]), method="bounded",
                                options={"xatol": 1e-7})
            if m.fun < 0:
                k = i if m.x < xs[i] else i + 1
                xs.insert(k, m.x)
                v.insert(k, m.fun)
    zs = [brentq(f, xs[i], xs[i + 1], xtol=1e-14, rtol=1e-14) for i in range(len(xs) - 1)
          if v[i] * v[i + 1] < 0]
    return [z for z in zs if abs(f(z)) < 1e-6]


def common(d, n=45, tol=1e-12):
    """All symmetric common minimal spheres found: list of (area, top height)."""
    xs = d / 2 + np.append(np.linspace(.14, .5, n), [.6, .8, 1.1, 1.5])
    return sorted((2 * shoot(z, d, 1, 0., tol)[3], z)
                  for z in scan(lambda z: common_defect(z, d, tol), xs))


def separate(d, guess=None, tol=1e-12):
    """Both mirror spheres: (area, top offset, bottom offset), by matching in the plane z = d/2."""
    b = d / 2

    def f(x):
        t, u = shoot(b + x[0], d, 1, b, tol), shoot(b - x[1], d, -1, b, tol)
        if t is None or u is None:
            return [9., 9.]
        return [t[0] - u[0], t[2] + u[2] + PI]

    if guess is None:
        c = galerkin(d, "separate", 24)[1]
        guess = [L.legval(1., c), L.legval(-1., c)]
    x = root(f, guess, tol=1e-12).x
    t, u = shoot(b + x[0], d, 1, b, tol), shoot(b - x[1], d, -1, b, tol)
    return 2 * (t[3] + u[3]), x[0], x[1], max(map(abs, f(x)))


def separate_count(d, n=45):
    """Number of crossings, in the (rho, phi) plane, of the top and bottom shooting families."""
    b = d / 2

    def fam(sgn, hi):
        out = []
        for x in np.geomspace(.01, hi, n):
            y = shoot(b + sgn * x, d, sgn, b, 1e-8)
            out.append((math.nan,) * 2 if y is None else
                       (y[0], y[2] if sgn > 0 else -PI - y[2]))
        return np.array(out)

    P, Q = fam(1, 1.5), fam(-1, .999 * b)
    p, dp = P[:-1, None], np.diff(P, axis=0)[:, None]
    q, dq = Q[None, :-1], np.diff(Q, axis=0)[None]
    w = q - p
    den = dp[..., 0] * dq[..., 1] - dp[..., 1] * dq[..., 0]
    with np.errstate(all="ignore"):
        s = (w[..., 0] * dq[..., 1] - w[..., 1] * dq[..., 0]) / den
        t = (w[..., 0] * dp[..., 1] - w[..., 1] * dp[..., 0]) / den
        return int(np.sum((s >= 0) & (s < 1) & (t >= 0) & (t < 1)))


# Method 2: Galerkin -----------------------------------------------------------------------------
def galerkin(d, kind, N, top=None, iters=60):
    """Critical point of the area of r(x) = sum c_k P_k(x), x = cos theta.

    Returns area, c, lowest eigenvalue of the Hessian, residual. If top is given, Newton starts
    from the curve shot from that height; otherwise from a round sphere.
    """
    ctr = d / 2 if kind == "separate" else 0.
    x, w = L.leggauss(4 * N + 40)
    ks = range(0, 2 * N, 2) if kind == "common" else range(N)
    V = L.legvander(x, 2 * N)[:, list(ks)]
    D = np.stack([L.legval(x, L.legder(np.eye(2 * N)[k])) if k else 0 * x for k in ks], 1)
    sx = 1 - x * x
    mult = (2 if kind == "separate" else 1) * 2 * PI / NORM

    def jet(c):
        r, q = V @ c, D @ c
        P, P1, P2 = 1., 0., 0.
        for e in (d / 2 - ctr, -d / 2 - ctr):
            R = np.sqrt(r * r - 2 * r * e * x + e * e)
            g = r - e * x
            P, P1 = P + A0 / R, P1 - A0 * g / R**3
            P2 = P2 - A0 / R**3 + 3 * A0 * g * g / R**5
        # integrand G = F(r) T, with F = psi^4 r and T = sqrt(r^2 + sin^2 r_x^2)
        F, F1 = P**4 * r, 4 * P**3 * P1 * r + P**4
        F2 = (12 * P**2 * P1**2 + 4 * P**3 * P2) * r + 8 * P**3 * P1
        T = np.sqrt(r * r + sx * q * q)
        Tr, Tq = r / T, sx * q / T
        Trr, Tqq, Trq = sx * q * q / T**3, sx * r * r / T**3, -sx * r * q / T**3
        W = w * mult
        area = np.sum(W * F * T)
        grad = V.T @ (W * (F1 * T + F * Tr)) + D.T @ (W * F * Tq)
        X = (V.T * (W * (F1 * Tq + F * Trq))) @ D
        H = ((V.T * (W * (F2 * T + 2 * F1 * Tr + F * Trr))) @ V + X + X.T
             + (D.T * (W * F * Tqq)) @ D)
        return area, grad, H, r

    c = np.zeros(N)
    c[0] = A0 / (1 + A0 / d) if kind == "separate" else .5
    if top is not None:
        q, z = shoot(top, d, 1, 0., 1e-9, True)[:2]
        rr = np.hypot(q, z)
        r0 = np.interp(np.abs(x), (z / rr)[::-1], rr[::-1])
        c[:12] = np.linalg.lstsq(V[:, :12] * np.sqrt(w)[:, None], r0 * np.sqrt(w), None)[0]
    area, g, H, r = jet(c)
    for _ in range(iters):
        ew, ev = np.linalg.eigh(H)
        step = -ev @ ((ev.T @ g) / np.maximum(np.abs(ew), 1e-9))
        t = 1.
        while t > 1e-6:
            new = jet(c + t * step)
            if new[3].min() > 0 and new[0] <= area + 1e-14:
                break
            t /= 2
        c = c + t * step
        area, g, H, r = jet(c)
        if np.abs(t * step).max() < 1e-13:
            break
    S = (V.T * w) @ V
    low = np.linalg.eigvalsh(np.linalg.solve(np.linalg.cholesky(S), np.linalg.solve(
        np.linalg.cholesky(S), H).T))[0]
    return area, c, low, np.abs(g).max()


def main():
    bad = []

    def check(ok, msg):
        if not ok:
            bad.append(msg)

    # special distances, each at two tolerances
    def fold(tol):
        """The d at which the least shooting defect over z0 rises through zero."""
        def low(d):
            return minimize_scalar(lambda z: common_defect(z, d, tol), bounds=(.61, .655),
                                   method="bounded", options={"xatol": 1e-7})
        d = brentq(lambda d: low(d).fun, .755, .775, xtol=1e-11)
        return d, low(d).x

    def cross(tol):
        f = lambda d: common(d, 20, tol)[0][0] - separate(d, tol=tol)[0]
        return brentq(f, .5, .7, xtol=1e-11)

    dc, zc = fold(1e-12)
    dc2 = fold(1e-9)[0]
    dx, dx2 = cross(1e-12), cross(1e-9)
    ax = separate(dx)[0]
    check(abs(dc - dc2) < 1e-6 and abs(dx - dx2) < 1e-7, "special distances not converged")
    check(common(dc - 1e-4) != [] and common(dc + 1e-4) == [], "fold location")
    # independent value of the crossover
    g = [galerkin(dx, k, 40)[0] for k in ("common", "separate")]
    check(abs(g[0] - g[1]) < 1e-9, f"crossover, Galerkin: {g}")

    rows = []
    ds = [.05, .1, .2, .3, .4, .5, .55, .6, dx, .65, .7, .75, .76, dc, .8, .9, 1, 1.25, 1.5, 2, 3,
          5, 10, 20]
    for d in sorted(ds):
        com = common(d) if d < dc - 1e-6 else []
        sep = separate(d)
        errs = [abs(sep[0] - separate(d, sep[1:3], 1e-9)[0])]
        s1, s2 = galerkin(d, "separate", 24), galerkin(d, "separate", 40)
        errs += [abs(s2[0] - sep[0]), abs(s1[0] - s2[0])]
        check(sep[3] < 1e-8, f"match d={d}: {sep[3]}")
        check(s2[2] > 0, f"separate unstable d={d}")
        row = {"d_over_M": d, "separate": sep[0], "common": None, "inner_common": None}
        if com:
            c1, c2 = (galerkin(d, "common", n, com[0][1]) for n in (28, 44))
            errs += [abs(c2[0] - com[0][0]), abs(c1[0] - c2[0])]
            check(c2[2] > 0, f"common unstable d={d}")
            row["common"] = com[0][0]
            row["inner_common"] = com[1][0] if len(com) > 1 else None
            check(len(com) <= 2, f"{len(com)} common surfaces at d={d}")
        area = min(sep[0], com[0][0]) if com else sep[0]
        row["area"] = area
        row["type"] = ("common = separate" if abs(d - dx) < 1e-9 else
                       "common" if com and com[0][0] < sep[0] else "separate")
        row["error"] = max(errs)
        check(row["error"] < 1e-8, f"error d={d}: {errs}")
        check(.5 < area < 1, f"bounds d={d}")
        row["separate_solutions"] = separate_count(d)
        check(row["separate_solutions"] == 1, f"separate count {d}")
        if d >= 5:
            far = (1 + A0 / d)**2 / 2
            row["far_field_gap"] = abs(area - far)
            check(abs(area - far) < 1 / d**4, f"far field d={d}: {area - far}")
        rows.append(row)
        print(f"d/M {d:9.6f}  A/16piM^2 {area:.10f}  {row['type']:17s} sep {sep[0]:.8f} "
              f"com {row['common'] or math.nan:.8f} inner {row['inner_common'] or math.nan:.8f} "
              f"err {row['error']:.0e} nsep {row['separate_solutions']}")
    vals = [r["area"] for r in rows]
    check(all(p > q for p, q in zip(vals, vals[1:])), "area not decreasing in d")
    print(f"crossover d/M = {dx:.10f} (tolerance change {abs(dx - dx2):.0e}), area {ax:.10f}")
    print(f"common surface disappears at d/M = {dc:.10f} (tolerance change {abs(dc - dc2):.0e})")
    out = {"units": "M = 1, areas over 16 pi M^2", "crossover_d": dx, "crossover_area": ax,
           "crossover_error": abs(dx - dx2), "common_disappears_d": dc, "fold_top_height": zc,
           "common_disappears_error": abs(dc - dc2), "rows": rows, "failures": bad}
    path = os.path.join(os.path.dirname(__file__), "..", "benchmarks", "two_hole_axisym.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print("FAILED: " + "; ".join(bad) if bad else "all checks passed")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
