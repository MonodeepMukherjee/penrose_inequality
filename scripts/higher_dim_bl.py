"""Brill-Lindquist data in space dimension n = 3,4,5,6: the area sandwich (numerics).

Metric psi^(4/(n-2)) delta on R^n, psi = 1 + sum a_i/|x-c_i|^(n-2), S = sum a_i = 1, ADM mass
M = 2S.  Hypersurface area = int psi^(2q) dH^(n-1), q = (n-1)/(n-2); omega = |S^(n-1)|.

Sandwich for the least enclosing area A:   omega sum (4 a_i)^q <= A <= omega (4S)^q.
 * Lower bound, by calibration (paper proof): X = 4^q sum a_i^q (x-c_i)/|x-c_i|^n is divergence
   free off the punctures, and with t_i = a_i/|x-c_i|^(n-2), u = sum t_i,
   |X| <= 4^q sum t_i^q <= (4u)^q <= (1+u)^(2q).  Its flux is omega sum (4 a_i)^q.
 * Upper bound: Riemannian Penrose inequality (Bray n = 3, Bray-Lee n <= 7), quoted, not proved.

What is checked (two punctures, equal and 1:3, several separations d):
 1. |X| <= psi^(2q) at random points, and the flux of X through an enclosing sphere;
 2. round spheres about one point enclosing both punctures have area >= omega (4S)^q (Jensen);
 2b. a round sphere about c_i not reaching c_j has area >= omega (4 a_i b_i)^q,
    b_i = 1 + a_j/d^(n-2) (Jensen again, the "floor");
 3. the areas of optimised axisymmetric curves (one common, or one round each puncture) lie in
    the sandwich, and are stable under refinement of modes and nodes;
 4. the separation beyond which two round spheres already beat omega (4S)^q (equal masses).

What it does not prove: nothing here is interval arithmetic.  The optimised areas are numerical
upper bounds for A (each curve is an enclosing competitor), not certified values of A: the
search covers only curves that are polar graphs about the chosen centres.
Exit status is nonzero if a check fails.  Writes benchmarks/higher_dim_bl.json.
"""
import json
import os
import sys
import time
from functools import lru_cache

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from math import gamma, pi
from scipy.optimize import brentq, minimize, minimize_scalar

SEPS = [0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 3.0, 5.0, 10.0]
RATIOS = {"1:1": (0.5, 0.5), "1:3": (0.25, 0.75)}


def omega(k):
    """Area of the unit sphere S^k."""
    return 2 * pi ** ((k + 1) / 2) / gamma((k + 1) / 2)


@lru_cache(maxsize=None)
def gauss(nodes):
    return np.polynomial.legendre.leggauss(nodes)


class Surface:
    """Hypersurface r(theta) = exp(sum_k c_k cos(k theta)) about (0, z0), rotated in R^n."""

    def __init__(self, n, a, z, z0, modes=28, nodes=240):
        x, w = gauss(nodes)
        self.th, self.w = (x + 1) * pi / 2, w * pi / 2
        self.n, self.a, self.h = n, a, [zi - z0 for zi in z]
        k = np.arange(modes)
        self.C = np.cos(np.outer(self.th, k))
        self.D = -k * np.sin(np.outer(self.th, k))
        self.weight = self.w * np.sin(self.th) ** (n - 2) * omega(n - 2)

    def log_area(self, c):
        """Log of the area, with its gradient in the coefficients."""
        n, p = self.n, 2 * (self.n - 1) / (self.n - 2)
        if np.abs(c).sum() > 12:
            return 1e3, np.zeros_like(c)
        f, fp = self.C @ c, self.D @ c
        r, mu = np.exp(f), np.cos(self.th)
        psi, dpsi = np.ones_like(r), np.zeros_like(r)
        for ai, h in zip(self.a, self.h):
            s2 = r * r - 2 * r * h * mu + h * h
            psi = psi + ai * s2 ** (-(n - 2) / 2)
            dpsi = dpsi - (n - 2) * ai * s2 ** (-n / 2) * (r * r - r * h * mu)
        g = np.sqrt(1 + fp * fp)
        e = self.weight * np.exp(p * np.log(psi) + (n - 1) * f) * g
        area = e.sum()
        grad = self.C.T @ (e * (p * dpsi / psi + n - 1)) + self.D.T @ (e * fp / g ** 2)
        return np.log(area), grad / area

    def sphere(self, lo, hi):
        """Least area of a round sphere about the centre with lo < radius < hi."""
        def val(s):
            return self.log_area(np.r_[s, np.zeros(self.C.shape[1] - 1)])[0]
        grid = np.linspace(np.log(lo), np.log(hi), 60)
        i = int(np.argmin([val(s) for s in grid]))
        b = (grid[max(i - 1, 0)], grid[min(i + 1, 59)])
        m = minimize_scalar(val, bounds=b, method="bounded", options={"xatol": 1e-10})
        return float(np.exp(m.fun)), float(np.exp(m.x))

    def optimise(self, r0, inside, outside):
        """Least area found from the round start, or None if it leaves the right topology."""
        c0 = np.r_[np.log(r0), np.zeros(self.C.shape[1] - 1)]
        m = minimize(self.log_area, c0, jac=True, method="BFGS",
                     options={"gtol": 1e-9, "maxiter": 500})
        k = np.arange(len(m.x))

        def enclosed(h):
            ang = 0.0 if h > 0 else pi
            return abs(h) < 1e-14 or np.exp(m.x @ np.cos(k * ang)) > abs(h)
        ok = all(enclosed(self.h[i]) for i in inside)
        ok = ok and not any(enclosed(self.h[i]) for i in outside)
        if not ok or m.fun > 99 or np.abs(m.jac).max() > 1e-5:
            return None
        # Re-measure the same curve with 4 times the nodes: a spike between nodes shows up here.
        fine = Surface(self.n, self.a, self.h, 0.0, len(m.x), 4 * len(self.th))
        value = float(np.exp(fine.log_area(m.x)[0]))
        return value if abs(value / np.exp(m.fun) - 1) < 1e-6 else None


def setup(a, d):
    """Axis positions with the centre of mass at 0."""
    return [-a[1] * d, a[0] * d]


def pair_spheres(n, a, d):
    z = setup(a, d)
    return [Surface(n, a, z, z[i]).sphere(1e-3 * d, 0.97 * d) for i in (0, 1)]


def calibration(n, a, d, rng):
    """Largest |X|/psi^(2q) at random points, and relative flux error."""
    q, z = (n - 1) / (n - 2), setup(a, d)
    x = rng.normal(size=(20000, n))
    x *= (np.exp(rng.uniform(-4, 3, 20000)) / np.linalg.norm(x, axis=1))[:, None]
    x[:, 0] += rng.choice(z, 20000)
    X, psi = np.zeros_like(x), np.ones(len(x))
    for ai, zi in zip(a, z):
        v = x.copy()
        v[:, 0] -= zi
        r = np.linalg.norm(v, axis=1)
        X += 4 ** q * ai ** q * v / r[:, None] ** n
        psi += ai / r ** (n - 2)
    worst = float((np.linalg.norm(X, axis=1) / psi ** (2 * q)).max())
    s, R, flux = Surface(n, a, z, 0.0), 1.5 * d, 0.0
    for ai, zi in zip(a, z):
        mu = np.cos(s.th)
        rr = R * R - 2 * R * zi * mu + zi * zi
        flux += (s.weight * (4 * ai) ** q * (R - zi * mu) * rr ** (-n / 2)).sum() * R ** (n - 1)
    exact = omega(n - 1) * sum((4 * ai) ** q for ai in a)
    return worst, abs(flux / exact - 1)


def row(n, a, d, **kw):
    """All areas divided by the total omega (4S)^q."""
    z, top = setup(a, d), omega(n - 1) * 4 ** ((n - 1) / (n - 2))
    sep_s = pair_spheres(n, a, d)
    com = Surface(n, a, z, (z[0] + z[1]) / 2, **kw)
    com_s = com.sphere(0.51 * d, 4 + 2 * d)
    sep = [Surface(n, a, z, z[i], **kw).optimise(sep_s[i][1], [i], [1 - i]) for i in (0, 1)]
    # Far apart, no common surface is sought: the round start is already over twice the total.
    joint = com.optimise(com_s[1], [0, 1], []) if com_s[0] < 2 * top else None
    sep = None if None in sep else sum(sep) / top
    joint = None if joint is None else joint / top
    found = [v for v in (sep, joint) if v is not None]
    return {"d": d, "lower": sum(ai ** ((n - 1) / (n - 2)) for ai in a),
            "two_sphere_floor": sum((a[i] * (1 + a[1 - i] / d ** (n - 2))) ** ((n - 1) / (n - 2))
                                    for i in (0, 1)),
            "two_spheres": sum(s[0] for s in sep_s) / top, "common_sphere": com_s[0] / top,
            "two_curves": sep, "common_curve": joint, "best": min(found) if found else None}


def main():
    t0, rng, fails = time.time(), np.random.default_rng(43), []
    out = {"normalisation": "areas divided by omega_(n-1) (4S)^((n-1)/(n-2)), S = 1, M = 2",
           "dimensions": {}}

    def check(ok, what):
        if not ok:
            fails.append(what)

    for n in (3, 4, 5, 6):
        block = {"omega": omega(n - 1), "total_area": omega(n - 1) * 4 ** ((n - 1) / (n - 2)),
                 "tables": {}}
        print(f"\nn = {n}   omega = {block['omega']:.5f}   total = {block['total_area']:.5f}")
        for name, a in RATIOS.items():
            rows = []
            print(f"  masses {name}\n     d    lower  best found  two curves  common curve"
                  "  two spheres  common sphere")
            for d in SEPS:
                r, tag = row(n, a, d), f"n={n} {name} d={d}"
                worst, flux = calibration(n, a, d, rng)
                check(worst <= 1 + 1e-12, f"{tag}: calibration ratio {worst}")
                check(flux < 1e-9, f"{tag}: flux error {flux}")
                check(r["common_sphere"] >= 1 - 1e-9, f"{tag}: Jensen {r['common_sphere']}")
                check(r["two_spheres"] >= r["two_sphere_floor"] * (1 - 1e-9), f"{tag}: floor")
                check(r["best"] is not None, f"{tag}: no surface found")
                if r["best"] is not None:
                    check(r["lower"] <= r["best"] <= 1 + 1e-9, f"{tag}: sandwich {r['best']}")
                    fine = row(n, a, d, modes=44, nodes=360)["best"]
                    r["refinement_change"] = None if fine is None else abs(fine - r["best"])
                    check(fine is not None and abs(fine - r["best"]) < 1e-5,
                          f"{tag}: refinement {r['best']} -> {fine}")
                r["calibration_ratio"] = worst
                rows.append(r)
                cells = [r[k] for k in ("lower", "best", "two_curves", "common_curve",
                                        "two_spheres", "common_sphere")]
                print(f"  {d:5.2f} " + "  ".join("   --    " if v is None else f"{v:9.6f}"
                                                 for v in cells))
            block["tables"][name] = rows
        half, top = (0.5, 0.5), block["total_area"]

        def excess(d):
            return sum(s[0] for s in pair_spheres(n, half, d)) / top - 1
        block["two_sphere_threshold_equal"] = brentq(excess, 0.2, 5.0, xtol=1e-7)
        print(f"  two round spheres reach the total area at d = "
              f"{block['two_sphere_threshold_equal']:.5f} (equal masses)")
        out["dimensions"][str(n)] = block
    out["failures"] = fails
    path = os.path.join(os.path.dirname(__file__), "..", "benchmarks", "higher_dim_bl.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print(f"\n{'PASS' if not fails else 'FAIL'}  ({time.time() - t0:.1f} s)")
    for f in fails:
        print("  failed:", f)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
