"""n equal Brill-Lindquist holes on a sphere of radius R, n up to 400, against the smeared shell.

Time-symmetric data psi = 1 + sum_i a/|x - c_i|, a = S/n, ADM mass M = 2 S, with the c_i on a
Fibonacci lattice of the sphere |x| = R.  A is the least area of a surface enclosing every
puncture, and everything below is normalised as alpha = A / (16 pi M^2).

Upper bounds on alpha (explicit competitors, areas by quadrature):
  * union: the n spheres |x - c_i| = a/u_i, u_i = 1 + sum_{j != i} a/|c_i - c_j|;
  * common: the best round sphere |x| = t > R.
Lower bound on alpha (weighted calibration).  For weights v_i > 0 of mean 1 and
    U = inf_x psi^2 / (4 sqrt(sum_i v_i a^2/|x - c_i|^2)),
the field X = 16 U^2 a^2 sum_i v_i (x - c_i)/|x - c_i|^3 is divergence free off the punctures and
|X| <= psi^4.  Its flux through any enclosing surface is 64 pi n a^2 U^2, so alpha >= U^2/n.
U >= 1 for v = 1, which is the known bound alpha >= 1/n.  The infimum is bounded below with the
triangle inequality on a full cover of r = dist(x, nearest puncture), not by sampling.

The smeared shell psi = 1 + S/max(|x|, R) has least area 4 pi t^2 (1 + S/t)^4 at t = max(R, S).

Checks (nonzero exit on failure):
  1. max(1/n, U^2/n) <= min(union, common) for every n and R;
  2. a sampled value of the infimum is never below its covered lower bound;
  3. at fixed R and n = 400, n*(upper) and n*(lower) are within 1% and 3% of u_n^2, where
     u_n = 1 + (S/R)(1 - 1.1046/sqrt(n)), the gap shrinks from n = 100 to n = 400, and so does the
     distance of both from the limit u0^2 = (1 + S/R)^2 (still up to 11% at n = 400);
  4. at R = x S/sqrt(n), n = 400, min(1, u_n^2/n) is within 3% of the upper bound and of the
     sampled lower value (the covered lower bound is weaker there, and is not tested);
  5. the best common sphere matches the smeared-shell area to 1% when n = 400, R <= S/2.
The constant 1.1046 is twice the 0.5523 of the large-n Thomson energy n^2/2 - 0.5523 n^(3/2), a
known numerical value (not fitted here); it only speeds up the comparison, the limit is u0.
The script proves nothing: arithmetic is floating point (no outward rounding), finitely many
n and R are tried, and the n -> infinity limit needs the argument in the write-up, not this script.
K = 0 data only, where the Penrose inequality alpha <= 1 is Bray's theorem.
"""

import json
import os
import sys
import time
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np  # noqa: E402

OUT = Path(__file__).resolve().parents[1] / "benchmarks" / "shell_limit.json"
NS = [2, 4, 8, 16, 32, 64, 100, 200, 400]
RS = [0.25, 0.5, 1.0, 2.0, 5.0]  # R/S at fixed radius
XS = [0.5, 0.8, 1.0, 1.25, 2.0]  # R sqrt(n)/S in the critical scaling
S = 1.0
THOMSON = 1.1046


def fibonacci(n):
    """n points on the unit sphere."""
    k = np.arange(n)
    z = 1 - (2 * k + 1) / n
    phi = k * np.pi * (3 - np.sqrt(5))
    rho = np.sqrt(1 - z * z)
    return np.stack([rho * np.cos(phi), rho * np.sin(phi), z], axis=1)


def product_rule(nt, nphi):
    """Gauss times trapezoid nodes on the unit sphere, weights summing to 4 pi."""
    z, w = np.polynomial.legendre.leggauss(nt)
    phi = 2 * np.pi * (np.arange(nphi) + 0.5) / nphi
    rho = np.sqrt(1 - z * z)
    pts = np.stack([np.outer(rho, np.cos(phi)), np.outer(rho, np.sin(phi)),
                    np.outer(z, np.ones(nphi))], axis=2).reshape(-1, 3)
    return pts, np.repeat(w, nphi) * 2 * np.pi / nphi


SMALL = product_rule(6, 12)
LARGE = product_rule(40, 80)
DIRS = fibonacci(20)


def dist(x, c):
    """Matrix of distances |x_p - c_i|."""
    d2 = (x * x).sum(1)[:, None] + (c * c).sum(1)[None, :] - 2 * x @ c.T
    return np.sqrt(np.maximum(d2, 0))


def smeared_area(R):
    """Least area / 16 pi M^2 of a sphere enclosing the smeared shell."""
    t = max(R, S)
    return t * t * (1 + S / t) ** 4 / (16 * S * S)


def common_sphere(c, a, R):
    """Best centred round sphere on a grid of radii outside the shell."""
    best = (np.inf, None)
    for t in np.concatenate([R * np.array([1.05, 1.1, 1.2, 1.35, 1.6, 2.0]),
                             S * np.array([0.8, 0.9, 1.0, 1.1, 1.25])]):
        if t < 1.04 * R:
            continue
        psi = 1 + a * (1 / dist(t * LARGE[0], c)).sum(1)
        best = min(best, (t * t * (LARGE[1] * psi**4).sum() / (64 * np.pi * S * S), t))
    return best


def union_spheres(c, a, u):
    """Area of the n spheres of radius a/u_i (at least the perimeter of their union)."""
    tot = 0.0
    for i in range(len(c)):
        rho = a / u[i]
        d = dist(rho * SMALL[0], c - c[i])
        d[:, i] = rho
        tot += rho**2 * (SMALL[1] * (1 + a * (1 / d).sum(1)) ** 4).sum()
    return tot / (64 * np.pi * S * S)


def covered_inf(D, a, u, vs, R):
    """Best lower bound of U over the weights vs; r = dist(x, nearest puncture) covers (0, inf)."""
    n = len(u)
    off = ~np.eye(n, dtype=bool)
    Dj = D[off].reshape(n, n - 1)
    edges = np.concatenate([[0.0], np.geomspace(0.05 * a / u.max(), 400 * max(R, S), 260)])
    # the tail r >= edges[-1]
    low = np.full(len(vs), np.sqrt(n) * edges[-1] / (edges[-1] + 2 * R))
    for r0, r1 in zip(edges[:-1], edges[1:]):
        w = 1 + a * (1 / (Dj + r1)).sum(1)
        far = np.maximum(r0, Dj - r1)
        if r0 == 0:  # the first interval must be shorter than half the separation
            assert far.min() > r1
        q = np.zeros((n, n))
        q[off] = (1 / far**2).ravel()
        # psi^2 >= 4 sum a/r_j >= 4 S/(r + 2R) and sum v_j/r_j^2 <= n/r^2; increasing in r
        merged = np.sqrt(n) * r0 / (r0 + 2 * R)
        for k, v in enumerate(vs):
            e = a * a * (q @ v)
            best = w / np.sqrt(v + e * (r1 / a) ** 2)  # (w + s)^2 >= 4 w s
            if r0 > 0:
                direct = (w + a / r1) ** 2 / (4 * np.sqrt(v * (a / r0) ** 2 + e))
                best = np.maximum(best, direct)
            low[k] = min(low[k], max(best.min(), merged))
    return low.max()


def sampled_inf(c, a, u, v, R):
    """Value of the quotient defining U minimised over sample points: an upper estimate of U."""
    best = np.inf
    for f in [0.7, 1.0, 1.4, 3.0, 10.0]:
        x = (c[:, None, :] + (f * a / u)[:, None, None] * DIRS[None]).reshape(-1, 3)
        d = dist(x, c)
        # recompute the near distance exactly: the expanded square loses digits there
        idx = np.repeat(np.arange(len(c)), len(DIRS))
        d[np.arange(len(x)), idx] = np.repeat(f * a / u, len(DIRS))
        q = (1 + a * (1 / d).sum(1)) ** 2 / (4 * a * np.sqrt((v / d**2).sum(1)))
        best = min(best, q.min())
    for t in np.append(R * np.array([0, 0.5, 0.9, 1.1, 1.5, 3]), S * np.geomspace(0.1, 10, 25)):
        d = dist(t * fibonacci(60) + 1e-9, c)
        q = (1 + a * (1 / d).sum(1)) ** 2 / (4 * a * np.sqrt((v / d**2).sum(1)))
        best = min(best, q.min())
    return best


def run(n, R):
    a = S / n
    c = R * fibonacci(n)
    D = dist(c, c)
    np.fill_diagonal(D, np.inf)
    u = 1 + a * (1 / D).sum(1)
    union = union_spheres(c, a, u)
    common, t = common_sphere(c, a, R)
    vs = [np.ones(n), u**2 / np.mean(u**2)]
    low = covered_inf(D, a, u, vs, R)
    sam = max(sampled_inf(c, a, u, v, R) for v in vs)
    u0 = 1 + S / R
    un = 1 + (S / R) * (1 - THOMSON / np.sqrt(n))
    return {
        "n": n, "R_over_S": R, "min_sep_times_sqrt_n_over_R": float(D.min() * np.sqrt(n) / R),
        "upper_union": float(union), "upper_common": float(common), "common_radius": float(t),
        "upper": float(min(union, common)), "lower_basic": 1 / n,
        "lower_weighted": float(max(1, low**2) / n), "lower_sampled": float(sam**2 / n),
        "smeared_shell": float(smeared_area(R)), "prediction": min(1.0, u0**2 / n),
        "prediction_finite_n": min(1.0, un**2 / n), "un_sq": un**2, "u0_sq": u0**2,
        "n_upper_over_u0sq": float(n * min(union, common) / u0**2),
        "n_lower_over_u0sq": float(max(1, low**2) / u0**2),
        "mean_u_over_u0": float(u.mean() / u0),
    }


def main():
    start = time.time()
    fixed = [run(n, R) for R in RS for n in NS]
    critical = [dict(run(n, x * S / np.sqrt(n)), x=x) for x in XS for n in NS if n >= 16]
    bad = []
    for r in fixed + critical:
        tag = f"n={r['n']} R/S={r['R_over_S']:.4g}"
        if not max(r["lower_basic"], r["lower_weighted"]) <= r["upper"] * (1 + 1e-9):
            bad.append("1: sandwich " + tag)
        if r["lower_weighted"] > max(r["lower_sampled"], 1 / r["n"]) * (1 + 1e-9):
            bad.append("2: cover above sample " + tag)
    for R in RS:
        g = {r["n"]: r for r in fixed if r["R_over_S"] == R}
        gap = {n: g[n]["upper"] / g[n]["lower_weighted"] - 1 for n in (100, 400)}
        keys = ("n_upper_over_u0sq", "n_lower_over_u0sq")
        off = {n: max(abs(g[n][k] - 1) for k in keys) for n in (100, 400)}
        un2 = g[400]["un_sq"]
        if abs(400 * g[400]["upper"] / un2 - 1) > 0.01 or off[400] >= off[100] \
                or abs(400 * g[400]["lower_weighted"] / un2 - 1) > 0.03 or off[400] > 0.13 \
                or gap[400] >= gap[100]:
            bad.append(f"3: fixed-R limit R/S={R}")
        if R <= 0.5 and abs(g[400]["upper_common"] / g[400]["smeared_shell"] - 1) > 0.01:
            bad.append(f"5: common sphere R/S={R}")
    for r in critical:
        if r["n"] == 400 and max(abs(r["upper"] / r["prediction_finite_n"] - 1),
                                 abs(r["lower_sampled"] / r["prediction_finite_n"] - 1)) > 0.03:
            bad.append(f"4: critical x={r['x']}")
    print("    n     R/S |   1/n     lower    sampled |  union    common  | "
          "smeared  limit     finite-n")
    for r in fixed + critical:
        print(f"{r['n']:5d} {r['R_over_S']:7.4f} | {1 / r['n']:.5f} {r['lower_weighted']:.6f} "
              f"{r['lower_sampled']:.6f} | {r['upper_union']:.6f} {r['upper_common']:.5f} | "
              f"{r['smeared_shell']:.5f} {r['prediction']:.6f} "
              f"{r['prediction_finite_n']:.6f}")
    OUT.write_text(json.dumps({
        "what": "alpha = A/(16 pi M^2) for n equal holes on a sphere; K = 0; floating point",
        "S": S, "fixed_R": fixed, "critical_scaling": critical, "failures": bad,
        "passed": not bad}, indent=1) + "\n")
    print(f"{time.time() - start:.1f} s")
    print("\n".join(["FAIL " + b for b in bad]) or "PASS")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())
