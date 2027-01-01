"""Two Brill-Lindquist black holes: least enclosing area against 16 pi M^2, M = 2(a1 + a2).

Any enclosing surface bounds the least area from above, so ratio <= 1 confirms the
inequality for that configuration (up to quadrature error). Surfaces are star-shaped and
axisymmetric, r = exp(sum c_l P_l); we take the better of one common surface and two.
"""
import json
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import minimize

NL = 13


def grid(n):
    x, w = L.leggauss(n)
    I = np.eye(NL)
    P = np.array([L.legval(x, I[l]) for l in range(NL)])
    dP = np.array([L.legval(x, L.legder(I[l])) if l else 0 * x for l in range(NL)])
    return x, w, P, dP


COARSE, FINE = grid(96), grid(1500)


def area(c, z0, a, z, G=COARSE):
    """Area / (16 pi) and gradient, for the surface about (0, 0, z0)."""
    x, w, P, dP = G
    W, D = np.clip(c @ P, -12, 5), c @ dP
    r = np.exp(W)
    psi, dpsi = 1.0, 0.0
    for ai, zi in zip(a, z):
        b = zi - z0
        d2 = r * r - 2 * r * b * x + b * b
        psi = psi + ai / np.sqrt(d2)
        dpsi = dpsi - ai * (r - b * x) / d2**1.5
    s = np.sqrt(1 + (1 - x * x) * D * D)
    f = psi**4 * r * r * s
    g = (4 * psi**3 * dpsi * r + 2 * psi**4) * r * r * s
    gd = psi**4 * r * r * (1 - x * x) * D / s
    return np.sum(w * f) / 8, (P @ (w * g) + dP @ (w * gd)) / 8


def best(z0, r0, a, z):
    """Optimized surface as (area, radii), or None if a 1500-node check disagrees.

    The check matters: a surface can cheat by passing a puncture between two nodes.
    """
    c0 = np.zeros(NL); c0[0] = np.log(r0)
    s = minimize(area, c0, args=(z0, a, z), jac=True, method="BFGS", options=dict(gtol=1e-9))
    A = area(s.x, z0, a, z, FINE)[0]
    if not np.isfinite(A) or abs(A - s.fun) > 1e-6 * A:
        return None
    # north and south pole radii, and the largest radius
    signs = (-1.0)**np.arange(NL)
    W = s.x @ FINE[2]
    return A, np.exp(s.x.sum()), np.exp(s.x @ signs), np.exp(W.max())


rows, worst = [], 0
for q in (1, .5, .2, .05):
    a = np.array([1, q]) / (1 + q)               # a1 + a2 = 1, M = 2, 16 pi M^2 <-> 4
    for d in (.05, .1, .2, .4, .6, .8, 1, 1.25, 1.5, 2, 3, 5, 10):
        z = np.array([-a[1], a[0]]) * d          # centre of mass at 0
        cand = {}
        for z0 in (0, z[0] / 2, z[0], (z[0] + z[1]) / 2):
            for r0 in (1, 1 + d / 2, 1 + d):
                t = best(z0, r0, a, z)
                if t and z0 + t[1] > z[1] + 1e-3 and z0 - t[2] < z[0] - 1e-3:
                    cand["common"] = min(t[0], cand.get("common", np.inf))
        t1 = best(z[0], a[0] * d / (d + a[1]), a, z)
        t2 = best(z[1], a[1] * d / (d + a[0]), a, z)
        if t1 and t2 and t1[3] + t2[3] < d:      # disjoint
            cand["separate"] = t1[0] + t2[0]
        sph = sum(area(np.eye(NL)[0] * np.log(a[i]), z[i], a, z, FINE)[0] for i in (0, 1)) / 4
        k = min(cand, key=cand.get)
        rows.append(dict(q=q, d_over_M=d / 2, kind=k, ratio=cand[k] / 4,
                         lean_spheres=sph if d > 1 else None))
        worst = max(worst, cand[k] / 4)
json.dump(rows, open("benchmarks/brill_lindquist.json", "w"), indent=1)
for t in rows:
    if t["q"] in (1, .2):
        print("q={q:<4} d/M={d_over_M:<6} {kind:9} A/16piM^2 <= {ratio:.6f}".format(**t))
assert worst <= 1 + 1e-7, worst
assert all(t["lean_spheres"] <= 1 + 1e-9 for t in rows if t["d_over_M"] >= 1.5)
print(f"[PASS] {len(rows)} configurations, largest ratio {worst:.8f}")
