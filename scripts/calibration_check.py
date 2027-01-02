"""The calibration behind A >= 16 pi sum m_i^2 for Brill-Lindquist data: numerical check.

psi = 1 + u, u = sum t_i, t_i = a_i/|x - c_i|, m_i = 2 a_i, and the vector field
X = 16 sum a_i^2 (x - c_i)/|x - c_i|^3. Checked, in double precision:
(a) |X| <= 16 sum t_i^2 <= 16 u^2 <= psi^4 at millions of random points, N = 1..8 holes, with
    points concentrated at |x - c_i| ~ a_i, where the last step is an equality for one hole;
(b) the smallest psi^4/|X|, sampled and then polished by local minimisation, also for two
    equal holes as a function of their distance (equality needs a single hole);
(c) the flux of X by quadrature: 64 pi sum a_i^2 over the ENCLOSED holes, for round and bumpy
    surfaces enclosing all, one or none of them;
(d) the cap inequality 5s^3 - 3s^5 <= 2 for s >= 0 that lets X be smoothed near a hole:
    exact factorisation, sampling, and |capped kernel| <= |x|^-2.
Controls: 1.01 X must violate (a), and the cap inequality must fail for s < -1.
It does NOT prove anything: (a) and (d) have short pen-and-paper proofs, and passing from (a) and
(c) to a bound on the least enclosing area needs the divergence theorem for finite perimeter
sets, not tested here. It is a LOWER bound on A for time-symmetric data, not the Penrose
inequality A <= 16 pi M^2 itself. Nothing here concerns general spacetimes. The minima in (b)
come from sampling and local search, so they are upper bounds on the true minima.
"""
import json
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(34)
TOL = 1e-12                                        # relative rounding allowance
fails = []


def check(ok, what):
    if not ok:
        fails.append(what)


def fields(x, a, c):
    """psi^4, |X|, sum t^2, u at points x (..., 3)."""
    d = x[..., None, :] - c
    t = a / np.sqrt((d * d).sum(-1))
    X = 16 * ((t**3 / a)[..., None] * d).sum(-2)   # a^2/r^3 = t^3/a
    u = t.sum(-1)
    return (1 + u)**4, np.sqrt((X * X).sum(-1)), (t * t).sum(-1), u


def unit(n):
    v = rng.normal(size=(n, 3))
    return v / np.linalg.norm(v, axis=1)[:, None]


# (a), (b) pointwise bound ---------------------------------------------------------------------
total, control, per_n = 0, 0, {}
for N in range(1, 9):
    best, arg = np.inf, None
    for k in range(60):
        a = rng.dirichlet(np.full(N, 10**rng.uniform(-.7, 1)))
        a = np.maximum(a, 1e-6)
        a /= a.sum()
        c = rng.normal(size=(N, 3)) * 10**rng.uniform(-1.5, 1.5)
        n = 10000
        i = rng.integers(N, size=n)
        near = c[i] + (a[i] * 10**rng.normal(0, .4, n))[:, None] * unit(n)
        wide = c[i] + (10**rng.uniform(-5, 3, n))[:, None] * unit(n)
        x = np.r_[near, wide]
        p4, X, s2, u = fields(x, a, c)
        total += len(x)
        check((X <= 16 * s2 * (1 + TOL)).all(), "|X| <= 16 sum t^2")
        check((s2 <= u * u * (1 + TOL)).all(), "sum t^2 <= u^2")
        check((16 * u * u <= p4 * (1 + TOL)).all(), "16 u^2 <= psi^4")
        check((X <= p4 * (1 + TOL)).all(), "|X| <= psi^4")
        control += int((1.01 * X > p4).sum())
        q = p4 / np.maximum(X, 1e-300)
        j = q.argmin()
        if q[j] < best:
            best, arg = q[j], (x[j], a, c)
    x0, a, c = arg

    def logq(y):
        p4, X, _, _ = fields(y, a, c)
        return np.log(p4 / X)
    r = minimize(logq, x0, method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-15))
    pol = float(np.exp(min(r.fun, np.log(best))))
    check(pol >= 1 - TOL, "polished minimum >= 1")
    per_n[N] = dict(sampled=float(best), polished=pol)
check(control > 0, "control: 1.01 X should violate the bound")
check(abs(per_n[1]["polished"] - 1) < 1e-9, "one hole: equality at r = a")

# two equal holes, a = 1/2 each (S = 1, M = 2), distance d in units of S
two = {}
for d in (.1, .5, 1, 2**.5, 2, 4, 10, 100, 1000):
    a, c = np.array([.5, .5]), np.array([[0, 0, 0], [d, 0, 0.]])

    def logq2(y):
        p4, X, _, _ = fields(np.array([y[0], y[1], 0.]), a, c)
        return np.log(p4 / max(X, 1e-300))
    g = np.r_[np.geomspace(.01, 5, 60)]
    th = np.linspace(0, np.pi, 41)
    P = np.stack([np.outer(g, np.cos(th)), np.outer(g, np.sin(th)), 0 * np.outer(g, th)], -1)
    p4, X, _, _ = fields(P, a, c)
    y0 = P.reshape(-1, 3)[(p4 / np.maximum(X, 1e-300)).argmin()][:2]
    r = minimize(logq2, y0, method="Nelder-Mead", options=dict(xatol=1e-11, fatol=1e-15))
    two[f"{d:.6g}"] = float(np.exp(r.fun))
    check(two[f"{d:.6g}"] >= 1 - TOL, "two holes: ratio >= 1")

# (c) flux by quadrature -----------------------------------------------------------------------
mu, w = np.polynomial.legendre.leggauss(200)
ph = np.arange(400) * 2 * np.pi / 400
MU, PH = np.meshgrid(mu, ph, indexing="ij")
SI = np.sqrt(1 - MU**2)
er = np.stack([SI * np.cos(PH), SI * np.sin(PH), MU], -1)
et = np.stack([MU * np.cos(PH), MU * np.sin(PH), -SI], -1)
ep = np.stack([-np.sin(PH), np.cos(PH), 0 * PH], -1)


def flux(p, R, eps, a, c):
    """Outward flux through r = R (1 + eps sin(th)^2 cos(th) cos(2 ph)) about p."""
    r = R * (1 + eps * SI**2 * MU * np.cos(2 * PH))
    rt = R * eps * np.cos(2 * PH) * (2 * SI * MU**2 - SI**3)
    rp_s = -2 * R * eps * SI * MU * np.sin(2 * PH)                       # r_phi / sin(th)
    nds = r[..., None] * (r[..., None] * er - rt[..., None] * et - rp_s[..., None] * ep)
    d = p + r[..., None] * er
    d = d[..., None, :] - c
    X = 16 * (a**2 / ((d * d).sum(-1))**1.5)[..., None] * d
    return float((w[:, None] * (X.sum(-2) * nds).sum(-1)).sum() * 2 * np.pi / 400)


a = np.array([.5, .3, .2])
c = np.array([[0, 0, 0], [1.5, 0, .2], [-.4, 1.2, -.9]])
full = 64 * np.pi * (a**2).sum()
fl = []
for name, p, R, eps, want in (
        ("all, round", [.3, .4, -.2], 4, 0, full), ("all, bumpy", [.3, .4, -.2], 4, .5, full),
        ("hole 1 only, bumpy", [.05, 0, .05], .6, .4, 64 * np.pi * a[0]**2),
        ("hole 2 only, round", [1.5, .1, .2], .5, 0, 64 * np.pi * a[1]**2),
        ("none, bumpy", [3, 3, 3], 1, .5, 0)):
    v = flux(np.array(p), R, eps, a, c)
    e = abs(v - want) / full
    check(e < 1e-9, f"flux {name}")
    fl.append(dict(surface=name, flux=v, expected=float(want), error_over_full_flux=e))

# (d) the cap inequality -----------------------------------------------------------------------


def mul(p, q):
    o = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            o[i + j] += x * y
    return o


# 2 - 5 s^3 + 3 s^5 = (1 - s)^2 (2 + 4 s + 6 s^2 + 3 s^3), coefficients in increasing degree
exact = mul(mul([1, -1], [1, -1]), [2, 4, 6, 3]) == [2, 0, 0, -5, 0, 3]
check(exact, "cap factorisation")
s = np.r_[np.linspace(0, 1, 10**6), np.geomspace(1, 100, 10**6)]
cap = 5 * s**3 - 3 * s**5
check(cap.max() <= 2 + 1e-14, "cap inequality")
check(5 * (-2.)**3 - 3 * (-2.)**5 > 2, "control: cap fails for s < -1")
delta = .37
r = delta * np.linspace(1e-6, 1, 10**6)
ker = r * (5 - 3 * (r / delta)**2) / (2 * delta**3)                      # capped |x|/|x|^3
check((ker * r * r <= 1 + TOL).all(), "capped kernel <= r^-2")

out = dict(
    setup="psi = 1 + sum a_i/r_i, X = 16 sum a_i^2 (x-c_i)/r_i^3; sampling S = sum a_i = 1",
    status="NUMERICAL (the factorisation in cap is exact)", passed=not fails,
    failures=sorted(set(fails)), points=total,
    min_ratio_psi4_over_X=min(v["polished"] for v in per_n.values()), ratio_by_holes=per_n,
    min_ratio_two_equal_holes_by_distance_over_S=two, control_violations_of_1p01_X=control,
    flux=fl, cap=dict(exact_factorisation=exact, samples=len(s), max_value=float(cap.max()),
                      argmax=float(s[cap.argmax()]), capped_kernel_max=float((ker * r * r).max())))
with open("benchmarks/calibration_check.json", "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps(out, indent=1))
sys.exit(1 if fails else 0)
