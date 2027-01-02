"""Sandwich check on random Brill-Lindquist data (K = 0): sum m_i^2 <= A/16pi <= M^2.

psi = 1 + sum a_i/|x - c_i|, m_i = 2 a_i, M = sum m_i = 1. For each of 224 random configurations
of 2 to 8 holes the script finds an explicit enclosing surface of small area A_upper and checks
  1. sum m_i^2 <= A_upper/16pi <= M^2;
  2. the calibration X = 16 sum a_i^2 (x - c_i)/|x - c_i|^3: |X| <= psi^4 at sample points, and
     its flux through each surface is 64 pi (sum of a_i^2 over the punctures inside);
  3. int psi^4 |grad f| >= 16 pi sum m_i^2 for one thick cutoff f around those surfaces.

Surfaces: the punctures are merged by single linkage; every cluster gets a star-shaped surface
log r = (spherical harmonics, degree <= 4), optimized, and the cheapest choice of clusters is
kept. If that is above 16 pi M^2, every grouping is tried. A sum of areas bounds the perimeter of the union, so overlaps are harmless.

What this does not prove. A_upper only bounds the least enclosing area A from above, so
A_upper <= 16 pi M^2 is evidence for A <= 16 pi M^2 at that configuration, in floating point, and
A_upper >= 16 pi sum m_i^2 only fails to refute the lower bound (which has a proof by
calibration). One cutoff f bounds the capacity from above, so 3 is a consistency test too.
Nothing is said about other data, and nothing about K != 0.
"""
import json
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy.cluster.hierarchy import linkage
from scipy.optimize import minimize

PI, DEG, PER_N, WIDTH = np.pi, 4, 32, 0.3
EXPS = [(i, j, d - i - j) for d in (DEG, DEG - 1) for i in range(d + 1) for j in range(d - i + 1)]


class Grid:
    """Product quadrature on the sphere, with polynomials of degree <= DEG and their gradients."""

    def __init__(self, n, R=None):
        z, w = np.polynomial.legendre.leggauss(n)
        p = (np.arange(2 * n) + .5) * PI / n
        s = np.sqrt(1 - z**2)
        self.n = np.stack([np.outer(s, np.cos(p)), np.outer(s, np.sin(p)),
                           np.outer(z, np.ones(2 * n))], -1).reshape(-1, 3)
        self.w = np.repeat(w * PI / n, 2 * n)
        B, G = self.raw(self.n)
        if R is None:                                    # orthonormalize once
            R = np.linalg.qr(np.sqrt(self.w)[:, None] * B)[1]
        self.R, inv = R, np.linalg.inv(R)
        self.B, self.G = B @ inv, np.einsum("kpb,bc->kpc", G, inv)

    @staticmethod
    def raw(x):
        pw = [np.ones_like(x)]
        for _ in range(DEG):
            pw.append(pw[-1] * x)
        B = np.stack([pw[i][:, 0] * pw[j][:, 1] * pw[k][:, 2] for i, j, k in EXPS], 1)
        G = np.zeros((3,) + B.shape)
        for b, e in enumerate(EXPS):
            for k in range(3):
                if e[k]:
                    f = list(e); f[k] -= 1
                    G[k, :, b] = e[k] * pw[f[0]][:, 0] * pw[f[1]][:, 1] * pw[f[2]][:, 2]
        rad = np.einsum("pk,kpb->pb", x, G)
        return B, G - x.T[:, :, None] * rad              # tangential part


LO = Grid(14); MID = Grid(28, LO.R); HI = Grid(44, LO.R)


def area(v, g, a, c, grad=False):
    """Area of r = exp(v . basis) about the origin; c are positions relative to it."""
    rho, T = g.B @ v, g.G @ v
    r = np.exp(rho); s = np.sqrt(1 + (T**2).sum(0))
    nc = g.n @ c.T
    d2 = r[:, None]**2 - 2 * r[:, None] * nc + (c**2).sum(1)
    q = a / np.sqrt(d2); psi = 1 + q.sum(1)
    F = g.w * psi**4 * r**2
    if not grad:
        return F @ s
    rdr = -(q / d2 * (r[:, None]**2 - r[:, None] * nc)).sum(1)
    return F @ s, (F * s * (4 * rdr / psi + 2)) @ g.B + np.einsum("kp,kpb->b", T * (F / s), g.G)


def flux_and_mass(v, t, g, a, c):
    """For the surface scaled by exp(t): flux of X, int psi^4 dH^2, and min of psi^4/|X|."""
    r = np.exp(g.B @ v + t); T = g.G @ v
    d = r[:, None, None] * g.n[:, None, :] - c
    R = np.sqrt((d**2).sum(-1))
    X = 16 * np.einsum("i,pik->pk", a**2, d / R[:, :, None]**3)
    psi4 = (1 + (a / R).sum(1))**4
    N = g.n - T.T                                         # r^2 N dw = outward area element
    W = g.w * r**2
    return W @ (X * N).sum(1), W @ (psi4 * np.sqrt((N**2).sum(1))), \
        (psi4 / np.sqrt((X**2).sum(1))).min()


def verify(v, idx, a, rel):
    """(area, v, rel, inside mask), or None if a puncture escapes or two grids disagree."""
    dist = np.sqrt((rel**2).sum(1)); u = rel / np.maximum(dist, 1e-12)[:, None]
    inside = np.exp(Grid.raw(u)[0] @ np.linalg.solve(LO.R, v)) > dist
    inside |= dist < 1e-12
    if not inside[idx].all():
        return None
    m, h = area(v, MID, a, rel), area(v, HI, a, rel)
    return (h, v, rel, inside) if abs(m / h - 1) < 1e-6 else None


def surface(idx, a, c):
    """Best verified surface enclosing the punctures idx, over a few centers and two grids."""
    ci, e0, best = c[idx], LO.B.T @ LO.w, None            # e0: coefficients of the constant 1
    centers = [a[idx] @ ci / a[idx].sum()]
    if len(idx) > 1:
        centers += [(ci.max(0) + ci.min(0)) / 2, ci[np.argmax(a[idx])]]
    for o in centers:
        rel = c - o
        far = np.sqrt((rel[idx]**2).sum(1)).max()
        radii = far + np.geomspace(.1, 8, 16) * a[idx].sum()
        v0 = np.log(radii[int(np.argmin([area(np.log(R) * e0, LO, a, rel) for R in radii]))]) * e0
        for g in (LO, MID):
            path = [v0]
            opt = minimize(area, v0, (g, a, rel, True), jac=True, method="L-BFGS-B",
                           bounds=[(x - 3, x + 3) for x in v0], callback=lambda x: path.append(x),
                           options=dict(maxiter=60, ftol=1e-9))
            # The optimizer may step across a puncture: go back to the last verified iterate.
            path.append(opt.x)
            for back, v in enumerate(path[::-1]):
                s = verify(v, idx, a, rel)
                if s is not None:
                    best = s if best is None or s[0] < best[0] else best
                    break
            if s is not None and back == 0:               # converged to a verified surface
                break
    return best


def best_surfaces(a, c):
    """Cheapest choice of clusters in the single-linkage tree, by dynamic programming."""
    n = len(a); members, cost = [], []
    merges = linkage(c, "single")[:, :2].astype(int)
    for k in range(2 * n - 1):
        kids = [] if k < n else merges[k - n]
        idx = [k] if k < n else members[kids[0]] + members[kids[1]]
        s = surface(idx, a, c)
        opts = [] if s is None else [(s[0], [s])]
        if k >= n and all(cost[j] for j in kids):
            opts.append((sum(cost[j][0] for j in kids), cost[kids[0]][1] + cost[kids[1]][1]))
        members.append(idx); cost.append(min(opts, key=lambda t: t[0]) if opts else None)
    return cost[-1]


def all_groupings(a, c):
    """Cheapest choice over every partition of the punctures. Slow: only for at most 6 holes."""
    n = len(a); best = {0: (0., [])}
    cost = {m: surface([i for i in range(n) if m >> i & 1], a, c) for m in range(1, 2**n)}
    for m in range(1, 2**n):
        opts = [(cost[t][0] + best[m ^ t][0], [cost[t]] + best[m ^ t][1])
                for t in range(1, m + 1) if t & m == t and cost[t] and best[m ^ t]]
        best[m] = min(opts, key=lambda t: t[0]) if opts else None
    return best[2**n - 1]


def configuration(rng, n, k):
    """Total a = 1/2 (M = 1); size from 0.03 to 100 M; generic, equal, collinear or paired."""
    kind = ("generic", "equal", "collinear", "paired")[k % 4]
    a = np.ones(n) if kind == "equal" else np.exp(rng.uniform(-2, 2, n))
    c = rng.normal(size=(n, 3))
    if kind == "collinear":
        c[:, 1:] = 0
    if kind == "paired":
        c[1::2] = c[:n // 2 * 2:2] + .1 * rng.normal(size=(n // 2, 3))
    size = np.exp(rng.uniform(np.log(.03), np.log(100)))
    return kind, a / a.sum() / 2, c / np.sqrt(((c - c.mean(0))**2).sum(1)).max() * size, size


def main():
    t0 = time.time(); rng = np.random.default_rng(33); rows, retried = [], 0
    tn, tw = np.polynomial.legendre.leggauss(6)
    for n in range(2, 9):
        for k in range(PER_N):
            kind, a, c, size = configuration(rng, n, k)
            res = best_surfaces(a, c)
            if res is None:
                sys.exit(f"[FAIL] no resolved surface for n={n}, k={k}")
            if res[0] > 16 * PI and n <= 6:              # the linkage tree missed a grouping
                res = min(res, all_groupings(a, c), key=lambda t: t[0]); retried += 1
            A, surfs = res
            sm2 = 4 * (a**2).sum(); ferr = cap = 0.; margin = np.inf
            covered = np.zeros(n, bool)
            for _, v, rel, inside in surfs:
                fl, _, mg = flux_and_mass(v, 0., HI, a, rel)
                ferr = max(ferr, abs(fl / (64 * PI * (a[inside]**2).sum()) - 1))
                margin = min(margin, mg); covered |= inside
                # f = 1 on the surface, 0 on its dilation by exp(WIDTH), linear in log r
                for t, w in zip(tn, tw):
                    cap += w / 2 * flux_and_mass(v, WIDTH * (t + 1) / 2, MID, a, rel)[1]
            # the pointwise bound, near every puncture and at random points
            d = rng.normal(size=(200, 3)); d /= np.sqrt((d**2).sum(1))[:, None]
            i = rng.integers(n, size=200)
            x = c[i] + d * (a[i] * np.exp(rng.uniform(-4, 4, 200)))[:, None]
            D = x[:, None] - c; R = np.sqrt((D**2).sum(-1))
            X = 16 * np.einsum("i,pik->pk", a**2, D / R[:, :, None]**3)
            margin = min(margin, ((1 + (a / R).sum(1))**4 / np.sqrt((X**2).sum(1))).min())
            rows.append(dict(n=n, kind=kind, size_over_M=size, surfaces=len(surfs),
                             sum_m2=sm2, area=A / (16 * PI), lower_ratio=16 * PI * sm2 / A,
                             upper_ratio=A / (16 * PI), cutoff_ratio=16 * PI * sm2 / cap,
                             flux_error=ferr, min_psi4_over_X=margin,
                             all_enclosed=bool(covered.all())))
    lo, up, cu = (np.array([r[q] for r in rows]) for q in
                  ("lower_ratio", "upper_ratio", "cutoff_ratio"))
    tests = {
        "every puncture enclosed": all(r["all_enclosed"] for r in rows),
        "sum m_i^2 <= A_upper/16pi": lo.max() <= 1 + 1e-6,
        "A_upper/16pi <= M^2": up.max() <= 1 + 1e-6,
        "|X| <= psi^4 at samples": min(r["min_psi4_over_X"] for r in rows) >= 1 - 1e-9,
        "flux of X is 64 pi sum a_i^2": max(r["flux_error"] for r in rows) < 1e-4,
        "cutoff integral >= 16 pi sum m_i^2": cu.max() <= 1 + 1e-6}
    tests = {name: bool(ok) for name, ok in tests.items()}
    summary = dict(configurations=len(rows), all_groupings_tried=retried, seed=33, M=1, tests=tests, **{
        name: dict(min=x.min(), median=float(np.median(x)), max=x.max()) for name, x in
        (("lower_ratio", lo), ("upper_ratio", up), ("cutoff_ratio", cu))},
        max_flux_error=max(r["flux_error"] for r in rows),
        min_psi4_over_X=min(r["min_psi4_over_X"] for r in rows))
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "benchmarks",
                           "sandwich_check.json"), "w") as fh:
        json.dump(dict(summary=summary, rows=rows), fh, indent=1)
    print(json.dumps(summary, indent=1)); print(f"{time.time() - t0:.1f} s")
    bad = [name for name, ok in tests.items() if not ok]
    print("[FAIL] " + "; ".join(bad) if bad else f"[PASS] sandwich holds on {len(rows)} samples")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
