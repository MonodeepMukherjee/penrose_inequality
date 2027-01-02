#!/usr/bin/env python3
"""Spin and unequal masses: numbers and two figures for M13 and M14.

    python3 scripts/kerr_schwarzschild_sweep.py [--no-figures]

1. Kerr: M^2 = A/16pi + 4 pi J^2/A for the exact horizon area (KerrHorizon.lean).
2. One spinning Bowen-York puncture, solved by spectral elements and compared with the separate
   solver of bowen_york_spin.py. J/M^2 stays below about 0.928 for these data however large J is,
   so the range from there to 0.99 is covered by Kerr only.
3. Two equal spinning punctures without momentum, spins along the axis through both. This is
   initial data at one moment, not an evolution of a merger. K != 0, axisymmetric.
4. The spheres of SchwarzschildBarrier.lean for two unequal holes, recomputed by quadrature.

Floating point, not proofs. Surfaces are found by minimising among axisymmetric star-shaped ones, so
every area is an upper bound for the least enclosing area. Exit status 1 if a check fails.
"""
import json
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from numpy.polynomial import legendre as L
from scipy.interpolate import CubicSpline
from scipy.optimize import minimize
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import LinearOperator, gmres, splu

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import unequal_hole_surfaces as uhs

CAP = 16 * np.pi


def kerr(chi):
    """Horizon area of Kerr over 16 pi M^2."""
    return (1 + np.sqrt(1 - np.asarray(chi)**2)) / 2


def spin_sum(a, chi):
    """(A/16pi + 4 pi J^2/A) / M^2 for a = A / 16 pi M^2."""
    return a + chi * chi / (4 * a)


# ---- Hamiltonian constraint for punctures with spins along the axis ----------------------------

def lobatto(n):
    P = L.Legendre.basis(n - 1)
    x = np.r_[-1, np.sort(P.deriv().roots().real), 1]
    w = 2 / (n * (n - 1) * P(x)**2)
    c = np.array([np.prod(x[i] - np.delete(x, i)) for i in range(n)])
    D = np.array([[0 if i == j else c[i] / c[j] / (x[i] - x[j]) for j in range(n)]
                  for i in range(n)])
    return x, w, D - np.diag(D.sum(1))


class Punctures:
    """psi = 1 + sum m/2|x - c| + u, Laplace(u) = -|Abar|^2 psi^-7 / 8, for holes [(z, m)]."""

    def __init__(self, holes, J, lmax=40, nth=80, n=9):
        self.holes = holes
        mu, self.w = L.leggauss(nth)
        mirror = sorted(holes) == sorted((-z, m) for z, m in holes) and len(set(np.abs(J))) == 1
        self.ls = np.arange(0, lmax + 1, 2 if mirror else 1)
        self.V = L.legvander(mu, lmax)[:, self.ls]
        e = [0.] + list(np.geomspace(1e-3, 1e5, 26))
        for b in {abs(z) for z, m in holes} - {0.}:
            e += [b] + [b * (1 + q) for q in (-.5, -.2, -.08, -.03, -.01, .01, .03, .08, .2, .5)]
        e = np.unique(np.round(e, 13))
        x, w, D = lobatto(n)
        N = (len(e) - 1) * (n - 1) + 1
        self.r, self.q = np.zeros(N), np.zeros(N)
        I, C, K = [], [], []
        for p, (lo, hi) in enumerate(zip(e[:-1], e[1:])):
            h, ix = (hi - lo) / 2, p * (n - 1) + np.arange(n)
            r = (hi + lo) / 2 + h * x
            self.r[ix] = r
            self.q[ix] += h * w
            I.append(np.repeat(ix, n))
            C.append(np.tile(ix, n))
            K.append((D.T @ np.diag(w * r * r / h) @ D).ravel())
        self.K = coo_matrix((np.concatenate(K), (np.concatenate(I), np.concatenate(C))), (N, N))
        r = np.maximum(self.r, 1e-9)[:, None]
        z, s = r * mu, r * np.sqrt(1 - mu * mu)
        self.P = self.singular(s, z)
        a = b = 0
        for (c, m), j in zip(holes, J):
            R = np.hypot(s, z - c)
            a, b = a + 3 * j * s * s / R**5, b + 3 * j * s * (z - c) / R**5
        self.src = (a * a + b * b) / 4                     # |Abar|^2 / 8
        self.solve()

    def singular(self, s, z):
        return 1 + sum(m / 2 / np.hypot(s, z - c) for c, m in self.holes)

    def solve(self, tol=1e-10):
        N, m = len(self.r), len(self.ls)
        ul, rq = np.zeros((N, m)), self.r**2 * self.q
        proj = (self.w[:, None] * self.V) * (2 * self.ls + 1) / 2
        last = np.zeros(N)
        last[-1] = self.r[-1]
        A = [(self.K + diags(l * (l + 1) * self.q + (l + 1) * last)).tocsc() for l in self.ls]
        for it in range(40):                              # Newton, linear steps by GMRES
            psi = self.P + ul @ self.V.T
            f = self.src * psi**-7
            pot = 7 * f / psi
            mean = diags(rq * (pot @ self.w / 2))
            lu = [splu((a + mean).tocsc()) for a in A]

            def apply(v):
                v = v.reshape(N, m)
                x = rq[:, None] * ((pot * (v @ self.V.T)) @ proj)
                return (x + np.column_stack([a @ v[:, k] for k, a in enumerate(A)])).ravel()

            def precondition(v):
                v = v.reshape(N, m)
                return np.column_stack([lu[k].solve(v[:, k]) for k in range(m)]).ravel()

            R = rq[:, None] * (f @ proj) - np.column_stack(
                [a @ ul[:, k] for k, a in enumerate(A)])
            pc = LinearOperator((N * m, N * m), precondition)
            d = gmres(LinearOperator((N * m, N * m), apply), R.ravel(), M=pc, rtol=1e-5,
                      restart=40, maxiter=5)[0].reshape(N, m)
            ul += d
            if abs(d @ self.V.T).max() < tol:
                break
        else:
            raise RuntimeError("constraint solver did not converge")
        f = self.src * (self.P + ul @ self.V.T)**-7
        self.M = sum(m for c, m in self.holes) + 2 * (rq * (f @ self.w / 2)).sum()
        self.u = CubicSpline(self.r, ul)

    def psi(self, s, z):
        r = np.hypot(s, z)
        V = L.legvander(np.clip(z / r, -1, 1), self.ls[-1])[:, self.ls]
        return self.singular(s, z) + (self.u(r) * V).sum(1)


T, W = L.leggauss(80)
NL = 13
LEG = L.legvander(T, NL - 1)
DLEG = np.array([L.legval(T, L.legder(np.eye(NL)[k])) * np.ones_like(T) for k in range(NL)]).T


def surface_area(c, z0, data, ls):
    lr = LEG[:, ls] @ c
    if abs(lr).max() > 6:
        return 1e3
    r, rt = np.exp(lr), DLEG[:, ls] @ c
    el = r * r * np.sqrt(1 + (1 - T * T) * rt * rt)
    return 2 * np.pi * (W * el * data.psi(r * np.sqrt(1 - T * T), z0 + r * T)**4).sum() / CAP


def least(data, z0, r0, ls):
    c = np.zeros(len(ls))
    c[0] = np.log(r0)
    return minimize(surface_area, c, args=(z0, data, ls), method="BFGS", options=dict(gtol=1e-8))


def single(J):
    data = Punctures([(0., 2.)], [J], lmax=16, nth=40)
    a = least(data, 0., 1., np.array([0, 2, 4, 6, 8])).fun / data.M**2
    chi = J / data.M**2
    return dict(chi=chi, ratio=a, with_spin=spin_sum(a, chi))


def binary(x):
    """Two holes of bare mass 1/2 at distance d, spins j and sign * j. Areas over 16 pi M^2."""
    d, j, sign = x
    holes = [(d / 2, .5), (-d / 2, .5)]
    data = Punctures(holes, [j, sign * j], 64, 128)
    change = abs(Punctures(holes, [j, sign * j]).M / data.M - 1)
    c = least(data, 0., .5 + d / 2, np.arange(0, NL, 2))
    tip = np.exp(c.x.sum())
    com = c.fun / data.M**2 if tip > 1.02 * d / 2 and c.fun < 50 else None
    s = least(data, d / 2, .25 * d / (d + .25), np.arange(9))
    near = np.exp(((-1.)**np.arange(9) * s.x).sum())
    sep = 2 * s.fun / data.M**2 if near < d / 2 else None
    a = min(v for v in (com, sep) if v is not None)
    chi = j * (1 + sign) / data.M**2
    return dict(d=d, j=j, sign=sign, M=data.M, d_over_M=d / data.M, chi=chi, common=com,
                separate=sep, ratio=a, with_spin=spin_sum(a, chi), one_surface=bool(a == com),
                resolution_change=change)


# ---- Two unequal holes, K = 0 (units S = M / 2 = 1) ---------------------------------------------

def sharp_distance(y):
    """satelliteDistance of SchwarzschildBarrier.lean, in units of S."""
    return 1 + 9 / 20 * np.sqrt(y) - 3 / 25 * y


def sphere(r, near, far, d, outside=True):
    """Area over 16 pi M^2 of the sphere of radius r about a hole `near`, the other at d."""
    x, w = uhs.T2, uhs.W2
    return (w * (1 + near / r + far / np.sqrt(r * r + d * d - 2 * r * d * x))**4).sum() * r * r / 32


def barrier_spheres(y, d):
    r1, r2 = (1 - y) / (1 + y), y / (2 - 7 / 10 * np.sqrt(y))
    return sphere(r1, 1 - y, y, d) + sphere(r2, y, 1 - y, d)


def near_bound(y, d):
    """The surface behind the constant 1 + y/6, as the square root of its area ratio."""
    if d <= 1:
        return np.sqrt(sphere(1 + 1.5 * y, 1 - y, y, d))
    r1, r2 = (1 - y) / (1 + y), y / 1.75
    return np.sqrt(sphere(r1, 1 - y, y, d) + sphere(r2, y, 1 - y, d))


def best_shapes(x):
    """Best egg-shaped surface and best pair of spheres for light share y at distance d = 2a."""
    y, a = x
    d, best = 2 * a, None
    for c, grow in ((d * y, .02), (a * .5, .05), (a * .8, .1)):
        p = np.zeros(uhs.LMAX + 2)
        p[0], p[1] = c, np.log(max(1, d - c + grow))
        r = minimize(uhs.egg_area, p, args=(y, a), method="BFGS", options=dict(gtol=1e-9))
        v = uhs.egg_area(r.x, y, a, uhs.T2, uhs.W2, uhs.V2, uhs.D2)
        if best is None or v < best[0]:
            best = (v, r.x.tolist())
    f = (lambda p: 9. if min(p) < 1e-6 or sum(p) >= d
         else sphere(p[0], 1 - y, y, d) + sphere(p[1], y, 1 - y, d))
    s = min((minimize(f, q, method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-10))
             for q in ([.7 * d, .1 * d], [.45 * d, .4 * d])), key=lambda r: r.fun)
    return dict(y=y, d_over_M=a, egg=best[0], egg_coeffs=best[1], spheres=float(s.fun),
                radii=s.x.tolist())


SHAPES = [(.5, .5), (.3, .5), (1 / 6, .5), (1 / 11, .5)]


def compute():
    chi = np.linspace(0, .99, 100)
    assert abs(spin_sum(kerr(chi), chi) - 1).max() < 1e-14
    Js = [.25, .5, 1, 1.5, 2, 3, 5, 10, 20, 50, 100, 300, 1000]
    jobs = [(d, j, s) for s in (1, -1) for d in (.05, .15, .3, .5, .7, 1, 1.5, 2.5)
            for j in (0, .05, .1, .2, .4, .8, 2, 6)]
    curve = [(1 / 11, a) for a in (.3, .35, .4, .44, .48, .51, .54, .57, .6, .65)]
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        one = pool.map_async(single, Js)
        two = pool.map_async(binary, jobs, chunksize=2)
        shp = pool.map_async(best_shapes, SHAPES + curve, chunksize=1)
        one, two, shp = one.get(), two.get(), shp.get()
    old = {round(r["J_over_M2"], 6): r for r in
           json.load(open(ROOT / "benchmarks/bowen_york_spin.json"))}
    diff = [abs(r["ratio"] - old[round(r["chi"], 6)]["ratio"]) for r in one
            if round(r["chi"], 6) in old]
    ys = np.linspace(.002, .3, 60)
    sharp = [dict(y=y, d=k * sharp_distance(y), ratio=barrier_spheres(y, k * sharp_distance(y)))
             for y in ys for k in (1, 1.05, 1.2)]
    near = [dict(y=y, d=d, slack=1 + y / 6 - near_bound(y, d))
            for y in np.linspace(.002, .125, 40) for d in np.linspace(.02, 1.4, 70)]
    checks = dict(
        single_vs_other_solver=max(diff), single_compared=len(diff),
        single_max_chi=max(r["chi"] for r in one),
        single_max_with_spin=max(r["with_spin"] for r in one),
        binary_cases=len(two), binary_max_ratio=max(r["ratio"] for r in two),
        binary_max_with_spin=max(r["with_spin"] for r in two),
        binary_resolution_change=max(r["resolution_change"] for r in two),
        binary_max_chi=max(r["chi"] for r in two),
        barrier_cases=len(sharp), barrier_max_ratio=max(r["ratio"] for r in sharp),
        near_cases=len(near), near_min_slack=min(r["slack"] for r in near))
    ok = (checks["single_vs_other_solver"] < 1e-5 and len(diff) >= 8
          and checks["single_max_with_spin"] <= 1 + 1e-6 and checks["binary_max_ratio"] <= 1 + 1e-6
          and checks["binary_resolution_change"] < 5e-4
          and checks["binary_max_with_spin"] <= 1 + 1e-6 and checks["barrier_max_ratio"] <= 1
          and checks["near_min_slack"] >= 0
          and all(min(r["egg"], r["spheres"]) < 1 for r in shp))
    return dict(checks=checks, passed=bool(ok), single=one, binary=two, shapes=shp)


def main():
    out = compute()
    with open(ROOT / "benchmarks/kerr_schwarzschild_sweep.json", "w") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    for r in out["single"]:
        print("one hole    J/M^2 {chi:.4f}  A/16piM^2 {ratio:.6f}  with spin {with_spin:.6f}".format(
            **r), f" Kerr {kerr(r['chi']):.6f}")
    for r in out["binary"]:
        print("two holes   d/M {d_over_M:.3f} J/M^2 {chi:.4f}  A/16piM^2 {ratio:.6f}  with spin "
              "{with_spin:.6f}".format(**r), "one surface" if r["one_surface"] else "two surfaces",
              "aligned" if r["sign"] > 0 else "opposite")
    for r in out["shapes"]:
        print("unequal     light share {y:.4f} d/M {d_over_M:.2f}  egg {egg:.6f}  spheres "
              "{spheres:.6f}".format(**r))
    print(json.dumps(out["checks"], indent=1))
    if "--no-figures" not in sys.argv:
        import kerr_schwarzschild_figures as figures
        figures.draw(out)
    print("[PASS]" if out["passed"] else "[FAIL]")
    return not out["passed"]


if __name__ == "__main__":
    sys.exit(main())
