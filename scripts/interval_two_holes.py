#!/usr/bin/env python3
"""Interval-arithmetic check: two equal holes, one explicit surface of area <= 16 pi M^2, d <= 0.72 M.

Data (K = 0): psi = 1 + (1/2)/|x - c e| + (1/2)/|x + c e|, so S = 1, M = 2, and the coordinate
distance of the punctures is d = 2c = c M (c IS d/M).  Scaling gives every other M.

Surface: r = R(z) = p0 + p1 z^2 + p2 z^4 about the midpoint, z = cos(angle to the axis), with
dyadic p.  Its area is exactly 4 pi F(c), where
    F(c) = int_0^1 psi^4 R sqrt(R^2 + (1 - z^2) R'(z)^2) dz,        16 pi M^2 = 64 pi,
so the claim "area <= 16 pi M^2" is F(c) <= 16.

Part A, c in [0.05, 0.72] (contains the briefed [0.3, 0.72]).  The range is cut into cells.  On a
cell with midpoint m and half width h, F(c) <= F(m) + h sup|F'|.  F(m) is enclosed by the midpoint
rule in z with its second-derivative remainder (Taylor jets in z); F' by an interval sum.  The
code also checks R > 0 on [0, 1] and R(1) > c: the surface is an embedded sphere (a radial
graph) with both punctures inside.

Part B, c in (0, 0.05].  Here R = 1 + c^2 (-3/8 + (17/16) z^2).  By hand: F is even in c, F(0) = 16,
and the c^2 coefficient is 0 (r = 1 is critical for the area in 1 + 1/r, and the c^2 term
P_2(z)/r^3 of psi has mean 0).  So F(c) = 16 + c^4 F4(t), 0 < t < c, with F4 = F''''/4!, and
interval jets in c, on 64 cells in c, show F4 < 0 on [0, 0.05].  (R(1) > 1 > c and R > 0 are clear.)

Controls: the coordinate sphere r = 1 at c = 0.5 must be certified to have F > 16, and a
floating-point Gauss rule must fall inside the enclosures of F(m).

ROUNDING: every +, -, *, /, sqrt is an IEEE binary64 operation followed by one nextafter step
outwards, and sums use math.fsum plus one step.  That is rigorous if numpy rounds these five
operations to nearest (IEEE 754) and fsum is correctly rounded; no exp/log/trig is used.  The
surface coefficients come from a non-rigorous optimiser, which does not matter: any p is allowed.

NOT PROVED HERE: nothing is machine-checked in Lean (the change of variables and the Part B
facts are on paper; numpy and this file are trusted).  Only equal masses, two holes, K = 0.
Bray (2001) already proved the sharp inequality for all such data.  An upper bound for one surface
bounds the least enclosing area from above; it does not compute it.
"""
import json
import math
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np  # noqa: E402
from scipy.optimize import minimize  # noqa: E402

C_MIN, C_MAX, NZ, NZ_B, NC_B = 0.05, 0.72, 1024, 1024, 64
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "benchmarks",
                   "interval_two_holes.json")


def dn(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class I:
    """Array of closed intervals with outward rounding."""

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, float)
        self.hi = self.lo if hi is None else np.asarray(hi, float)

    def __add__(self, o):
        o = iv(o)
        return I(dn(self.lo + o.lo), up(self.hi + o.hi))

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, o):
        return self + (-iv(o))

    def __mul__(self, o):
        o = iv(o)
        q = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(dn(np.minimum(np.minimum(q[0], q[1]), np.minimum(q[2], q[3]))),
                 up(np.maximum(np.maximum(q[0], q[1]), np.maximum(q[2], q[3]))))

    __radd__, __rmul__ = __add__, __mul__

    def sqr(self):
        a, b = np.abs(self.lo), np.abs(self.hi)
        small = np.where((self.lo <= 0) & (self.hi >= 0), 0.0, np.minimum(a, b))
        big = np.maximum(a, b)
        return I(np.maximum(dn(small * small), 0.0), up(big * big))

    def inv(self):
        if not np.all(self.lo > 0):
            raise ArithmeticError("inverse of an interval that is not positive")
        return I(dn(1.0 / self.hi), up(1.0 / self.lo))

    def sqrt(self):
        if not np.all(self.lo > 0):
            raise ArithmeticError("square root of an interval that is not positive")
        return I(dn(np.sqrt(self.lo)), up(np.sqrt(self.hi)))

    def total(self):
        """Enclosure (two floats) of the sum of all entries."""
        lo, hi = math.fsum(np.ravel(self.lo)), math.fsum(np.ravel(self.hi))
        if not (math.isfinite(lo) and math.isfinite(hi)):
            raise ArithmeticError("non-finite sum")
        return math.nextafter(lo, -math.inf), math.nextafter(hi, math.inf)


def iv(x):
    return x if isinstance(x, I) else I(x)


class Jet:
    """Truncated Taylor series; entry k encloses (k-th derivative)/k!."""

    def __init__(self, t):
        self.t = [iv(x) for x in t]

    def __add__(self, o):
        if not isinstance(o, Jet):
            return Jet([self.t[0] + o] + self.t[1:])
        return Jet([a + b for a, b in zip(self.t, o.t)])

    def __neg__(self):
        return Jet([-a for a in self.t])

    def __mul__(self, o):
        if not isinstance(o, Jet):
            return Jet([a * o for a in self.t])
        out = []
        for k in range(len(self.t)):
            s = self.t[0] * o.t[k]
            for j in range(1, k + 1):
                s = s + self.t[j] * o.t[k - j]
            out.append(s)
        return Jet(out)

    def sqr(self):
        r = self * self
        r.t[0] = self.t[0].sqr()
        return r

    def inv(self):
        g = [self.t[0].inv()]
        for k in range(1, len(self.t)):
            s = self.t[1] * g[k - 1]
            for j in range(2, k + 1):
                s = s + self.t[j] * g[k - j]
            g.append(-(s * g[0]))
        return Jet(g)

    def sqrt(self):
        g = [self.t[0].sqrt()]
        half = (g[0] * 2.0).inv()
        for k in range(1, len(self.t)):
            s = self.t[k]
            for j in range(1, k):
                s = s - g[j] * g[k - j]
            g.append(s * half)
        return Jet(g)


def integrand(R, Rz, z, c, one_minus_z2):
    """psi^4 R sqrt(R^2 + (1-z^2) Rz^2) for jets (or intervals) R, Rz, z, c."""
    zc, perp = z * c, one_minus_z2 * c.sqr()
    u = (((R + (-zc)).sqr() + perp).sqrt().inv() + ((R + zc).sqr() + perp).sqrt().inv()) * 0.5
    return (u + 1.0).sqr().sqr() * (R * (R.sqr() + one_minus_z2 * Rz.sqr()).sqrt())


def surface(p, z):
    w = z.sqr()
    R = (w * p[2] + p[1]) * w + p[0]
    return R, (w * (4.0 * p[2]) + 2.0 * p[1]) * z, -w + 1.0


def F_at(p, c):
    """Enclosure of F at the single double c, by the midpoint rule with remainder."""
    h = 1.0 / NZ  # NZ is a power of two: nodes are exact doubles
    e = np.arange(NZ + 1) * h
    jets = []
    for z0 in (I(e[:-1] + h / 2), I(e[:-1], e[1:])):
        z = Jet([z0, I(np.ones(NZ)), I(np.zeros(NZ))])
        jets.append(integrand(*surface(p, z)[:2], z, _const(c), surface(p, z)[2]))
    return (jets[0].t[0] * h + jets[1].t[2] * (I(h) * h * h * I(12.0).inv())).total()


def _const(c):
    return Jet([I(np.full(NZ, c)), I(np.zeros(NZ)), I(np.zeros(NZ))])


def dF_bound(p, lo, hi):
    """Upper bound of |F'| on [lo, hi]; also checks R > 0 and R(1) > hi."""
    h = 1.0 / NZ
    e = np.arange(NZ + 1) * h
    zi = I(e[:-1], e[1:])
    R, Rz, q = surface(p, zi)
    if not np.all(R.lo > 0) or not surface(p, I(1.0))[0].lo > hi:
        raise ArithmeticError("surface not shown to enclose the punctures")
    zero = I(np.zeros(NZ))
    c = Jet([I(np.full(NZ, lo), np.full(NZ, hi)), I(np.ones(NZ))])
    f = integrand(Jet([R, zero]), Jet([Rz, zero]), Jet([zi, zero]), c, Jet([q, zero]))
    a, b = (f.t[1] * h).total()
    return max(abs(a), abs(b))


GX, GW = np.polynomial.legendre.leggauss(60)
GX, GW = (GX + 1) / 2, GW / 2


def F_float(p, c):
    z = GX
    r, rz = p[0] + p[1] * z**2 + p[2] * z**4, 2 * p[1] * z + 4 * p[2] * z**3
    u = 1 + .5 / np.sqrt(r * r - 2 * r * c * z + c * c) + .5 / np.sqrt(r * r + 2 * r * c * z + c * c)
    return float(np.dot(GW, u**4 * r * np.sqrt(r * r + (1 - z * z) * rz**2)))


def part_a():
    edges = [C_MIN]
    while edges[-1] < C_MAX:
        edges.append(edges[-1] + min(0.01, 0.12 * edges[-1]**2))
    if edges[-1] - C_MAX > 0.006:
        edges.pop()
    edges[0], edges[-1] = math.nextafter(C_MIN, 0), math.nextafter(C_MAX, 1)
    rows, guess = [], np.array([1.0, 0.0, 0.0])
    for lo, hi in zip(edges, edges[1:]):
        m = 0.5 * (lo + hi)
        guess = minimize(F_float, guess, args=(m,), method="BFGS").x
        p = [float(x) for x in np.round(guess * 4096) / 4096]
        half = math.nextafter(max(hi - m, m - lo), math.inf)
        enc = F_at(p, m)
        bound = I(enc[1]) + I(half) * dF_bound(p, lo, hi)
        ok = float(bound.hi) <= 16.0 and enc[0] - 1e-10 <= F_float(p, m) <= enc[1] + 1e-10
        rows.append({"d_over_M": [lo, hi], "p": p, "F_mid": list(enc),
                     "ratio_upper": math.nextafter(float(bound.hi) / 16.0, math.inf),
                     "ok": bool(ok)})
    return rows


def taylor_c(lo, hi):
    """Enclosures of F^(k)/k! on [lo, hi], k = 0..4, for the Part B surface."""
    h = 1.0 / NZ_B
    e = np.arange(NZ_B + 1) * h
    z, zero, one = I(e[:-1], e[1:]), I(np.zeros(NZ_B)), I(np.ones(NZ_B))
    cj = Jet([I(np.full(NZ_B, lo), np.full(NZ_B, hi)), one, zero, zero, zero])

    def const(x):
        return Jet([x, zero, zero, zero, zero])
    w = z.sqr()
    c2 = cj.sqr()
    R = c2 * (w * 1.0625 + (-0.375)) + 1.0
    f = integrand(R, c2 * (z * 2.125), const(z), cj, const(-w + 1.0))
    return [list((t * h).total()) for t in f.t]


def part_b():
    """Enclosure of F4 on [0, C_MIN], and of the low coefficients at c = 0 as a cross-check."""
    top = math.nextafter(C_MIN, 1)
    e = [top * k / NC_B for k in range(NC_B)] + [top]
    f4 = [taylor_c(a, b)[4] for a, b in zip(e, e[1:])]
    return [min(x[0] for x in f4), max(x[1] for x in f4)], taylor_c(0.0, 0.0)


def main():
    t0 = time.time()
    rows, (f4, at0) = part_a(), part_b()
    joined = all(a["d_over_M"][1] == b["d_over_M"][0] for a, b in zip(rows, rows[1:]))
    covered = joined and rows[0]["d_over_M"][0] < C_MIN and rows[-1]["d_over_M"][1] > C_MAX
    sphere = F_at([1.0, 0.0, 0.0], 0.5)
    checks = {"part_A_all_cells": all(r["ok"] for r in rows), "part_A_cells_cover": covered,
              "part_B_F4_negative": f4[1] < 0,
              "part_B_low_coefficients_consistent": at0[0][0] <= 16 <= at0[0][1]
              and all(at0[k][0] <= 0 <= at0[k][1] for k in (1, 2, 3)),
              "control_sphere_rejected": sphere[0] > 16}
    brief = [r for r in rows if r["d_over_M"][1] > 0.3]
    res = {"claim": "two equal holes, K=0: explicit surface area <= 16 pi M^2, 0 < d <= 0.72 M",
           "rounding": "outward (nextafter) on IEEE binary64 + - * / sqrt and fsum",
           "checks": checks, "cells": len(rows), "part_B_F4_enclosure": f4,
           "part_B_taylor_at_0": at0,
           "control_sphere_F_at_c_0.5": list(sphere),
           "worst_ratio_upper_all": max(r["ratio_upper"] for r in rows),
           "worst_ratio_upper_0.3_to_0.72": max(r["ratio_upper"] for r in brief), "rows": rows}
    with open(OUT, "w") as fh:
        json.dump(res, fh, indent=1)
        fh.write("\n")
    print({k: v for k, v in res.items() if k != "rows"})
    print(f"{time.time() - t0:.1f} s")
    return 0 if all(checks.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
