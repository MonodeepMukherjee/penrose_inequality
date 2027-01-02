"""Two holes with mass ratio 2 to 4 inside one radial surface (the numbers behind TwoUnequalFour.lean).

Units S = M/2 = 1, centre of mass at 0, mass shares q (smaller hole) and 1 - q, holes at (1 - q) d
and -q d on an axis. The surface is R(d, t) omega, t the axis coordinate of the unit vector omega.
This script reads the polynomials R, F, P, Q of each cell from the Lean files. It recomputes the area
from the surface itself, without using F, P, Q. Then it tests at random points that F bounds the
area element, and P and Q the inverse distances.

How the coefficients were found: R minimises the largest (area - 1) / v^2, v = q (1 - q) d^2, by
repeated linear programming. Then F, P and Q solve linear programs with the inequalities above
imposed on sample points, with some slack; where they failed between the samples, points were
added. All coefficients are rounded to fractions. The proof does not depend on any of this.
"""
import os
import re
import sys
import numpy as np

D = 1.22
x, w = np.polynomial.legendre.leggauss(200)
rng = np.random.default_rng(1)
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "PenroseInequality")
bad = False


def read(name):
    src = open(os.path.join(here, name + ".lean"), encoding="utf-8").read()
    num = {k: int(v) for k, v in re.findall(r"^  (sR|sF|sP|u|q₀|q₁) := (-?\d+)$", src, re.M)}
    poly = {}
    for k in "RFPQ":
        body = re.search(rf"^  {k} := \[(.*?)\]\]?\n  \w", src, re.M | re.S).group(1)
        rows = re.findall(r"\[([^\[\]]*)", body)
        poly[k] = [(int(c), int(a), int(b), e) for e, r in enumerate(rows)
                   for c, a, b in re.findall(r"\((-?\d+), (\d+), (\d+)\)", r)]
    return num, poly


def val(p, s, d, q, t):
    return sum(c * d**a * q**b * t**e for c, a, b, e in p) / s


def dval(p, s, d, t):
    return sum(c * e * d**a * t**max(e - 1, 0) for c, a, _, e in p) / s


for name in ("CellQuarterThird", "CellNineFortieths", "CellFifth"):
    n, p = read(name)
    lo, hi = n["q₀"] / n["u"], n["q₁"] / n["u"]

    def geometry(d, q, t):
        r, r1 = val(p["R"], n["sR"], d, 0, t), dval(p["R"], n["sR"], d, t)
        el = r * np.sqrt(r * r + (1 - t * t) * r1 * r1)
        i0 = 1 / np.sqrt(r * r - 2 * r * (1 - q) * d * t + ((1 - q) * d)**2)
        i1 = 1 / np.sqrt(r * r + 2 * r * q * d * t + (q * d)**2)
        return r, el, i0, i1

    worst, inside = -9., 9.
    for q in np.linspace(lo, hi, 20):
        for d in np.linspace(.1, D, 20):
            _, el, i0, i1 = geometry(d, q, x)
            a = (w * el * (1 + q * i0 + (1 - q) * i1)**4).sum() / 32
            worst = max(worst, (a - 1) / (q * (1 - q) * d * d)**2)
            inside = min(inside, geometry(d, q, 1.)[0] - (1 - q) * d, geometry(d, q, -1.)[0] - q * d)
    d, q, t = rng.uniform(0, D, 200000), rng.uniform(lo, hi, 200000), rng.uniform(-1, 1, 200000)
    _, el, i0, i1 = geometry(d, q, t)
    gaps = [(val(p["F"], n["sF"], d, 0, t) - el).min(), (val(p["P"], n["sP"], d, q, t) - i0).min(),
            (val(p["Q"], n["sP"], d, q, t) - i1).min()]
    good = worst < 0 and inside > 0 and min(gaps) > -1e-12
    bad |= not good
    print(f"{name}: smaller mass share {lo:.4f} to {hi:.4f}, 400 pairs: (area - 1) / v^2 at most "
          f"{worst:.4f}, holes inside by {inside:.3f}; 200000 points: least gaps "
          + ", ".join(f"{g:.1e}" for g in gaps) + (" ok" if good else " FAIL"))
sys.exit(bad)
