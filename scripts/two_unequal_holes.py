"""Two unequal black holes inside one ellipsoid (the numbers behind TwoUnequal.lean).

Units S = M/2 = 1, centre of mass at 0, mass shares q and 1 - q, holes at z1 = (1 - q) d and
-z2 = -q d, v = z1 z2. The ellipsoid has half-axes 1 + 7v/10 and 1 - 37v/100. This script recomputes
its area directly from the surface, tests the polynomial bounds at random points (read from
TwoUnequalCertificate.lean), and searches for the best ellipsoid for more unequal masses.

How the coefficients were found: the Taylor polynomial of 1/r up to third order in d is kept exactly.
The remaining coefficients solve a linear program that minimises the largest (area bound - 1) / v^2
over sample configurations, subject to (polynomial - 1/r) >= 3e-4 d^4 on sample points, and are
rounded to four decimals. The proof depends neither on this script nor on that program.
"""
import os
import re
import sys
import numpy as np
from scipy.optimize import minimize

x, w = np.polynomial.legendre.leggauss(200)


def area(A, B, q, d, shift=0.):
    """Area over 16 pi M^2 of the ellipsoid with half-axes A (along) and B (across)."""
    if min(A, B) <= 0 or A - abs(shift) <= max(q, 1 - q) * d:
        return 9.
    s2, z = 1 - x * x, shift + A * x
    psi = 1 + q / np.sqrt(B*B*s2 + (z - (1-q)*d)**2) + (1-q) / np.sqrt(B*B*s2 + (z + q*d)**2)
    return (w * psi**4 * B * np.sqrt(A*A*s2 + B*B*x*x)).sum() / 32


worst = -9.
for q in np.linspace(1/3, 2/3, 20):
    for d in np.linspace(.1, 1.22, 20):
        v = q * (1 - q) * d * d
        worst = max(worst, (area(1 + .7*v, 1 - .37*v, q, d) - 1) / v**2)
print(f"400 pairs, mass ratio up to 2, d up to 0.61 M: (area - 1) / v^2 at most {worst:.4f}")

src = open(os.path.join(os.path.dirname(__file__), "..", "PenroseInequality",
                        "TwoUnequalCertificate.lean"), encoding="utf-8").read()


def poly(name, args):
    body = re.search(rf"def {name} .*?:=\n(.*?)\n\n", src, re.S)[1].replace("^", "**")
    return eval(f"lambda {args}: " + " ".join(body.split()), {})


dist, stretch = poly("distPoly", "v, z, t"), poly("stretchPoly", "v, τ")
rng = np.random.default_rng(0)
q, d, t = rng.uniform(1/3, 2/3, 200000), rng.uniform(.05, 1.22, 200000), rng.uniform(-1, 1, 200000)
z, v = (1 - q) * d, q * (1 - q) * d * d
A, B = 1 + .7*v, 1 - .37*v
g1 = ((dist(v, z, t) - ((B*B*(1 - t*t) + (A*t - z)**2)**-.5)) / d**4).min()
g2 = ((stretch(v, t*t) - B*np.sqrt(A*A*(1 - t*t) + B*B*t*t)) / v**2).min()
print(f"200,000 random points: gaps of the polynomial bounds at least {g1:.1e} d^4 and {g2:.1e} v^2")

print("best ellipsoid (shift allowed), largest area over 16 pi M^2 for d = 0.1 M .. 0.61 M:")
for q in (1/3, .3, .25, .2, .1, .05):
    top = -9.
    for d in np.linspace(.2, 1.22, 8):
        v = q * (1 - q) * d * d
        top = max(top, min(minimize(lambda p: area(*p[:2], q, d, p[2]), [max(1 + k*v, (1-q)*d + .1), 1 - .4*v, 0.],
                                    method="Nelder-Mead", options=dict(maxiter=500, xatol=1e-7,
                                                                       fatol=1e-11)).fun
                           for k in (.7, 1.)))
    print(f"  mass ratio {(1-q)/q:5.2f}: {top:.5f}")
ok = worst < 0 and g1 > 0 and g2 > 0
print("[PASS]" if ok else "[FAIL]")
sys.exit(0 if ok else 1)
