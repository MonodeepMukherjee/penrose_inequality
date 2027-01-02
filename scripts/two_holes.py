"""Two equal black holes inside one ellipsoid (the numbers behind TwoHoles.lean).

Units S = M/2 = 1, holes at +-a on the axis, s = a^2 = (d/M)^2. The ellipsoid has half-axes
1 + 3s/5 and 1 - 2s/5. This script recomputes its area directly from the surface, compares it with
other surfaces, and tests the polynomial bounds of TwoHolesCertificate.lean at random points.
The proof does not depend on this script.
"""
import json
import numpy as np
from scipy.optimize import minimize, minimize_scalar

x, w = np.polynomial.legendre.leggauss(120)


def area(r, dr, a):
    """Area over 16 pi M^2 of the surface r(t), t = cos(theta); dr = dr/dt."""
    psi = 1 + .5 / np.sqrt(r*r + a*a - 2*a*r*x) + .5 / np.sqrt(r*r + a*a + 2*a*r*x)
    return np.sum(w * r * np.sqrt(r*r + (1 - x*x) * dr**2) * psi**4) / 32


def ellipsoid(A, B, a):
    r = (x*x / A**2 + (1 - x*x) / B**2)**-.5
    return area(r, -x * (1/A**2 - 1/B**2) * r**3, a)


def proof(a):
    return ellipsoid(1 + .6*a*a, 1 - .4*a*a, a)


assert abs(proof(0) - 1) < 1e-12                                     # Schwarzschild: equality
rows = []
for d in [.1, .2, .3, .4, .5, .6, .65, .7, 2**-.5]:
    sph = minimize_scalar(lambda R: area(R + 0*x, 0*x, d), bounds=(d*1.001, 2), method="bounded").fun
    con = minimize_scalar(lambda p: ellipsoid(p, np.sqrt(p*p - d*d), d),
                          bounds=(d*1.01, 3), method="bounded").fun
    best = minimize(lambda q: ellipsoid(*q, d), [1 + .6*d*d, 1 - .4*d*d], method="Nelder-Mead",
                    options=dict(xatol=1e-9, fatol=1e-13)).fun
    rows.append(dict(d_over_M=round(d, 4), proof_ellipsoid=proof(d), best_ellipsoid=best,
                     best_confocal_ellipsoid=con, best_round_sphere=sph))
    assert best <= proof(d) + 1e-12 and proof(d) < 1 < min(con, sph)
margin = min((1 - proof(a)) / a**4 for a in np.linspace(.05, 5/7, 200))
assert margin > .044

# the polynomial bounds, at random points
rng = np.random.default_rng(0)
a, t = rng.uniform(0, 5/7, 10**6), rng.uniform(-1, 1, 10**6)
s, y = a*a, a*t
z = y*y
even = (1000 - 100*s - 46*s**2 + (500 + 1267*s - 473*s**2)*z + (-1655 + 1602*s - 99*s**2)*z**2
        + (-1108 + 112*s - 27*s**2)*z**3) / 1000
odd = (1000 + 300*s - 286*s**2 + (-500 + 2209*s - 557*s**2)*z
       + (-2243 + 608*s + 222*s**2)*z**2) / 1000
q = (1000 + 200*s - 238*s**2 + 2*s**3 + (-1000 + 900*s - 403*s**2)*z + (-498 + 714*s)*z**2
     - 302*z**3) / 1000
A, B = 1 + .6*s, 1 - .4*s
r = np.sqrt(B*B*(1 - t*t) + (A*t - a)**2)
g1 = (even + y*odd - 1/r).min()
g2 = (q - B*np.sqrt(A*A*(1 - t*t) + B*B*t*t)).min()
assert g1 > -1e-12 and g2 > -1e-12

json.dump(dict(rows=rows, min_margin_over_a4=margin), open("benchmarks/two_holes.json", "w"), indent=1)
print("d/M     proof     best ellipsoid  confocal  round sphere   (area / 16 pi M^2)")
for k in rows:
    print("{d_over_M:<7} {proof_ellipsoid:.6f}  {best_ellipsoid:.6f}        "
          "{best_confocal_ellipsoid:.6f}  {best_round_sphere:.6f}".format(**k))
print(f"[PASS] one ellipsoid is enough up to d = M/sqrt2; 1 - area >= {margin:.4f} (d/M)^4")
