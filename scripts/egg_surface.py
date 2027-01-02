#!/usr/bin/env python3
"""An explicit egg-shaped surface around two unequal black holes (numerics, not a proof).

Units S = M / 2 = 1. The lighter hole has mass share q, the holes are at distance d (in units of M:
d / 2). The origin lies on the axis, 3 d / 5 from the heavier hole. The surface is r = 1 / p(t), t the
cosine of the angle to the lighter hole, p the cubic in t given by `cubic`. For 1/10 <= q <= 1/2 and
d <= 1.22 (0.61 M) its area stays below 16 pi M^2. The area is computed in two ways: with the formula
of StarSurface.lean, and from the surface itself, as a polygon rotated about the axis.
"""
import json
import sys

import numpy as np


def cubic(q, d):
    """Coefficients of p(t), constant term first."""
    v, g = q * (1 - q) * d**2, (3 / 5 - q) * d
    return (1 + g**2 / 2 + 0.357 * v + d**3 * (-0.03 + 0.03 * q) + d**4 * (0.09 - 0.11 * q),
            g + d**3 * (0.13 - 0.41 * q) + d**4 * (0.04 - 0.03 * q),
            g**2 / 2 - 1.071 * v + d**3 * (0.05 - 0.12 * q) + d**4 * (-0.21 + 0.46 * q),
            d**3 * (-0.07 + 0.01 * q) + d**4 * (-0.15 + 0.40 * q))


def p_dp(c, t):
    return c[0] + t * (c[1] + t * (c[2] + t * c[3])), c[1] + t * (2 * c[2] + 3 * t * c[3])


T, W = np.polynomial.legendre.leggauss(120)


def area_formula(q, d):
    """Area / (16 pi M^2), from the integral over the sphere."""
    p, dp = p_dp(cubic(q, d), T)
    a, b = 0.4 * d, -0.6 * d
    psi = 1 + q * p / np.sqrt(1 - 2 * a * p * T + (a * p)**2) \
        + (1 - q) * p / np.sqrt(1 - 2 * b * p * T + (b * p)**2)
    return (W * np.sqrt(p**2 + (1 - T**2) * dp**2) / p**3 * psi**4).sum() / 32


def area_surface(q, d, n=20000):
    """The same from a polygon rotated about the axis."""
    th = np.linspace(0, np.pi, n + 1)
    r = 1 / p_dp(cubic(q, d), np.cos(th))[0]
    z, x = r * np.cos(th), r * np.sin(th)
    zm, xm = (z[1:] + z[:-1]) / 2, (x[1:] + x[:-1]) / 2
    psi = 1 + q / np.hypot(xm, zm - 0.4 * d) + (1 - q) / np.hypot(xm, zm + 0.6 * d)
    return (2 * np.pi * xm * np.hypot(np.diff(x), np.diff(z)) * psi**4).sum() / (64 * np.pi)


worst, gap, low, inside, rows = -np.inf, 0.0, np.inf, 0.0, []
fine = np.linspace(-1, 1, 801)
for q in np.linspace(0.1, 0.5, 81):
    for d in np.linspace(0.02, 1.22, 121):
        c = cubic(q, d)
        rel = (area_formula(q, d) - 1) / (q * (1 - q) * d**2)**2
        low = min(low, p_dp(c, fine)[0].min())
        inside = max(inside, 0.4 * d * p_dp(c, 1)[0], 0.6 * d * p_dp(c, -1)[0])
        if rel > worst:
            worst, at = rel, (q, d)
for q in (0.1, 0.15, 0.2, 0.25, 0.3, 0.5):
    for d in (0.4, 0.8, 1.0, 1.22):
        a, b = area_formula(q, d), area_surface(q, d)
        gap = max(gap, abs(a - b))
        rows.append(dict(q=q, d_over_M=d / 2, area=round(a, 7)))
print(f"largest (area - 1) / v^2: {worst:.4f} at q = {at[0]:.3f}, d = {at[1] / 2:.3f} M")
print(f"two area formulas agree to {gap:.1e}; p >= {low:.3f}; holes inside: {inside:.3f} < 1")
json.dump(dict(worst=worst, rows=rows), open("benchmarks/egg_surface.json", "w"), indent=1)
ok = worst < 0 and gap < 1e-6 and low > 0 and inside < 1
print("[PASS]" if ok else "[FAIL]")
sys.exit(not ok)
