#!/usr/bin/env python3
"""Sample check of the surface and the polynomial tables behind UnequalHoles.lean.

Units S = M / 2 = 1. Reads the tables from UnequalHolesCertificate.lean and checks on a grid that
they bound 1/r and the area factor, that the true area of the ellipsoid is at most the certified
mean, and that this mean is at most 16 (that is, 16 pi M^2). Lean proves all of this; here it is
recomputed in floating point, independently of the Lean definitions of the expressions.
"""
import json
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
SRC = (ROOT / "PenroseInequality/UnequalHolesCertificate.lean").read_text()


def table(name):
    return json.loads(re.search(rf"def {name} : [^\n]*:=\s*(.*?)\n\n", SRC, re.S)[1])


SCALE, QSCALE = table("scale"), table("stretchScale")
LIGHT, HEAVY, STRETCH = table("lightTab"), table("heavyTab"), table("stretchTab")


def ev3(tab, x, y, z):
    return sum(c * x**i * y**j * z**k for i, p in enumerate(tab) for j, q in enumerate(p)
               for k, c in enumerate(q)) / SCALE


def ev2(tab, x, y):
    return sum(c * x**i * y**j for i, p in enumerate(tab) for j, c in enumerate(p)) / QSCALE


t, w = np.polynomial.legendre.leggauss(80)
worst = dict(distance=np.inf, stretch=np.inf, area=0.0, certified=0.0)
for q in np.linspace(0.3, 0.5, 41):          # mass share of the lighter hole
    for d in np.linspace(0, 1.22, 62):       # distance in units of S
        u, v = d / 1.22, (1 - 2 * q) * 5 / 2
        b, b1 = d * (1 - q), d * q           # from the centre of mass: light, heavy
        P, B = 1 + 0.72 * b * b1, 1 - 0.36 * b * b1
        r = np.sqrt(B**2 * (1 - t**2) + (P * t - b) ** 2)
        r1 = np.sqrt(B**2 * (1 - t**2) + (P * t + b1) ** 2)
        T, T1 = ev3(LIGHT, u * t, u**2, v), ev3(HEAVY, -u * t, u**2, v)
        G = B * np.sqrt(P**2 * (1 - t**2) + B**2 * t**2)
        E = u**2 * (25 - 4 * v**2)
        Q = ev2(STRETCH, E * t**2, E)
        area = (w * G * (1 + q / r + (1 - q) / r1) ** 4).sum() / 2
        cert = (w * Q * (1 + q * T + (1 - q) * T1) ** 4).sum() / 2
        worst["distance"] = min(worst["distance"], (T * r - 1).min(), (T1 * r1 - 1).min())
        worst["stretch"] = min(worst["stretch"], (Q / G - 1).min())
        worst["area"] = max(worst["area"], area / 16)
        worst["certified"] = max(worst["certified"], cert / 16)
        if d == 1.22 and q == 0.3:
            print(f"q = 0.3, d = 0.61 M: area / 16 pi M^2 = {area / 16:.6f}, certified {cert / 16:.6f}")
print({k: float(v) for k, v in worst.items()})
ok = (min(worst["distance"], worst["stretch"]) > -1e-12 and worst["area"] < 1 + 1e-12
      and worst["certified"] < 1 + 1e-12)
print("[PASS]" if ok else "[FAIL]")
sys.exit(not ok)
