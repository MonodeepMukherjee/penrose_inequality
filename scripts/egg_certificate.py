#!/usr/bin/env python3
"""Sample check of the egg tables in EggNear.lean and EggFar.lean (S = M / 2 = 1).

Reads the integer tables and checks in floating point, on a grid, that they bound the two
potentials and the slope factor, that the holes are inside, and that area <= certified mean <= 1, in
units of 16 pi M^2. Lean proves all of this; here the formulas are written out a second time.
"""
import json
import re
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent / "PenroseInequality"
T, W = np.polynomial.legendre.leggauss(80)
ok = True
for name in ("EggNear", "EggFar"):
    src = (ROOT / f"{name}.lean").read_text().split("def box : EggBox where")[1].split("set_option")[0]
    B = {k: json.loads(v) for k, v in re.findall(r"(\w+) :=\s*([-\d\[][-\d\[\],\s]*)", src)}
    N, M = B["N"], B["M"]

    def one(p, y):
        return sum(k * y**i for i, k in enumerate(p))

    def two(p, x, y):
        return sum(one(r, y) * x**i for i, r in enumerate(p))

    def three(p, t, x, y):
        return sum(two(r, x, y) * t**i for i, r in enumerate(p)) / M

    low, area, cert, inside = np.inf, 0.0, 0.0, 0.0
    for X in np.linspace(0, 1, 41):
        for Y in np.linspace(0, 1, 21):
            a, b, q = one(B["a"], X) / N, one(B["b"], X) / N, one(B["q"], Y) / N
            c = [two(B[f"c{k}"], X, Y) / N for k in range(4)]
            p = np.polyval(c[::-1], T)
            dp = np.polyval([3 * c[3], 2 * c[2], c[1]], T)
            f = (p / np.sqrt(1 - 2 * a * p * T + (a * p)**2), p / np.sqrt(1 + 2 * b * p * T + (b * p)**2),
                 np.sqrt(p**2 + (1 - T**2) * dp**2) / p**3)
            g = [three(B[k], T, X, Y) for k in ("light", "heavy", "slope")]
            low = min(low, *((v - u).min() for u, v in zip(f, g)))
            area = max(area, (W * f[2] * (1 + q * f[0] + (1 - q) * f[1])**4).sum() / 32)
            cert = max(cert, (W * g[2] * (1 + q * g[0] + (1 - q) * g[1])**4).sum() / 32)
            inside = max(inside, a * sum(c), b * (c[0] - c[1] + c[2] - c[3]))
    good = low > -1e-12 and area <= cert + 1e-12 and cert < 1 + 1e-12 and inside < 1
    ok &= good
    print(f"{name}: least slack {low:.1e}, largest area {area:.6f}, certified {cert:.6f}, inside {inside:.3f}")
print("[PASS]" if ok else "[FAIL]")
sys.exit(not ok)
