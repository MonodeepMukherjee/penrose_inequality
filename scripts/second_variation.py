"""Check the quadratic form of PenroseInequality/SecondVariation.lean against the exact area.

psi = 1 + S/r + eps Y (S/r)^(l+1), surface r = S exp(eta Y), mean square of Y equal to 1.
"""
import json
import numpy as np
from numpy.polynomial import legendre as L

x, w = L.leggauss(80)


def q_numeric(l, eta, eps):
    c = np.zeros(l + 1); c[l] = np.sqrt(2 * l + 1)
    Y, dY = L.legval(x, c), L.legval(x, L.legder(c))
    grad2 = eta**2 * (1 - x**2) * dY**2
    W = eta * Y
    psi = 1 + np.exp(-W) + eps * Y * np.exp(-(l + 1) * W)
    return 0.5 * np.sum(w * psi**4 * np.exp(2 * W) * np.sqrt(1 + grad2)) - 16


rows = []
for l in (1, 2, 3, 5):
    for t in (0.0, 0.5, (2 * l + 1) / (l * l + l + 1), 1.5):   # eta = t eps
        e = 1e-3
        num = (q_numeric(l, t * e, e) + q_numeric(l, -t * e, -e)) / (2 * e * e)
        exact = 8 * (l * l + l + 1) * t * t - 16 * (2 * l + 1) * t + 24
        rows.append(dict(l=l, t=t, numeric=num, formula=exact))
        assert abs(num - exact) < 2e-3 * (1 + abs(exact)), rows[-1]
json.dump(rows, open("benchmarks/second_variation.json", "w"), indent=1)
print(f"[PASS] second variation: {len(rows)} cases agree with the formula")
