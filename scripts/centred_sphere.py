"""One sphere about the centre of mass (the numbers behind CentredSphere.lean).

Units S = M/2 = 1. All punctures lie within eta of their centre of mass, and the sphere has radius 1.
Computes its area for random clusters of 2 to 6 holes and compares it with the bound proved in
Lean. A check on samples; the proof does not depend on it.
"""
import numpy as np


def bound(e):
    """centredConstant: bound for area / 16 pi M^2."""
    w = e * e / (1 - e)
    return 1 + (24 + 8 * w + w * w) / 16 * e**4 / (5 * (1 - e * e))


x, w = np.polynomial.legendre.leggauss(60)
ph = np.arange(120) * np.pi / 60
s = np.sqrt(1 - x * x)
P = np.stack([np.outer(s, np.cos(ph)), np.outer(s, np.sin(ph)), np.outer(x, 0 * ph + 1)], -1)
P, W = P.reshape(-1, 3), np.repeat(w, 120) / 240
g = np.random.default_rng(0)
rows = []
for _ in range(4000):
    n = g.integers(2, 7)
    a = g.dirichlet(np.ones(n) * g.choice([.2, 1, 5]))
    c = g.normal(size=(n, 3)) * g.choice([[1, 1, 1], [1, .01, .01]])      # in space, or on a line
    c -= a @ c
    e = g.uniform(.05, .65)
    c *= e / np.linalg.norm(c, axis=1).max()
    u = (a / np.linalg.norm(P[:, None] - c, axis=2)).sum(1)
    area = W @ (1 + u)**4 / 16
    assert 1 - 1e-9 < area <= bound(e) + 1e-9, (a, c, area, bound(e))
    rows.append((area - 1) / (bound(e) - 1))
flux = (27 * 7**.5 / 64)**.5
E = np.linspace(.01, .9, 89001)
last = E[bound(E)**.5 < flux].max()
assert bound(.5)**.5 < 1.0147 and last > .62
print(f"largest (area - 1) / (bound - 1): {max(rows):.3f}")
print(f"constant at eta = 1/2: {bound(.5)**.5:.4f}; below {flux:.4f} up to {last / 2:.4f} M")
print(f"[PASS] {len(rows)} clusters within the bound; no round sphere here has area below 16 pi M^2")
