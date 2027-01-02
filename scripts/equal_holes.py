"""n equal Brill-Lindquist holes, K = 0: areas of the spheres used in PenroseInequality/EqualHoles.lean.

All distances equal the least allowed one, a sqrt((1 + sqrt n)^2 + 1/n), for n = 2, 3, 4 (segment,
triangle, tetrahedron). Random configurations respect it for n up to 12. The total area of the spheres
of radius a/sqrt n must stay below 16 pi M^2. A check on samples; the theorem is proved in Lean.
"""
import sys
import numpy as np

z, w = np.polynomial.legendre.leggauss(40)
p = (np.arange(80) + .5) * np.pi / 40
s = np.sqrt(1 - z**2)
N = np.stack([np.outer(s, np.cos(p)), np.outer(s, np.sin(p)), np.outer(z, np.ones(80))], -1).reshape(-1, 3)
w = np.repeat(w * np.pi / 40, 80)


def ratio(c):
    """Scale c to the least allowed distance with a = 1; return d/M and area/(16 pi M^2)."""
    n = len(c)
    g = np.linalg.norm(c[:, None] - c, axis=2)[np.triu_indices(n, 1)]
    d, r = np.sqrt((1 + n**.5)**2 + 1 / n), n**-.5
    c = c * d / g.min()
    area = sum(r * r * w @ (1 + sum(1 / np.linalg.norm(x + r * N - y, axis=1) for y in c))**4 for x in c)
    return d / (2 * n), area / (64 * np.pi * n * n)


rng, worst = np.random.default_rng(0), 0
T = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1.]])
for n in (2, 3, 4):
    d, q = ratio(T[:n])
    worst = max(worst, q)
    print(f"n={n}  least distance {d:.4f} M  area/16piM^2 {q:.5f}")
for n in range(2, 13):
    worst = max([worst] + [ratio(rng.normal(size=(n, 3)))[1] for _ in range(20)])
print("[PASS]" if worst <= 1 else "[FAIL]", f"largest ratio {worst:.5f}")
sys.exit(0 if worst <= 1 else 1)
