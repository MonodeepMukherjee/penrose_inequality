"""Area of the surface r = S (1 + (5/7) q P_2(cos t)) around tight clusters of holes on a line.

Units S = sum alpha = 1, M = 2. Heights z_i with centre of mass 0 and |z_i| <= 1/40 = M/80,
q = sum alpha_i z_i^2. Gauss-Legendre quadrature of the exact area, for random clusters of 2 to 12
holes and for lopsided pairs. AreaCollinear.lean proves area <= 16 pi M^2 = 64 pi; here
  gain   (1 - area / 64 pi) / q^2, which must be >= 0; the second-order value is 2/35,
  sphere the same for the round sphere r = 1, which is negative: the sphere has too much area.
"""
import json
import numpy as np

rng = np.random.default_rng(3)
X, W = np.polynomial.legendre.leggauss(60)


def area(a, z, k):
    """Area / 64 pi of r = 1 + k P_2."""
    r, dr = 1 + k * (3 * X**2 - 1) / 2, 3 * k * X
    psi = 1 + (a / np.sqrt(r[:, None]**2 - 2 * np.outer(r * X, z) + z**2)).sum(1)
    return np.sum(W * psi**4 * r * np.sqrt(r**2 + (1 - X**2) * dr**2)) / 32


if __name__ == "__main__":
    gains, spheres = [], []
    for n in range(4000):
        h = int(rng.integers(2, 13))
        a = rng.dirichlet(np.full(h, rng.choice([.2, 1, 5]))) + 1e-9
        a /= a.sum()
        z = rng.uniform(-1, 1, h)
        z -= a @ z
        z *= rng.uniform(.4, 1) / 40 / np.abs(z).max()
        q = a @ z**2
        if q < 1e-5:                       # the gain, about q^2, would drown in rounding errors
            continue
        gains.append((1 - area(a, z, 5 / 7 * q)) / q**2)
        spheres.append((1 - area(a, z, 0)) / q**2)
    out = dict(clusters=len(gains), gain_min=min(gains), gain_max=max(gains),
               sphere_min=min(spheres), sphere_max=max(spheres))
    with open("benchmarks/collinear_cluster.json", "w") as fh:
        json.dump(out, fh, indent=1)
    print(out)
    ok = out["clusters"] > 1000 and out["gain_min"] > 0 and out["sphere_max"] < 0
    print("PASS" if ok else "FAIL")
    raise SystemExit(not ok)
