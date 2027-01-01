"""Numerical check of the flux, volume and final bounds in the 49/48 proof, on random clusters of 1 to 8 punctures.

Units: S = sum alpha = 1, u = sum alpha_i / |x - c_i|, psi = 1 + u. The test function is
f = F(u), F' = (1 + z)^-8 / I on z >= 3/4, I = (4/7)^7 / 7. Integrals over R^3 by randomized
quasi-Monte Carlo, with the error estimated from independent scrambles.
  flux      int F'(u) |grad u|^2                 = 4 pi
  volume    |{u >= s}| / (4 pi / 3 s^3)         <= 1
  trial     int psi^4 |grad f| / 64 pi          <= (49/48)^2, an upper bound for A / 16 pi M^2
"""
import json
import numpy as np
from scipy.stats import qmc

I = (4 / 7)**7 / 7
BOUND = (49 / 48)**2
LEVELS = (.1, .25, .75, 2., 6.)
rng = np.random.default_rng(1)


def run(a, c, m, seed):
    """One scramble: points from the mixture sum a_i * (density R / (4 pi r^2 (r + R)^2))."""
    p = qmc.Sobol(4, scramble=True, rng=seed).random_base2(m)
    i = np.minimum(np.searchsorted(np.cumsum(a), p[:, 0]), len(a) - 1)
    R = 1.0
    r = R * p[:, 1] / (1 - p[:, 1]); ct = 2 * p[:, 2] - 1; st = np.sqrt(1 - ct * ct)
    x = c[i] + r[:, None] * np.stack([st * np.cos(2 * np.pi * p[:, 3]),
                                      st * np.sin(2 * np.pi * p[:, 3]), ct], 1)
    v = x[:, None] - c; d = np.linalg.norm(v, axis=2)
    dens = (a * R / (4 * np.pi * d**2 * (d + R)**2)).sum(1)
    u = (a / d).sum(1); g2 = (((a / d**3)[..., None] * v).sum(1)**2).sum(1)
    F = np.where(u >= .75, (1 + u)**-8., 0) / I
    return np.array([np.mean(F * g2 / dens) / (4 * np.pi),
                     np.mean((1 + u)**4 * F * np.sqrt(g2) / dens) / (64 * np.pi)]
                    + [np.mean((u >= s) / dens) / (4 * np.pi / 3 / s**3) for s in LEVELS])


if __name__ == "__main__":
    rows = []
    for k in range(60):
        n = 1 if k == 0 else int(rng.integers(2, 9))
        a = rng.random(n)**2 + .02; a /= a.sum()
        c = rng.normal(size=(n, 3)) * 10**rng.uniform(-1.5, 1.2)
        t = np.array([run(a, c, 15, 100 * k + j) for j in range(6)])
        mean, err = t.mean(0), t.std(0, ddof=1) / np.sqrt(6)
        sep = min((np.linalg.norm(c[i] - c[j]) for i in range(n) for j in range(i)), default=0)
        rows.append(dict(holes=n, min_distance_over_M=sep / 2, flux=mean[0], trial=mean[1],
                         volume=dict(zip(map(str, LEVELS), mean[2:])), max_error=err.max()))
        assert abs(mean[0] - 1) < 5 * err[0] + 2e-3, rows[-1]
        assert mean[1] <= BOUND + 5 * err[1], rows[-1]
        # a level set is counted by points, so its ratio has a resolution of a few 1 / count
        count = 2**15 * np.array([1 / (1 + s) for s in LEVELS])
        assert (mean[2:] <= 1 + 5 * err[2:] + 3 / count).all(), rows[-1]
    json.dump(dict(bound=BOUND, rows=rows), open("benchmarks/near_sharp.json", "w"), indent=1)
    tr = [t["trial"] for t in rows]
    print(f"one hole: trial {tr[0]:.5f}; all clusters: trial {min(tr):.5f} to {max(tr):.5f}, "
          f"bound (49/48)^2 = {BOUND:.5f}")
    print(f"flux / 4 pi S: {min(t['flux'] for t in rows):.5f} to {max(t['flux'] for t in rows):.5f}"
          f"; largest volume ratio {max(max(t['volume'].values()) for t in rows):.5f}"
          f"; largest standard error {max(t['max_error'] for t in rows):.1e}")
    print(f"[PASS] {len(rows)} clusters")
