"""Random spherically symmetric data, with and without the dominant energy condition (DEC).

In the area radius r, with horizon at r = 1: h^2 = 1 - 2m/r + p^2, and the constraints give
4 pi r^2 mu = m'(r) + 4 pi r^2 J p / h. DEC holds iff m' >= 4 pi r^2 (|J| - J p / h).
Ratio = A / (16 pi M^2); the Penrose inequality says ratio <= 1.
"""
import json
import numpy as np

rng = np.random.default_rng(0)
r = 1 + np.geomspace(1e-4, 1e4, 1500)
stat = {"dec": [], "no_dec": []}
for i in range(20000):
    bumps = lambda s: sum(s * rng.normal() * np.exp(-((np.log(r) - rng.uniform(0, 3))
                          / rng.uniform(.1, 1))**2) for _ in range(3))
    p = bumps(.3) / r
    dm = bumps(.15) / r**2
    J4 = bumps(.05) / r**2                       # 4 pi r^2 J
    if i % 2:                                    # enforce DEC, often saturating it
        p0 = np.abs(p)
        dm = np.abs(dm) * rng.integers(0, 2)
    m = .5 + np.concatenate([[0], np.cumsum(.5 * (dm[1:] + dm[:-1]) * np.diff(r))])
    h2 = 1 - 2 * m / r + p**2
    if h2.min() <= 0 or np.any(h2 < p**2):       # outside must be untrapped
        continue
    floor = np.abs(J4) - J4 * p / np.sqrt(h2)
    if i % 2:
        J4 = J4 * min(1, np.min(np.where(floor > 1e-15, dm / np.maximum(floor, 1e-15), 1)))
        floor = np.abs(J4) - J4 * p / np.sqrt(h2)
    M = m[-1]
    if M <= 0:
        continue
    ok = np.all(dm >= floor - 1e-12)
    stat["dec" if ok else "no_dec"].append(1 / (2 * M)**2)
out = {k: dict(samples=len(v), max_ratio=float(max(v)), violations=int(sum(a > 1 + 1e-9 for a in v)))
       for k, v in stat.items()}
json.dump(out, open("benchmarks/spherical_adversary.json", "w"), indent=1)
print(json.dumps(out))
assert out["dec"]["violations"] == 0 and out["no_dec"]["violations"] > 0
print("[PASS] no violation under DEC; violations appear once DEC is dropped")
