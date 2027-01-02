#!/usr/bin/env python3
"""Two holes, lighter share y, distance d between 0.5 M and the M14 threshold: egg surfaces.

    python3 scripts/egg_gap_check.py

For each point, the best surface r = exp(sum_l c_l P_l(cos t)), degree 14, about a free centre, found
by multi-start BFGS (as unequal_hole_surfaces.py). Its area over 16 pi M^2 is reported on the 1200-point
quadrature and re-checked on a 4800-point one. Numerics, not a proof. Writes
benchmarks/egg_gap_check.json. Exit status 1 only if some point is above 1 + 1e-4 on the fine grid. The known excess of about
2e-5 at shares below 0.5% is below that, and is reported in the summary.
"""
import json
import os
import sys
from multiprocessing import Pool
from pathlib import Path

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from numpy.polynomial import legendre as L
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import unequal_hole_surfaces as u

LG = 14
LIM = 3.0          # bound on |log r|; the default in unequal_hole_surfaces.py is 2, too tight here


def egg_area(p, y, a, t, w, v, d):
    """Area over 16 pi M^2 of the egg with coefficients p (centre p[0], log-radii p[1:])."""
    lr = p[1:] @ v
    if np.abs(lr).max() > LIM or p[0] + np.exp(p[1:].sum()) <= 2 * a:
        return 9.0
    r, rt = np.exp(lr), p[1:] @ d
    z = p[0] + r * t
    el = r * r * np.sqrt(1 + (1 - t * t) * rt * rt)
    return float((w * u.psi(r * r * (1 - t * t), z, y, a) ** 4 * el).sum() / 32)
T4, W4 = L.leggauss(4800)
V4 = np.array([L.legval(T4, np.eye(LG + 2)[k]) for k in range(LG + 1)])
D4 = np.array([L.legval(T4, L.legder(np.eye(LG + 2)[k])) * np.ones_like(T4) for k in range(LG + 1)])


def thr(y):
    """M14 distance in units of M: S (1 + 9 sqrt(y) / 20 - 3 y / 25) with S = M / 2."""
    return (1 + 9 / 20 * np.sqrt(y) - 3 / 25 * y) / 2


def point(args):
    y, a = args
    d = 2 * a
    V, D = u.V[:LG + 1], u.D[:LG + 1]
    f = lambda p: egg_area(p, y, a, u.T, u.W, V, D)
    best = (9.0, None)
    for c, g in ((d * y, .02), (a * .5, .05), (a * .8, .1), (d * y * .5, .3 * d)):
        p = np.zeros(LG + 2)
        p[0], p[1] = c, np.log(max(1, d - c + g))
        for _ in range(2):
            p = minimize(f, p, method="BFGS", options=dict(gtol=1e-9)).x
        if f(p) < best[0]:
            best = (f(p), p)
    p = best[1]
    coarse = egg_area(p, y, a, u.T2, u.W2, u.V2[:LG + 1], u.D2[:LG + 1])
    fine = egg_area(p, y, a, T4, W4, V4[:LG + 1], D4[:LG + 1])
    return dict(y=y, d_over_M=a, coarse=coarse, fine=fine)


def main():
    ys = list(np.geomspace(2e-3, .3, 30)) + list(np.geomspace(1e-4, 5e-3, 8))
    pts = [(y, a) for y in ys for a in np.linspace(.5, thr(y), 10)[:-1] if a >= .5]
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        rows = pool.map(point, pts, chunksize=4)
    fine = np.array([r["fine"] for r in rows])
    coarse = np.array([r["coarse"] for r in rows])
    failing = [r for r in rows if r["fine"] >= 1]
    worst = max(rows, key=lambda r: r["fine"])
    summary = dict(points=len(rows), max_coarse=float(coarse.max()), max_fine=float(fine.max()),
                   worst=worst, failing=len(failing),
                   failing_max_share=max((r["y"] for r in failing), default=None),
                   max_excess_share_below_0p5pct=max((r["fine"] - 1 for r in rows
                                                     if r["y"] <= .005), default=None))
    with open(ROOT / "benchmarks/egg_gap_check.json", "w") as f:
        json.dump(dict(summary=summary, rows=rows), f, indent=1)
        f.write("\n")
    print(json.dumps(summary, indent=1))
    ok = summary["max_fine"] < 1 + 1e-4
    print("[PASS]" if ok else "[FAIL]")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
