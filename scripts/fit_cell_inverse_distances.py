"""Fit the inverse-distance bounds P, Q of a new cell with mass share q in [1/6, 1/5] (ratio 4 to 5).

The surface R and the bound F are those of CellFifth.lean, which still hold on this range
(checked in docs/notes/ratio_above_4.md). Only P and Q fail there. Each is fitted by linear
programming on the same monomials d^a q^b t^e as in CellFifth (a <= 10, b <= 3, e <= 10): it must
dominate the exact inverse distance at sample points, and we minimise the total slack. Points where a
fit fails on a dense random check are added, and the loop repeats.
"""
import os
import re
import sys
import numpy as np
from scipy.optimize import linprog

D = 1.22
Q_LO, Q_HI = 1 / 6, 1 / 5
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
SRC = open(os.path.join(ROOT, "PenroseInequality", "CellFifth.lean"), encoding="utf-8").read()
RPOLY = None


def read_R():
    body = re.search(r"^  R := \[(.*?)\]\]?\n  \w", SRC, re.M | re.S).group(1)
    rows = re.findall(r"\[([^\[\]]*)", body)
    terms = [(int(c), int(a), int(b), e) for e, r in enumerate(rows)
             for c, a, b in re.findall(r"\((-?\d+), (\d+), (\d+)\)", r)]
    sR = int(re.search(r"^  sR := (\d+)$", SRC, re.M).group(1))
    return terms, sR


TERMS, SR = read_R()


def R_and_dR(d, t):
    r = sum(c * d**a * t**e for c, a, _, e in TERMS) / SR
    dr = sum(c * e * d**a * t**max(e - 1, 0) for c, a, _, e in TERMS) / SR
    return r, dr


MAXD = int(os.environ.get('FIT_MAXD', 6))
MAXT = int(os.environ.get('FIT_MAXT', 6))
MONO = [(a, b, e) for a in range(MAXD + 1) for b in range(4) for e in range(MAXT + 1)]


def cheb(k, x):
    return np.cos(k * np.arccos(np.clip(x, -1, 1)))


def features(d, q, t):
    x = 2 * d / D - 1          # Chebyshev variable for d in [0, D]
    y = (q - Q_LO) / (Q_HI - Q_LO) * 2 - 1
    return np.stack([cheb(a, x) * cheb(b, y) * cheb(e, t) for a, b, e in MONO], axis=-1)


def exact(d, q, t, which):
    r, _ = R_and_dR(d, t)
    if which == 0:
        return 1 / np.sqrt(r * r - 2 * r * (1 - q) * d * t + ((1 - q) * d) ** 2)
    return 1 / np.sqrt(r * r + 2 * r * q * d * t + (q * d) ** 2)


def fit(which, rng, n0=int(os.environ.get('FIT_N0', 1500)), rounds=int(os.environ.get('FIT_ROUNDS', 6))):
    d = rng.uniform(0, D, n0)
    q = rng.uniform(Q_LO, Q_HI, n0)
    t = rng.uniform(-1, 1, n0)
    for rnd in range(rounds):
        Phi = features(d, q, t)
        target = exact(d, q, t, which)
        # variables: coefficients c.  Constraint: Phi c >= target  ->  -Phi c <= -target
        # objective: minimise sum over the sample of (Phi c - target)
        obj = Phi.sum(axis=0)
        res = linprog(obj, A_ub=-Phi, b_ub=-target, bounds=(-1e3, 1e3), method="highs")
        if res.status != 0:
            raise RuntimeError(f"LP failed: {res.message}")
        c = res.x
        # dense check on fresh points
        m = 50000
        dd = rng.uniform(0, D, m)
        qq = rng.uniform(Q_LO, Q_HI, m)
        tt = rng.uniform(-1, 1, m)
        gap = features(dd, qq, tt) @ c - exact(dd, qq, tt, which)
        bad = gap < 0
        print(f"  {'P' if which == 0 else 'Q'} round {rnd}: LP slack {res.fun:.4e}, "
              f"violations {bad.sum()}, least gap {gap.min():.3e}")
        if not bad.any():
            return c, gap.min()
        worst = np.argsort(gap)[: min(500, bad.sum())]
        d = np.concatenate([d, dd[worst]])
        q = np.concatenate([q, qq[worst]])
        t = np.concatenate([t, tt[worst]])
    return c, gap.min()


if __name__ == "__main__":
    rng = np.random.default_rng(6)
    print('monomials', len(MONO), flush=True)
    cP, gP = fit(0, rng)
    cQ, gQ = fit(1, rng)
    out = os.path.join(ROOT, "benchmarks", "cell_inverse_distance_fit.npz")
    np.savez(out, P=cP, Q=cQ, monomials=np.array(MONO), gapP=gP, gapQ=gQ)
    print(f"saved {out}; least gap P {gP:.3e}, Q {gQ:.3e}")
    sys.exit(0 if (gP >= 0 and gQ >= 0) else 1)
