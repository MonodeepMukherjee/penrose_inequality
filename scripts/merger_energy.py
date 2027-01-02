"""How much energy may n equal black holes radiate? The cap set by the area theorem, n = 2..10.

Time-symmetric Brill-Lindquist data: n equal holes, total ADM mass M = 1, on a regular polygon or
on a line, with nearest-neighbour coordinate distance d. If the area theorem applies and the data
settle to Kerr holes, the final mass is at least sqrt(A/16pi), A the least enclosing area. So
    (radiated energy)/M <= F = 1 - sqrt(A/16pi)/M.
F is only an upper limit: it does not predict what is radiated. A is not known exactly, so F is
bracketed, lo <= F <= hi:
  lo   from the area of explicit enclosing surfaces (A_upper >= A, scripts/sandwich_check.py);
  hi   from the calibration U^2 X, X = 16 sum a^2 (x - c_i)/|x - c_i|^3, a = M/(2n), where
       U = inf psi^2/(4 sqrt(sum t_i^2)), t_i = a/|x - c_i|. Then |U^2 X| <= psi^4, and the flux of
       U^2 X gives A >= 16 pi M^2 U^2/n. Since U >= 1, hi <= 1 - 1/sqrt(n). U is bounded
       below on all of space by subdividing cells, not by sampling.
Checks (nonzero exit status on failure): 0 <= lo <= hi <= 1 - 1/sqrt(n) everywhere; at d = 1000 M
both ends are within 0.002 of 1 - 1/sqrt(n), and lo matches the first-order formula
F = 1 - (1 + mean_i sum_j a/d_ij)/sqrt(n) to 1e-5; the covered U never exceeds a sampled value;
control: leaving out one of the n surfaces at d = 1000 M must put A_upper below the lower bound.

What this does not prove. Areas use quadrature and the cell bounds ordinary floating point, with no
outward rounding. Only these two shapes and the listed distances are tried. The area theorem, weak
cosmic censorship and settling to Kerr are ASSUMED. Nothing is said about data with K != 0
(spin, momentum), nor about the energy really emitted. F >= 0 is Bray's theorem for K = 0.
"""
import itertools
import json
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from sandwich_check import best_surfaces

DIST = [.1, .25, .5, .75, 1., 2., 5., 20., 1000.]
TOL, MAX_CELLS = .003, 20000


def holes(shape, n, d):
    if shape == "line":
        return np.stack([np.zeros(n), np.zeros(n), (np.arange(n) - (n - 1) / 2) * d], 1)
    p = 2 * np.pi * np.arange(n) / n
    return d / (2 * np.sin(np.pi / n)) * np.stack([np.cos(p), np.sin(p), 0 * p], 1)


def quotient(D, a):
    t = a / D
    return (1 + t.sum(1))**2 / (4 * np.sqrt((t**2).sum(1)))


def cell_bound(E, D, h, a):
    """Lower bound of the quotient q on the balls of radius h about x; E = x - c_i, D = |E|.

    The best of: interval bounds on each t_i; min (1 + u)^2/4u; and a mean value bound
    q(x) exp(-h sup|grad log q|), grad log q = -sum k_i v_i, where k_i = 2/(1 + u) - t_i/sum t^2,
    v_i = a E_i/D_i^3, and |v_i(y) - v_i(x)| <= 2 a h/(D_i - h)^3 on the ball.
    """
    tl, th = a / (D + h), a / np.maximum(D - h, 1e-300)
    ul, uh = tl.sum(1), th.sum(1)
    with np.errstate(over="ignore"):
        direct = (1 + ul)**2 / (4 * np.sqrt((np.minimum(th, 1e100)**2).sum(1)))
    u = np.clip(1, ul, uh)                 # sum t^2 <= u^2, and (1 + u)^2/4u is least at u = 1
    best = np.maximum(direct, (1 + u)**2 / (4 * u))
    ok = D.min(1) > 1.5 * h
    if ok.any():
        E, D, tl, th, ul, uh = E[ok], D[ok], tl[ok], th[ok], ul[ok], uh[ok]
        t = a / D; s2 = (t**2).sum(1)[:, None]; u = t.sum(1)[:, None]
        k = 2 / (1 + u) - t / s2; v = a * E / D[:, :, None]**3; vn = a / D**2
        kmax = 2 / (1 + ul)[:, None] - tl / (th**2).sum(1)[:, None]
        kmin = 2 / (1 + uh)[:, None] - th / (tl**2).sum(1)[:, None]
        dk, dv = np.maximum(kmax - k, k - kmin), 2 * a * h / (D - h)**3
        g = np.sqrt(((k[:, :, None] * v).sum(1)**2).sum(1))
        g = g + (np.abs(k) * dv + dk * (vn + dv)).sum(1)
        best[ok] = np.maximum(best[ok], quotient(D, a) * np.exp(-h * g))
    return best


def covered_U(shape, c, a):
    """(certified up to rounding, sampled) values of U. By symmetry a part of space is enough."""
    n = len(c); size = np.sqrt((c**2).sum(1)).max()
    L = size + 30 * n * a                  # beyond L: u <= 1/30, quotient > 8 > sqrt(n)
    if shape == "line":                    # half plane: coordinates (x, z), x, z >= 0
        axes, lo = [0, 2], np.zeros(2)
    else:                                  # y, z >= 0 (polygon symmetric in y)
        axes, lo = [0, 1, 2], np.array([-L, 0., 0.])
    # root cells of side L tile the region; unfinished cells are halved in every direction
    w = L
    X = np.array(list(itertools.product(*[range(2 if v < 0 else 1) for v in lo]))) * w + lo + w / 2
    C = c[:, axes]; kids = np.array(list(itertools.product((-.25, .25), repeat=len(axes))))
    low, top = np.inf, np.inf
    while len(X):
        h = w / 2 * np.sqrt(len(axes))
        E = X[:, None] - C; D = np.sqrt((E**2).sum(-1))
        if shape == "ring":                # only where hole 0 is a nearest hole
            keep = D[:, 0] - h <= D.min(1) + h
            X, E, D = X[keep], E[keep], D[keep]
        b = cell_bound(E, D, h, a)
        top = min(top, quotient(np.maximum(D, 1e-12), a).min())
        # a cell is finished once its bound is within TOL of the smallest sampled value
        done = b >= (1 - TOL) * top
        left = np.flatnonzero(~done)       # over budget: refine only the worst cells, and keep
        if len(left) * len(kids) > MAX_CELLS:                 # the weaker bound of the others
            done[left[np.argsort(b[left])[MAX_CELLS // len(kids):]]] = True
        low = min(low, b[done].min(initial=np.inf))
        X = (X[~done][:, None] + w * kids).reshape(-1, len(axes)); w /= 2
    return max(low, 1.), top               # U >= 1 always, since sum t^2 <= u^2


def main():
    t0 = time.time(); rows = []
    for n, shape in itertools.product(range(2, 11), ("ring", "line")):
        if n == 2 and shape == "ring":
            continue                       # the same configuration as the line
        for d in DIST:
            a = .5 / n; c = holes(shape, n, d)
            res = best_surfaces(np.full(n, a), c)
            if res is None:
                sys.exit(f"[FAIL] no resolved surface for {shape}, n={n}, d={d}")
            alpha, surfs = res[0] / (16 * np.pi), res[1]
            if not np.any([s[3] for s in surfs], axis=0).all():
                sys.exit(f"[FAIL] a puncture is not enclosed: {shape}, n={n}, d={d}")
            U, Us = covered_U(shape, c, a)
            dd = np.sqrt(((c[:, None] - c)**2).sum(-1)) + np.diag(np.full(n, np.inf))
            rows.append(dict(
                n=n, shape=shape, d_over_M=d, surfaces=len(surfs), A_upper=alpha,
                A_lower=U * U / n, U=U, U_sampled=Us, F_lo=1 - alpha**.5, F_hi=1 - U / n**.5,
                F_limit=1 - n**-.5, F_first_order=1 - (1 + (a / dd).sum(1).mean()) / n**.5))
    far = [r for r in rows if r["d_over_M"] == DIST[-1]]
    tests = {
        "0 <= lo": all(r["F_lo"] >= -1e-7 for r in rows),
        "lo <= hi": all(r["F_lo"] <= r["F_hi"] + 1e-7 for r in rows),
        "hi <= 1 - 1/sqrt(n)": all(r["F_hi"] <= r["F_limit"] + 1e-12 for r in rows),
        "covered U <= sampled U": all(r["U"] <= r["U_sampled"] + 1e-12 for r in rows),
        "far limit": all(r["F_limit"] - r["F_lo"] < 2e-3 for r in far),
        "first order at the far end": all(abs(r["F_lo"] - r["F_first_order"]) < 1e-5 for r in far),
        "control: dropping a surface is caught":
            all(r["A_upper"] * (1 - 1 / r["n"]) < r["A_lower"] for r in far)}
    seq = [[r["F_lo"] for r in rows if (r["n"], r["shape"]) == key]
           for key in sorted({(r["n"], r["shape"]) for r in rows})]
    summary = dict(M=1, distances=DIST, tests={k: bool(v) for k, v in tests.items()},
                   F_lo_increases_with_d=bool(all(np.all(np.diff(s) > 0) for s in seq)),
                   widest_bracket=max(r["F_hi"] - r["F_lo"] for r in rows))
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "benchmarks")
    with open(os.path.join(out, "merger_energy.json"), "w") as fh:
        json.dump(dict(summary=summary, rows=rows), fh, indent=1)
    print("Cap F on the radiated fraction of M, in percent: lo-hi, d = nearest distance / M")
    print("  n shape " + "".join(f"{d:>11g}" for d in DIST) + "   1-1/sqrt(n)")
    for i in range(0, len(rows), len(DIST)):
        g = rows[i:i + len(DIST)]
        print(f"{g[0]['n']:3d} {g[0]['shape']:5s} " + "".join(
            f"{100 * r['F_lo']:6.2f}-{100 * r['F_hi']:<4.1f}" for r in g)
            + f"   {100 * g[0]['F_limit']:.2f}")
    print(json.dumps(summary, indent=1)); print(f"{time.time() - t0:.1f} s")
    bad = [k for k, ok in tests.items() if not ok]
    print("[FAIL] " + "; ".join(bad) if bad else f"[PASS] {len(rows)} configurations")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
