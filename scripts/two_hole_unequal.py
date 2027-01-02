"""Two holes of mass ratio q = a2/a1 = 0.5, 0.3, 0.1, 0.03: upper and lower bounds on the least area.

psi = 1 + a1/|x - c1| + a2/|x - c2|, a1 + a2 = 1, M = 2, d = |c1 - c2|; areas are in units of
16 pi M^2, so Penrose's inequality (Bray's theorem here, as K = 0) reads A <= 1. For 20 distances:
  upper  the better of (i) one surface around both punctures and (ii) one around each, all of
         the form r = exp(sum c_l P_l(cos theta)). The sum in (ii) bounds A even if the two
         surfaces meet, because the perimeter of a union is at most the sum of the perimeters;
  lower  sum m_i^2 / M^2 = (1 + q^2)/(1 + q)^2, by the calibration 16 sum a_i^2 (x-c_i)/|x-c_i|^3.
Checked: lower <= upper <= 1; each reported surface is a local minimum among its own series (small
gradient, positive Hessian); the area is stable under more modes and under 20 times more nodes; the
lower bound's flux through the surface; one hole gives 1; the large-d formula; A decreases in d.
Not proved: areas are floating-point quadratures, not interval enclosures. Only star-shaped,
axisymmetric surfaces are tried, so the true A can be smaller than `upper`, and the "kind" of the
true minimizer and the crossover distance are numerical findings, not theorems.
"""
import json
import time
import numpy as np
from numpy.polynomial import legendre as L
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import brentq

NS, NB = 32, 64                          # modes: first solve, refined solve
QS = (.5, .3, .1, .03)
DS = (.05, .1, .2, .3, .4, .45, .5, .55, .6, .65, .7, .75, .8, .9, 1, 1.25, 1.5, 2, 3, 5)  # d/M


def grid(n):
    x, w = L.leggauss(n)
    P = L.legvander(x, NB - 1).T
    l = np.arange(1, NB)[:, None]
    dP = np.r_[0 * P[:1], l * (P[:-1] - x * P[1:]) / (1 - x * x)]
    return x, w, P, dP


SOLVE, FINE = grid(256), grid(5120)


def psi_terms(r, x, b, a):
    """psi and its first two r-derivatives; the punctures lie on the axis at heights b."""
    p, p1, p2 = 1., 0., 0.
    for ai, bi in zip(a, b):
        R, t = np.sqrt(r * r - 2 * r * bi * x + bi * bi), r - bi * x
        p, p1, p2 = p + ai / R, p1 - ai * t / R**3, p2 + ai * (3 * t * t / R**5 - 1 / R**3)
    return p, p1, p2


def area(c, b, a, G=SOLVE, order=0):
    """Area / (16 pi M^2), with gradient and Hessian in the coefficients c if order = 2."""
    x, w, P, dP = G[0], G[1] / 32, G[2][:len(c)], G[3][:len(c)]
    W, D, y = np.clip(c @ P, -30, 20), c @ dP, 1 - x * x
    r, s = np.exp(W), np.sqrt(1 + y * D * D)
    p, p1, p2 = psi_terms(r, x, b, a)
    B = p**4 * r * r
    if not order:
        return w @ (B * s)
    u, v = r * p1 / p, (r * p1 + r * r * p2) / p
    k = 4 * u + 2
    B1, B2 = k * B, (k * k + 4 * (v - u * u)) * B
    g = P @ (w * B1 * s) + dP @ (w * B * y * D / s)
    X = (P * (w * B1 * y * D / s)) @ dP.T
    H = (P * (w * B2 * s)) @ P.T + X + X.T + (dP * (w * B * y / s**3)) @ dP.T
    return w @ (B * s), g, H


def newton(c, b, a, steps=60):
    """Damped Newton descent. Returns c at a local minimum, or None."""
    lam, scale = 0., np.diag(1. + np.arange(len(c))**2) / 10
    A, g, H = area(c, b, a, order=2)
    for _ in range(steps):
        try:
            step = -cho_solve(cho_factor(H + lam * scale), g)
        except np.linalg.LinAlgError:
            lam = max(4 * lam, 1e-3)
            continue
        if lam < 1e-9 and np.abs(step).sum() < 1e-10:
            return c + step
        if np.abs(step).sum() > .7:
            lam = max(4 * lam, 1e-3)
            continue
        A1, g1, H1 = area(c + step, b, a, order=2)
        if A1 <= A + 1e-14:
            c, A, g, H, lam = c + step, A1, g1, H1, (lam / 6 if lam > 1e-8 else 0.)
        else:
            lam = max(4 * lam, 1e-3)
    return None


def solve(z0, z, a, start, common):
    """Minimal surface about height z0 as a dict, checked with more modes and more nodes."""
    b = np.asarray(z) - z0
    c = newton(np.r_[start, np.zeros(NS)][:NS], b, a)
    if c is None:
        return None
    C = newton(np.r_[c, np.zeros(NB - NS)], b, a)
    if C is None:
        return None
    A = area(C, b, a, FINE)
    x, w, P, dP = FINE
    r, D = np.exp(C @ P), C @ dP
    top, bot = np.exp(C.sum()), np.exp(C @ (-1.)**np.arange(NB))
    inside = (-bot < b) & (b < top)                 # exact for these axisymmetric star bodies
    if not (inside.all() if common else inside.sum() == 1):
        return None
    # flux of the calibration field through the surface, and its pointwise bound
    fl, size = 0, 0
    st = np.sqrt(1 - x * x)
    for ai, bi in zip(a, b):
        R = np.sqrt(r * r - 2 * r * bi * x + bi * bi)
        nX = r - bi * x + bi * (1 - x * x) * D      # (er - e_th W_th).(x - c_i); W_th = -st D
        fl, size = fl + 16 * ai**2 * nX / R**3, size + 16 * ai**2 / R**2
    psi = psi_terms(r, x, b, a)[0]
    flux = (w @ (fl * r * r)) / 32
    assert (size <= psi**4).all()
    if abs(flux - sum(np.array(a)[inside]**2)) > 1e-8:
        return None                                 # unresolved: passes a puncture between nodes
    Z = z0 + r * x
    return dict(A=A, c=C, z0=z0, err=max(abs(A - area(C, b, a)), abs(A - area(c, b, a, FINE))),
                lo=min(Z.min(), z0 - bot), hi=max(Z.max(), z0 + top), rho=(r * st).max(),
                tail=float(np.abs(C[-8:]).max()))


def common(q, d, starts=()):
    """Best surface around both. starts: coefficients found at a neighbouring distance."""
    a = np.array([1, q]) / (1 + q)
    z = np.array([0, d])
    best = None
    for f, c in list(starts) + [(f, None) for f in (a[1], .2, .5, .35)]:
        if c is None:                               # log of the radius of a sphere or an ellipsoid
            x, w, P, _ = SOLVE
            e = np.log(1 + .5 * d * np.abs(x)**2)
            c = (P[:12] @ (w * e)) * (np.arange(12) + .5)
        s = solve(f * d, z, a, c, True)
        if s and (best is None or s["A"] < best["A"] - 1e-12):
            best = dict(s, f=f)
            if s["err"] < 1e-10:
                break
    return best


def separate(q, d):
    a = np.array([1, q]) / (1 + q)
    z, out = np.array([0, d]), []
    for i in (0, 1):
        out.append(solve(z[i], z, a, [np.log(a[i] / (1 + a[1 - i] / d))], False))
    if None in out:
        return None
    return dict(A=out[0]["A"] + out[1]["A"], err=out[0]["err"] + out[1]["err"],
                disjoint=bool(out[0]["hi"] < out[1]["lo"]), parts=[t["A"] for t in out])


def main():
    t0 = time.time()
    one = solve(0., [0., 1.], np.array([1., 0.]), [.1, .2, .1], False)
    assert abs(one["A"] - 1) < 1e-12, one
    rows, cross = [], []
    for q in QS:
        a, prev, sols = np.array([1, q]) / (1 + q), [], {}
        low = float(a @ a)
        for dM in DS:
            d = 2 * dM
            co = common(q, d, prev) if dM <= 1.5 else None
            if co:
                prev = [(co["f"], co["c"])]
            sols[dM] = prev
            se = separate(q, d)
            cand = {k: v for k, v in (("common", co), ("separate", se)) if v}
            k = min(cand, key=lambda t: cand[t]["A"])
            up = float(cand[k]["A"])
            far = float(sum(a**2 * (1 + a[::-1] / d)**2))
            rows.append(dict(
                q=q, d_over_M=dM, kind=k, upper=up, lower=low, upper_over_lower=up / low,
                common=co and float(co["A"]), separate=se and float(se["A"]),
                separate_disjoint=se and se["disjoint"], far_formula=far,
                refinement_change=float(cand[k]["err"])))
            assert low <= up <= 1 + 1e-9, rows[-1]
            assert cand[k]["err"] < 1e-6, rows[-1]
            assert k == "common" or se["disjoint"], rows[-1]
            if dM >= 2:
                assert abs(up - far) < .2 * a[0] * a[1] / d**3, rows[-1]
        R = [t for t in rows if t["q"] == q]
        assert all(s["upper"] > t["upper"] for s, t in zip(R, R[1:])), q
        # crossover, and the largest distance at which a common minimal surface is found
        both = [t["d_over_M"] for t in R if t["common"] and t["separate"]]
        sign = [(t["d_over_M"], t["common"] - t["separate"]) for t in R if t["d_over_M"] in both]
        i = next(j for j, t in enumerate(sign) if t[1] > 0)
        st = sols[sign[i - 1][0]]
        x = brentq(lambda D: common(q, 2 * D, st)["A"] - separate(q, 2 * D)["A"],
                   sign[i - 1][0], sign[i][0], xtol=1e-7)
        lo, hi = both[-1], DS[DS.index(both[-1]) + 1]
        st = sols[lo]
        for _ in range(11):
            m = (lo + hi) / 2
            s = common(q, 2 * m, st)
            lo, hi, st = (m, hi, [(s["f"], s["c"])]) if s else (lo, m, st)
        cross.append(dict(q=q, crossover_d_over_M=x, area_at_crossover=separate(q, 2 * x)["A"],
                          lower=low, last_common_d_over_M=lo, first_not_found=hi))
    json.dump(dict(units="areas / (16 pi M^2); q = a2/a1; M = 2(a1 + a2)", one_hole=one["A"],
                   rows=rows, crossovers=cross),
              open("benchmarks/two_hole_unequal.json", "w"), indent=1)
    print("q     d/M   kind      upper       lower     common      separate    change")
    for t in rows:
        f = ["{:.8f}".format(t[k]) if t[k] else "-" * 10 for k in ("common", "separate")]
        print("{q:<5} {d_over_M:<5} {kind:9} {upper:.8f}  {lower:.6f}".format(**t), *f,
              "{:.0e}".format(t["refinement_change"]), sep="  ")
    for t in cross:
        print({k: round(v, 6) for k, v in t.items()})
    print(f"[PASS] {len(rows)} configurations, lower <= upper <= 1, {time.time() - t0:.0f} s")


if __name__ == "__main__":
    main()
