"""Spherically symmetric data (g, K) in dimension n = 3..8: numerical check, K != 0 allowed.

g = e^2 dx^2 + rho^2 dOmega^2, K has eigenvalues kappa (once) and p/rho (n-1 times), h = d_s rho,
m = rho^(n-2)/2 (1 - h^2 + p^2), 16 pi mu = R + (tr K)^2 - |K|^2, 8 pi J = div(K - tr K g)_s.
Same conventions as PenroseInequality/SphericalHigherDim.lean. Checked:
(A) the reduced formulas for R and for the divergence, which the Lean file takes as DEFINITIONS,
    against the curvature and divergence of the full n x n metric in Cartesian coordinates,
    from finite-difference Christoffel symbols, at random points of random data;
(B) the first law d_s m = 8 pi/(n-1) rho^(n-1) (mu h - J p), by finite differences of m;
(C) rho_a^(n-2)/2 <= M on random data with rho_a = 1 a horizon and untrapped spheres outside.
    The data are NOT built to satisfy the dominant energy condition (DEC) |J| <= mu: it is
    tested on a grid, from the constraints alone, and the inequality is asserted where it holds;
(D) the normalisation: the ADM flux integral of a Tangherlini slice is (n-1) omega/(8 pi) M.
Controls that must fail: the n = 3 coefficient 4 pi in (B) for n > 3, and (C) without the DEC.
It does NOT prove anything: (B) and (C) are proved in the Lean file. Random sampling is not
exhaustive, the DEC is seen only at grid points, M is the limit of the spheres' Hawking masses,
and nothing here concerns data without spherical symmetry.
"""
import json
import sys
from math import erf, gamma
import numpy as np

rng = np.random.default_rng(42)
LD, PI = np.longdouble, np.pi
DIMS = range(3, 9)
ST = ((-2, 1 / LD(12)), (-1, -8 / LD(12)), (1, 8 / LD(12)), (2, -1 / LD(12)))  # 4th order d/dx
fails = []


def check(ok, what):
    if not ok:
        fails.append(what)


def constraints(n, rho, h, hp, p, pp, kap, w=None):
    """(mu, J) from the reduced formulas, and rounding scales; w = 1 - h^2 if known better."""
    N, k = n - 1, p / rho
    w = 1 - h * h if w is None else w
    R = N / rho**2 * ((n - 2) * w - 2 * rho * hp)
    mu = (R + (kap + N * k)**2 - (kap**2 + N * k * k)) / (16 * PI)
    J = (N * h / rho * (kap - k) - N * (pp * rho - p * h) / rho**2) / (8 * PI)
    smu = (N / rho**2 * (n * abs(w) + 2 * rho * abs(hp)) + (abs(kap) + N * abs(k))**2) / (16 * PI)
    sJ = N / rho * (abs(h * kap) + 2 * abs(h * k) + abs(pp)) / (8 * PI)
    return mu, J, smu + sJ


class Profile:
    """c0 + c1 x + Gaussian bumps, with exact derivatives."""

    def __init__(s, c0, c1, amp):
        s.c0, s.c1 = c0, c1
        s.b = [(amp * rng.normal(), rng.uniform(.5, 3.5), rng.uniform(.5, 1.2)) for _ in range(3)]

    def __call__(s, x, d=0):
        v = s.c0 + s.c1 * x if d == 0 else s.c1 + 0 * x if d == 1 else 0 * x
        for a, c, w in s.b:
            z = (x - c) / w
            v = v + a * np.exp(-z * z / 2) * (1, -z / w, (z * z - 1) / w**2)[d]
        return v


def random_data():
    return (Profile(rng.uniform(.7, 1.5), 0, .1), Profile(rng.uniform(.3, 1), rng.uniform(.5, 1.5), .1),
            Profile(0, 0, .5), Profile(0, 0, .5))


def reduced(data, x):
    """rho, h, h', p, p', kappa at x; h' and p' are proper-distance derivatives."""
    e, rho, p, kap = data
    E = e(x)
    h = rho(x, 1) / E
    hp = (rho(x, 2) / E - rho(x, 1) * e(x, 1) / E**2) / E
    return rho(x), h, hp, p(x), p(x, 1) / E, kap(x)


def tensors(data, X):
    """g and T = K - (tr K) g at Cartesian points X (..., n)."""
    e, rho, p, kap = data
    n = X.shape[-1]
    r = np.sqrt((X * X).sum(-1))
    nn = X[..., None] * X[..., None, :] / (r * r)[..., None, None]
    q = np.eye(n, dtype=LD) - nn
    k, E2, S2 = p(r) / rho(r), e(r)**2, (rho(r) / r)**2
    tr = kap(r) + (n - 1) * k
    f = lambda a, b: a[..., None, None] * nn + b[..., None, None] * q
    return f(E2, S2), f((kap(r) - tr) * E2, (k - tr) * S2), f(1 / E2, 1 / S2)


def cartesian_constraints(data, x):
    """R and the radial component of div(K - tr K g) from the full metric at the point x."""
    n, s = len(x), LD(2e-3)
    I = np.eye(n, dtype=LD)
    first = np.array([[x + s * a * I[k] for a, _ in ST] for k in range(n)])
    c = np.array([b for _, b in ST]) / s
    G, T, _ = tensors(data, first)
    dg, dT = np.einsum("a,kaij->kij", c, G), np.einsum("a,kaij->kij", c, T)
    second = np.array([[[[x + s * (a * I[k] + b * I[l]) for b, _ in ST] for a, _ in ST]
                        for l in range(n)] for k in range(n)])
    ddg = np.einsum("a,b,klabij->klij", c, c, tensors(data, second)[0])
    _, T0, gi = tensors(data, x)
    # dg[k,i,j] = d_k g_ij, so Gamma_mij = (d_i g_mj + d_j g_mi - d_m g_ij)/2
    low = (np.einsum("imj->mij", dg) + np.einsum("jmi->mij", dg) - dg) / 2
    dlow = (np.einsum("limj->lmij", ddg) + np.einsum("ljmi->lmij", ddg) - ddg) / 2
    Gam = np.einsum("km,mij->kij", gi, low)
    dgi = -np.einsum("ka,lab,bm->lkm", gi, dg, gi)
    dGam = np.einsum("lkm,mij->lkij", dgi, low) + np.einsum("km,lmij->lkij", gi, dlow)
    Ric = (np.einsum("kkij->ij", dGam) - np.einsum("jkik->ij", dGam)
           + np.einsum("kkm,mij->ij", Gam, Gam) - np.einsum("kjm,mik->ij", Gam, Gam))
    cov = dT - np.einsum("mki,mj->kij", Gam, T0) - np.einsum("mkj,im->kij", Gam, T0)
    div = np.einsum("jk,kij->i", gi, cov)
    r = np.sqrt((x * x).sum())
    return (gi * Ric).sum(), div @ (x / r) / data[0](r)


def check_reduction(n, count=12):
    eR = eJ = 0
    for _ in range(count):
        data = random_data()
        v = rng.normal(size=n).astype(LD)
        r = LD(rng.uniform(1, 3))
        x = r * v / np.sqrt((v * v).sum())
        R, dv = cartesian_constraints(data, x)
        rho, h, hp, p, pp, kap = reduced(data, np.sqrt((x * x).sum()))
        mu, J, _ = constraints(n, rho, h, hp, p, pp, kap)
        R0 = constraints(n, rho, h, hp, 0 * p, 0 * p, 0 * p)[0] * 16 * PI
        k = p / rho
        full = R + (kap + (n - 1) * k)**2 - kap**2 - (n - 1) * k * k
        eR = max(eR, abs(R - R0) / (1 + abs(R0)), abs(full - 16 * PI * mu) / (1 + abs(full)))
        eJ = max(eJ, abs(dv - 8 * PI * J) / (1 + abs(dv)))
    check(eR < 1e-7 and eJ < 1e-7, f"reduction n={n}")
    return dict(points=count, max_err_R=float(eR), max_err_div=float(eJ))


def check_first_law(n, sets=300, pts=40):
    def mass(data, x):
        rho, h, _, p, _, _ = reduced(data, x)
        return rho**(n - 2) / 2 * (1 - h * h + p * p)
    err, bad, s = 0, np.inf, LD(1e-3)
    for _ in range(sets):
        data = random_data()
        x = rng.uniform(.8, 3.5, pts).astype(LD)
        fd = sum(b * mass(data, x + a * s) for a, b in ST) / s / data[0](x)
        rho, h, hp, p, pp, kap = reduced(data, x)
        mu, J, _ = constraints(n, rho, h, hp, p, pp, kap)
        law = rho**(n - 1) * (mu * h - J * p)
        scale = 1 + abs(fd) + rho**(n - 2)
        err = max(err, np.max(abs(fd - 8 * PI / (n - 1) * law) / scale))
        bad = min(bad, np.max(abs(fd - 4 * PI * law) / scale))
    check(err < 1e-8, f"first law n={n}")
    check(n == 3 or bad > 1e-4, f"control 4 pi not rejected n={n}")
    return dict(points=sets * pts, max_rel_err=float(err),
                control_4pi_err=None if n == 3 else float(bad))


t = np.linspace(0, 10, 601)
ERF = np.vectorize(erf)


def bumps(B, amp, lo=.15):
    """Sum of 3 Gaussians in t per row: value, t-derivative, integral from 0, full integral."""
    c, w = rng.uniform(0, 3, (B, 3, 1)), rng.uniform(lo, 1, (B, 3, 1))
    a = amp[..., None] * np.ones((B, 3, 1))
    z = (t - c) / w
    g, q, z0 = a * np.exp(-z * z), a * w * np.sqrt(PI) / 2, ERF(-c / w)
    return (g.sum(1), (-2 * z / w * g).sum(1), (q * (ERF(z) - z0)).sum(1), (q * (1 - z0)).sum(1)[:, 0])


def check_inequality(n, batches=6, B=500):
    rows = []
    rho, N = np.exp(t), n - 1
    for b in range(batches):
        size = 10**rng.uniform(-4, 0, (B, 1)) * .5
        a = size * rng.normal(size=(B, 3))
        if b % 2:
            a = abs(a)                                        # m increasing; DEC still not assured
        mt, _, dm, tot = bumps(B, a)
        m, M = .5 + dm, .5 + tot                              # horizon at t = 0: m = 1/2
        f, ft, _, _ = bumps(B, .4 * rng.normal(size=(B, 3)))
        A, d = .6 * rng.normal(size=(B, 1)), (n - 2) / 2 + rng.uniform(.2, 2, (B, 1))
        on = rng.random((B, 1)) > .2                          # one fifth of the data have K = 0
        p = on * np.exp(-d * t) * (A + f)
        pt = on * np.exp(-d * t) * (ft - d * (A + f))
        W = rho**(2. - n)
        w = 2 * m * W - p * p                                 # 1 - h^2
        gap = 1 - 2 * m * W                                   # h^2 - p^2
        good = (gap[:, 1:] > 0).all(1) & (1 - w > 0)[:, 1:].all(1)
        h = np.sqrt(np.maximum(1 - w, 1e-300))
        hp = -(2 * mt * W - 2 * (n - 2) * m * W - 2 * p * pt) / rho / 2    # h dh/drho
        q = rng.uniform(0, 1.6, (B, 1)) * np.sin(rng.uniform(0, 4, (B, 1)) * t + rng.uniform(0, 7, (B, 1)))
        j = on * q * mt * N / (8 * PI) * rho**(-float(n))     # wanted J; kappa is solved from it
        kap = on * (p / rho + 8 * PI * j * rho / (N * h) + (pt - p) / rho)
        mu, J, sc = constraints(n, rho, h, hp, p, h * pt / rho, kap, w)
        dec = (mu - abs(J) >= -1e-13 * sc).all(1)
        haw = m[:, -1] - rho[-1]**(n - 2) * p[:, -1]**2 / 2   # Hawking mass of the last sphere
        rows.append(np.c_[dec, M, on[:, 0], mt.min(1), abs(haw - M), abs(J).max(1)][good])
    r = np.concatenate(rows)
    dec = r[:, 0] > 0
    D, O = r[dec], r[~dec]
    out = dict(admissible=len(r), dec=len(D), dec_with_K=int(D[:, 2].sum()),
               dec_with_J=int((D[:, 5] > 1e-9).sum()),
               dec_min_M_over_bound=float(2 * D[:, 1].min(initial=1e9)),
               dec_violations=int((2 * D[:, 1] < 1 - 1e-9).sum()),
               dec_most_negative_dm=float(D[:, 3].min(initial=1e9)),
               no_dec=len(O), no_dec_min_M_over_bound=float(2 * O[:, 1].min(initial=1e9)),
               no_dec_violations=int((2 * O[:, 1] < 1 - 1e-9).sum()),
               max_hawking_tail=float(r[:, 4].max()))
    check(out["dec_violations"] == 0, f"Penrose inequality n={n}")
    check(out["dec_most_negative_dm"] > -1e-9, f"monotonicity n={n}")
    check(out["dec_with_J"] > 50, f"too few DEC samples with J != 0, n={n}")
    check(out["no_dec_violations"] > 50, f"control without DEC n={n}")
    return out


def check_adm_flux(n, M=.7):
    """Flux (1/16 pi) (d_j g_ij - d_i g_jj) nu^i at two radii, extrapolated, for m = M."""
    om, val = 2 * PI**(n / 2) / gamma(n / 2), []
    for eps in (1e-3, 5e-4):                                  # eps = 1/r^(n-2), the error order
        r = LD(1 / eps)**(LD(1) / (n - 2))
        v = rng.normal(size=n).astype(LD)
        v /= np.sqrt((v * v).sum())

        def g(X):
            R = np.sqrt((X * X).sum())
            f = 1 / (1 - 2 * M / R**(n - 2)) - 1
            return np.eye(n, dtype=LD) + f * np.outer(X, X) / R**2
        s = r * LD(1e-3)
        d = np.array([sum(b * g(r * v + a * s * e) for a, b in ST) / s for e in np.eye(n, dtype=LD)])
        fl = np.einsum("jij,i->", d, v) - np.einsum("ijj,i->", d, v)
        val.append(fl * om * r**(n - 1) / (16 * PI))
    ratio = float((2 * val[1] - val[0]) / ((n - 1) * om / (8 * PI) * M))
    check(abs(ratio - 1) < 1e-4, f"ADM normalisation n={n}")
    return ratio


out = {}
for n in DIMS:
    o = out[f"n={n}"] = dict(reduction=check_reduction(n), first_law=check_first_law(n),
                             inequality=check_inequality(n), adm_flux_over_expected=check_adm_flux(n))
    print(n, json.dumps(o))
json.dump(dict(seed=42, dims=out, failed=fails), open("benchmarks/higher_dim_spherical.json", "w"), indent=1)
if fails:
    print("[FAIL]", fails)
    sys.exit(1)
print("[PASS] first law and rho_a^(n-2)/2 <= M in n = 3..8; violations appear without the DEC")
