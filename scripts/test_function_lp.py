"""Holes at any distance: the constant from one test function, and the best one of its kind.

psi = 1 + u, u = sum a_i/|x - c_i|, S = sum a_i = 1. For f = F(u) the coarea formula gives
A <= int psi^4 |grad f|. Take F' = (1 - a^2/u^2)(1+u)^-4 / N(a) on u >= a. Since
(sum a_i/r_i)^2 <= S sum a_i/r_i^2, the integrand is at most sum a_i k(r_i) / N with
k = max(0, 1/r^2 - a^2), so A <= 8 pi S^2/(3 a N(a)). At a = 1/3, A <= 1.31168 * 16 pi M^2.

The linear program estimates the best constant from any F, if only |grad u| <= sum a_i/r_i^2
and u = sum a_i/r_i are used. With x = 1/r it reads: minimise 4 int K(x) x^-4 dx subject to
K(x) >= G(u) x^2 + l(u)(x - u) for all x, u, and int G (1+u)^-4 du = 1. This is a numerical
estimate on a grid, not a rigorous bound. Areas are in units of pi S^2; the target is 64.
"""
import json
import numpy as np
import scipy.sparse as sp
from scipy.integrate import quad
from scipy.optimize import linprog, minimize_scalar
from scipy.stats import qmc

rng = np.random.default_rng(0)


def N(a):
    b = 1 + a
    tail = 1 / a - 4 * np.log(b / a) + 3 / b + 1 / b**2 + 1 / (3 * b**3)
    return 1 / (3 * b**3) - a * a * tail


def const(a):
    return 8 / (3 * a * N(a))


# closed form, optimum, previous constant ----------------------------------------------------
for a in (.1, 1 / 3, .5, 1):
    num = quad(lambda u: (1 - a * a / u**2) * (1 + u)**-4, a, np.inf, epsabs=1e-14)[0]
    assert abs(num - N(a)) < 1e-12
A0 = 1 / 3
c2 = const(A0) / 64
assert abs(c2 - 18 / (128 * np.log(2) - 75)) < 1e-12
opt = minimize_scalar(const, bounds=(.1, 1), method="bounded", options=dict(xatol=1e-12))
assert opt.fun <= const(A0) < 64 * 243 / 128
closed = dict(a=A0, N=N(A0), area_over_pi_S2=const(A0), c_squared=c2, c=c2**.5,
              best_a=opt.x, best_c_squared=opt.fun / 64, best_c=(opt.fun / 64)**.5,
              previous_c_squared=243 / 128, previous_c=(243 / 128)**.5)


# kernel inequality and the integral itself --------------------------------------------------
def fields(X, c, m):
    """u, |grad u|, sum m/r^2 and sum m k(r) at the points X."""
    v = X[:, None] - c[None]
    r2 = np.maximum((v**2).sum(-1), 1e-300)
    u = (m / np.sqrt(r2)).sum(1)
    g = np.linalg.norm((v * (m / r2**1.5)[..., None]).sum(1), axis=1)
    return u, g, (m / r2).sum(1), (m * np.maximum(0, 1 / r2 - A0**2)).sum(1)


kernel = 0
for _ in range(400):
    n = rng.integers(1, 9)
    m = rng.dirichlet(np.full(n, rng.choice([.1, .5, 1, 5])))
    c = rng.normal(size=(n, 3)) * 10**rng.uniform(-2, 1)
    X = c[rng.integers(0, n, 2000)] + rng.normal(size=(2000, 3)) * 10**rng.uniform(-3, 1, (2000, 1))
    u, g, s2, k = fields(X, c, m)
    on = u >= A0
    kernel = max(kernel, ((1 - A0**2 / u[on]**2) * s2[on] / k[on]).max(initial=0))
    assert (g <= s2 * (1 + 1e-12)).all()
assert kernel <= 1 + 1e-9, kernel


def weight(X, c, m):
    """The integrand psi^4 |grad f| over its upper bound sum m k / N; lies in [0, 1]."""
    u, g, _, k = fields(X, c, m)
    return np.where(u > A0, (1 - A0**2 / u**2) * g / np.where(k > 0, k, 1), 0)


def axisymmetric(c, m, nr=500, nx=400):
    """int psi^4|grad f| / bound for holes on the z axis, by product Gauss quadrature."""
    x, wx = np.polynomial.legendre.leggauss(nx)
    t, wt = np.polynomial.legendre.leggauss(nr)
    r, wr = (t + 1) * 1.5, wt * .75 * (1 - ((t + 1) / 2)**2)      # r^2 k(r) dr, normalised
    Rr, Xx = np.meshgrid(r, x, indexing="ij")
    Y = np.stack([Rr * np.sqrt(1 - Xx**2), 0 * Rr, Rr * Xx], -1).reshape(-1, 3)
    return sum(mi * wr @ weight(Y + ci, c, m).reshape(nr, nx) @ wx / 2 for mi, ci in zip(m, c))


# r with density proportional to 1 - r^2/9 on [0, 3], tabulated for the 3D sampler
tab = np.linspace(0, 1, 20001)
cdf = (3 * tab - tab**3) / 2


def sampled(c, m, k=14):
    """The same ratio in 3D, by scrambled Sobol points drawn from the kernel; mean and error."""
    out = []
    for seed in range(4):
        U = qmc.Sobol(4, seed=seed).random_base2(k)
        i = np.minimum(np.searchsorted(np.cumsum(m), U[:, 0]), len(m) - 1)
        r, z, p = 3 * np.interp(U[:, 1], cdf, tab), 2 * U[:, 2] - 1, 2 * np.pi * U[:, 3]
        s = np.sqrt(1 - z * z)
        out.append(weight(c[i] + r[:, None] * np.c_[s * np.cos(p), s * np.sin(p), z], c, m).mean())
    return np.mean(out), np.std(out, ddof=1) / 2


assert abs(axisymmetric(np.zeros((1, 3)), np.ones(1)) - 1) < 1e-12     # one hole: equality
two, multi = [], []
for q in (.5, .2, .05):
    for d in (.01, .1, .5, 1, 2, 3, 4, 6, 10, 30):
        c, m = np.array([[0, 0, 0], [0, 0, d]]), np.array([q, 1 - q])
        I, half = axisymmetric(c, m), axisymmetric(c, m, 250, 200)
        s, e = sampled(c, m)
        assert I <= 1 and abs(I - half) < 2e-3 and abs(I - s) < 5 * e + 1e-3, (q, d, I, half, s, e)
        two.append(dict(q=q, d_over_M=d / 2, integral_over_bound=I, area_bound=I * const(A0) / 64,
                        quadrature_change=abs(I - half), sampled=s))
for n in (3, 4, 6, 10):
    for size in (.1, 1, 3):
        for conc in (.3, 5):
            c, m = rng.normal(size=(n, 3)) * size, rng.dirichlet(np.full(n, conc))
            s, e = sampled(c, m)
            assert s + 3 * e <= 1 + 1e-9, (n, size, s, e)
            multi.append(dict(n=n, size=size, integral_over_bound=s, std_error=e))


# linear program -----------------------------------------------------------------------------
UR, XR = (.3, 60.), (.25, 200.)           # G and K vanish below; asserted at the end


def program(n, ur=UR, xr=XR):
    u, x = np.geomspace(*ur, n), np.geomspace(*xr, 2 * n)
    wu, wx = u * np.gradient(np.log(u)), x * np.gradient(np.log(x))
    for w in (wu, wx):
        w[[0, -1]] /= 2                                              # trapezoid rule in log
    nx = len(x)
    cost = np.r_[4 * wx * x**-4., np.zeros(2 * n)]
    cost[nx - 1] += 4 * x[-1]**-3                                    # K ~ x^2 beyond the grid
    i, j, k = np.repeat(np.arange(n), nx), np.tile(np.arange(nx), n), np.arange(n * nx)
    M = sp.coo_matrix((np.r_[-np.ones(len(k)), x[j]**2, x[j] - u[i]],
                       (np.r_[k, k, k], np.r_[j, nx + i, nx + n + i]))).tocsr()
    eq = np.r_[np.zeros(nx), wu * (1 + u)**-4., np.zeros(n)][None]
    s = linprog(cost, A_ub=M, b_ub=np.zeros(len(k)), A_eq=eq, b_eq=[1], method="highs",
                bounds=[(0, None)] * (nx + n) + [(None, None)] * n)
    assert s.success, s.message
    return s.fun, u, s.x[nx:nx + n], s.x[nx + n:], x, s.x[:nx]


def recheck(u, G, l, xr=XR, nu=3000, nx=6000):
    """Interpolate G and l, take the least admissible K on a much finer grid, and integrate."""
    U, X = np.geomspace(u[0], u[-1], nu), np.geomspace(*xr, nx)
    Gf, lf = np.interp(np.log(U), np.log(u), G), np.interp(np.log(U), np.log(u), l)
    K = np.array([max(0, (Gf * t * t + lf * (t - U)).max()) for t in X])
    norm = np.trapezoid(Gf * (1 + U)**-4. * U, np.log(U))
    return (np.trapezoid(4 * K * X**-3., np.log(X)) + 4 * K[-1] * X[-1]**-3) / norm


wide = []
for ur, xr in ((UR, XR), ((.1, 60), (.08, 200)), ((.3, 150), (.25, 500)), ((.3, 12), (.25, 60))):
    n = round(15 * np.log(ur[1] / ur[0]))                            # the same spacing each time
    v, u, G, l, x, K = program(n, ur, xr)
    wide.append(dict(u_range=ur, x_range=xr, n_u=n, value=v, rechecked_value=recheck(u, G, l, xr)))
    print("range", ur, xr, n, v, wide[-1]["rechecked_value"])
conv = []
for n in (20, 30, 40, 60, 80, 120, 160):
    v, u, G, l, x, K = program(n)
    fine = recheck(u, G, l)
    conv.append(dict(n_u=n, n_x=2 * n, value=v, c=(v / 64)**.5, rechecked_value=fine,
                     rechecked_c=(fine / 64)**.5))
    print("LP n={n_u:<4} value {value:.4f} c {c:.5f}   on fine grid {rechecked_value:.4f} "
          "c {rechecked_c:.5f}".format(**conv[-1]))
json.dump(dict(closed_form=closed, kernel_max_ratio=kernel, two_holes=two, many_holes=multi,
               lp_convergence=conv, lp_range_check=wide,
               G_lp=dict(u=u.tolist(), G=G.tolist(), multiplier=l.tolist()),
               K_lp=dict(x=x.tolist(), K=K.tolist()),
               G_closed=dict(u=u.tolist(),
                             G=(np.maximum(0, 1 - A0**2 / u**2) / N(A0)).tolist()),
               K_closed=dict(x=x.tolist(),
                             K=(np.maximum(0, x * x - A0**2) / N(A0)).tolist())),
          open("benchmarks/test_function_lp.json", "w"), indent=1)
print(json.dumps(closed, indent=1))
print("kernel ratio", kernel, " two-hole integral/bound",
      min(t["integral_over_bound"] for t in two), max(t["integral_over_bound"] for t in two))
assert G[0] < 1e-6 and K[0] < 1e-6, (G[0], K[0])
assert 1.138 < conv[-1]["c"] < conv[-1]["rechecked_c"] < 1.139        # quoted in the docs
assert 64 < conv[-1]["value"] < const(A0) and conv[-1]["rechecked_value"] < opt.fun
print(f"[PASS] A <= {c2:.5f} * 16 pi M^2 (c = {c2**.5:.5f}); best of this kind c ~ "
      f"{conv[-1]['c']:.4f}-{conv[-1]['rechecked_c']:.4f} (numerical estimate)")
