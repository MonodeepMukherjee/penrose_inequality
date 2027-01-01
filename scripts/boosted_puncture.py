"""Check of M9 on one boosted Bowen-York puncture (K != 0, momentum P, no spin).

Solves  Laplace(u) = -|A|^2 psi^-7 / 8,  psi = 1 + alpha / r + u,  |A|^2 = 9 P^2 (1 + 2 x^2) / (2 r^4),
x = cos(theta), by Newton's method in log r with even Legendre modes, on two grids. Checks
  flux      (1 / 8 pi) * flux of A through a sphere           = P
  energy    (2 alpha)^2 + P^2                                <= E^2
  levels    4 N(t)^2 + P^2 (1 - (1 + t)^-6)                  <= E^2,  N(t) the mass above psi = 1 + t
"""
import json
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.sparse import diags, identity, kron, bmat
from scipy.sparse.linalg import spsolve

ALPHA = .5


def solve(p, nr, nl):
    x, w = leggauss(2 * nl + 4)
    ls = 2 * np.arange(nl)
    V = legvander(x, ls[-1])[:, ls]                       # values of P_l at the nodes
    T = ((2 * ls[:, None] + 1) / 2) * V.T * w             # projection on the modes
    s = np.linspace(np.log(1e-4), np.log(1e4 * max(1, p)), nr)
    h = s[1] - s[0]
    r = np.exp(s)
    U = np.zeros((nl, nr))
    src = 9 * p**2 / 16 * (1 + 2 * x[:, None]**2) / r**2  # r^2 |A|^2 / 8
    blocks = []
    for l in ls:                                          # r^2 Laplace = d_ss + d_s - l(l+1)
        lo, di, up = np.full(nr, 1 / h**2 - .5 / h), np.full(nr, -2 / h**2 - l * (l + 1.)), \
            np.full(nr, 1 / h**2 + .5 / h)
        D = diags([lo[1:], di, up[:-1]], [-1, 0, 1]).tolil()
        # ghost points: u_s = l u inside, u_s = -(l+1) u outside
        D[0, 1] += lo[0]; D[0, 0] -= 2 * h * l * lo[0]
        D[-1, -2] += up[-1]; D[-1, -1] -= 2 * h * (l + 1) * up[-1]
        blocks.append(D.tocsr())
    L = bmat([[blocks[i] if i == j else None for j in range(nl)] for i in range(nl)], format="csr")

    def residual(U):
        psi = 1 + ALPHA / r + V @ U
        return psi, (L @ U.ravel()).reshape(nl, nr) + T @ (src * psi**-7)

    psi, F = residual(U)
    for _ in range(60):
        dF = -7 * src * psi**-8
        C = [[diags((T[i, :, None] * V[:, j, None] * dF).sum(0)) for j in range(nl)]
             for i in range(nl)]
        step = spsolve((L + bmat(C, format="csr")).tocsc(), -F.ravel()).reshape(nl, nr)
        lam = 1.
        while (1 + ALPHA / r + V @ (U + lam * step)).min() <= 0:
            lam /= 2
        U = U + lam * step
        psi, F = residual(U)
        if abs(step).max() < 1e-11:
            break
    else:
        raise RuntimeError("no convergence")
    rho_r3 = src * psi**-7 * r                             # rho r^3, for d^3x = r^3 ds dOmega
    dm = .5 * w[:, None] * rho_r3 * h                      # mass elements, rho dx / 4 pi
    dm[:, [0, -1]] *= .5
    return psi, dm, ALPHA + dm.sum(), r, U


# flux of A: A_ij n_j = (3 / 2r^2)(P_i + n_i P.n), so along P it is (3 P / 2r^2)(1 + x^2)
x, w = leggauss(8)
assert abs(2 * np.pi * np.sum(w * 1.5 * (1 + x**2)) / (8 * np.pi) - 1) < 1e-12

rows = []
for p in (.1, .5, 1., 3., 10., 30.):
    coarse = solve(p, 400, 6)[2]
    psi, dm, S, r, U = solve(p, 800, 8)
    err = abs(S - coarse) * 2
    E = 2 * S
    E_far = 2 * (ALPHA + r[-1] * U[0, -1])                 # energy read off at infinity
    levels = []
    for t in np.geomspace(1e-3, 1e3, 40):
        N = ALPHA + dm[psi > 1 + t].sum()
        levels.append((4 * N**2 + p**2 * (1 - (1 + t)**-6)) / E**2)
    rows.append(dict(P=p, E=E, grid_error=err, E_at_infinity=E_far, P_over_E=p / E,
                     ratio=(4 * ALPHA**2 + p**2) / E**2, worst_level=max(levels)))
    print(f"P={p:5}  E={E:.5f} (grid {err:.1e}, infinity {E_far:.5f})  P/E={p/E:.4f}  "
          f"(m0^2+P^2)/E^2={rows[-1]['ratio']:.5f}  worst level {max(levels):.5f}")
    assert err < 2e-3 * E and abs(E_far - E) < 2e-3 * E
    assert rows[-1]["ratio"] < 1 and max(levels) < 1 + 2e-3
json.dump(rows, open("benchmarks/boosted_puncture.json", "w"), indent=1)
print("PASS")
