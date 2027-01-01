"""Non-time-symmetric test: one spinning Bowen-York black hole (inversion-symmetric).

Solves Laplace(psi) = -(9/4) J^2 sin^2 / r^6 psi^-7 outside r = 1 by a spectral method.
The throat r = 1 is a MOTS, and its area bounds the least enclosing area from above.
Compares A with 16 pi M^2, and with M^2 >= A/16pi + 4 pi J^2/A.
"""
import json
import numpy as np
from numpy.polynomial import legendre as L


def solve(Jmax_list, N, K):
    t = np.cos(np.pi * np.arange(N + 1) / N)
    c = np.r_[2, np.ones(N - 1), 2] * (-1)**np.arange(N + 1)
    X = np.tile(t, (N + 1, 1)).T
    D = np.outer(c, 1 / c) / (X - X.T + np.eye(N + 1)); D -= np.diag(D.sum(1))
    D *= 2; s = (1 + t) / 2                      # s = 1/r in [0, 1]; s[0] = 1, s[-1] = 0
    mu, w = L.leggauss(K)
    ls = np.arange(0, 2 * K, 2)[:K // 2]
    V = np.array([L.legval(mu, np.eye(2 * K)[l]) for l in ls])      # even modes
    proj = V * w * (2 * ls[:, None] + 1) / 2
    n, m = N + 1, len(ls)
    A = np.zeros((n * m, n * m))
    for j, l in enumerate(ls):
        B = s[:, None]**2 * (D @ D) - l * (l + 1) * np.eye(n)
        B[0] = D[0] - .5 * np.eye(n)[0]; B[-1] = np.eye(n)[-1]
        A[j * n:(j + 1) * n, j * n:(j + 1) * n] = B
    mask = np.ones(n); mask[[0, -1]] = 0
    u = np.zeros(n * m); out = []
    for J in Jmax_list:
        S = 2.25 * J * J * (1 - mu**2)[:, None] * s**4 * mask
        for it in range(60):
            psi = 1 + s + V.T @ u.reshape(m, n)                      # (K, n)
            F = A @ u + (proj @ (S * psi**-7)).ravel()
            T = np.einsum("ak,bk,ki->abi", proj, V, -7 * S * psi**-8)
            Jac = A.copy()
            for a in range(m):
                for b in range(m):
                    Jac[a * n + np.arange(n), b * n + np.arange(n)] += T[a, b]
            du = np.linalg.solve(Jac, -F); u = u + du
            if abs(du).max() < 1e-11:
                break
        else:
            raise RuntimeError("Newton did not converge")
        U = u.reshape(m, n)
        M = 2 * (1 + (D @ U[0])[-1])
        psi = 1 + 1 + V.T @ U[:, 0]
        out.append((J, M, 2 * np.pi * np.sum(w * psi**4)))
    return out


Js = [0, .5, 1, 2, 5, 10, 20, 50, 100, 300, 1000]
lo, hi = solve(Js, 56, 12), solve(Js, 72, 16)
rows = []
for (J, M0, A0), (_, M, A) in zip(lo, hi):
    err = abs(M / M0 - 1) + abs(A / A0 - 1)
    rows.append(dict(J_over_M2=J / M**2, ratio=A / (16 * np.pi * M * M),
                     ratio_with_spin=(A / (16 * np.pi) + 4 * np.pi * J * J / A) / M**2,
                     resolution_change=err))
    print("J/M^2={J_over_M2:.4f}  A/16piM^2={ratio:.6f}  with spin term={ratio_with_spin:.6f}"
          "  (resolution change {resolution_change:.1e})".format(**rows[-1]))
json.dump(rows, open("benchmarks/bowen_york_spin.json", "w"), indent=1)
assert all(t["resolution_change"] < 1e-5 for t in rows)
assert all(t["ratio"] <= 1 + 1e-6 and t["ratio_with_spin"] <= 1 + 1e-6 for t in rows)
print("[PASS] both inequalities hold for every spin tested")
