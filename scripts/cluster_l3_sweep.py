"""Area ratios for the 5000-cluster sample with an l = 1, 2, 3 deformed sphere.

Run: python3 scripts/cluster_l3_sweep.py
Writes benchmarks/cluster_l3_sweep.jsonl and prints the summary next to the l <= 2 sweep.

Same setting as scripts/cluster_multipole_sweep.py. The deformation f is a general polynomial of
degree 1 to 3 on the sphere with the mean removed (15 orthonormal functions, l = 1, 2, 3), and the
solver is batched Newton with the analytic gradient, the leading-order Hessian, and backtracking.
"""
import itertools
import json
import os
import time

import numpy as np

import cluster_multipole_sweep as base

T0 = time.time()
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
MAX_IT = 40
TOL = 1e-9
CHUNK = 250


def build_basis(max_deg=3):
    n = base.N
    mons = [e for deg in range(1, max_deg + 1)
            for e in itertools.product(range(deg + 1), repeat=3) if sum(e) == deg]
    B = np.stack([n[..., 0] ** e[0] * n[..., 1] ** e[1] * n[..., 2] ** e[2] for e in mons], -1)
    mean = np.sum(base.W[..., None] * B, axis=(0, 1)) / (4 * np.pi)
    B = B - mean
    Wf = base.W.reshape(-1)
    Bf = B.reshape(-1, B.shape[-1])
    ev, evec = np.linalg.eigh(Bf.T @ (Wf[:, None] * Bf))
    keep = ev > 1e-10 * ev.max()
    Q = evec[:, keep] / np.sqrt(ev[keep])  # orthonormal on the sphere
    Bo = np.einsum("abm,mk->abk", B, Q)
    # tangential gradients by the chain rule on the ambient polynomial extension
    G = np.zeros(n.shape[:2] + (len(mons), 3))
    for j, e in enumerate(mons):
        x, y, z = n[..., 0], n[..., 1], n[..., 2]
        gx = e[0] * x ** max(e[0] - 1, 0) * y ** e[1] * z ** e[2] if e[0] else 0 * x
        gy = e[1] * x ** e[0] * y ** max(e[1] - 1, 0) * z ** e[2] if e[1] else 0 * x
        gz = e[2] * x ** e[0] * y ** e[1] * z ** max(e[2] - 1, 0) if e[2] else 0 * x
        G[:, :, j, :] = np.stack([gx, gy, gz], -1)
    G = np.einsum("abmk,mj->abjk", G, Q)
    radial = np.einsum("abjk,abk->abj", G, n)
    T = G - radial[..., None] * n[..., None, :]
    return Bo, T


def leading_hessian(Bo, T):
    return (16 / (64 * np.pi)) * (np.einsum("ab,abj,abk->jk", base.W, Bo, Bo)
                                  + np.einsum("ab,abjk,abik->ji", base.W, T, T))


def main():
    Bo, T = build_basis(3)
    H0 = leading_hessian(Bo, T)
    base.B_GRID, base.T_GRID = Bo, T
    K = Bo.shape[-1]
    print(f"basis size {K} (l = 1, 2, 3)")
    rng = np.random.default_rng(20270102)
    clusters = base.sample_clusters(rng, base.N_CLUSTERS)
    N = len(clusters)
    n_max = max(len(cl[1]) for cl in clusters)
    A = np.zeros((N, n_max))
    C = np.zeros((N, n_max, 3))
    S = np.zeros(N)
    for i, (k, a, c, s_tot, _) in enumerate(clusters):
        A[i, :k] = a
        C[i, :k] = c
        S[i] = s_tot
    R_def = np.zeros(N)
    p_all = np.zeros((N, K))
    gnorm = np.zeros(N)
    iters = np.zeros(N, dtype=int)
    for lo in range(0, N, CHUNK):
        sl = slice(lo, min(lo + CHUNK, N))
        a, c, s_tot = A[sl], C[sl], S[sl]
        nc = np.einsum("ijk,bmk->bijm", base.N, c)
        c2 = np.sum(c * c, axis=-1)
        B = a.shape[0]
        p = np.zeros((B, K))
        active = np.ones(B, dtype=bool)
        local_iters = np.zeros(B, dtype=int)
        for it in range(MAX_IT):
            idx = np.where(active)[0]
            if idx.size == 0:
                break
            R, g = base.ratio_and_grad(p[idx], a[idx], c[idx], s_tot[idx], nc[idx], c2[idx])
            done = np.max(np.abs(g), axis=1) < TOL
            active[idx[done]] = False
            idx, g, R = idx[~done], g[~done], R[~done]
            if idx.size == 0:
                break
            step = -np.linalg.solve(H0, g.T).T
            scale = np.ones(idx.size)
            for _ in range(6):  # backtracking: accept the first step that does not increase R
                Rn, _ = base.ratio_and_grad(p[idx] + scale[:, None] * step, a[idx], c[idx],
                                            s_tot[idx], nc[idx], c2[idx])
                bad = Rn > R
                if not bad.any():
                    break
                scale[bad] *= 0.5
            p[idx] += scale[:, None] * step
            local_iters[idx] += 1
        R_fin, g_fin = base.ratio_and_grad(p, a, c, s_tot, nc, c2)
        R_def[sl] = R_fin
        p_all[sl] = p
        gnorm[sl] = np.max(np.abs(g_fin), axis=1)
        iters[sl] = local_iters
    max_f = max(np.max(np.abs(np.einsum("abk,k->ab", Bo, p_all[i]))) for i in range(N))
    print(f"deformed l<=3: max R = {R_def.max():.6f}, mean = {R_def.mean():.6f}, "
          f"R > 1 in {np.mean(R_def > 1):.2%} ({np.sum(R_def > 1)} clusters)")
    print(f"converged (|grad|_inf < {TOL}): {np.mean(gnorm < TOL):.1%}; "
          f"median iterations {np.median(iters)}; max |f| = {max_f:.3f}")
    print(f"runtime {time.time() - T0:.1f} s")
    out = os.path.join(ROOT, "benchmarks", "cluster_l3_sweep.jsonl")
    with open(out, "w") as fh:
        for i, (k, a, c, s_tot, eta) in enumerate(clusters):
            fh.write(json.dumps({"n": k, "eta": round(float(eta), 6),
                                 "R_deformed_l3": float(R_def[i]),
                                 "grad_inf": float(gnorm[i]),
                                 "newton_iters": int(iters[i])}) + "\n")


if __name__ == "__main__":
    main()
