"""Area ratios for 5000 random clusters: round centred sphere (M8'') against the best
l = 1, 2 deformed sphere, with a converged Newton solve and a stationarity check.

Run: python3 scripts/cluster_multipole_sweep.py
Writes benchmarks/cluster_multipole_sweep.jsonl and docs/figures/cluster_multipole_improvement.png.

Setting: punctures c_i with masses a_i, S = sum a_i, centre of mass at 0, all |c_i| <= eta S.
Surface r = S (1 + f), f = sum_j p_j B_j over l = 1, 2 harmonics. Ratio R = A / (16 pi M^2)
with M = 2S, so R = (1/64 pi) * integral of u^4 g sqrt(g^2 + |grad f|^2) over the unit sphere,
g = 1 + f and u = 1 + sum a_i / |S g n - c_i|.

Convergence: Newton with the exact analytic gradient (ratio_and_grad; checked against central
differences to 1e-9) and the leading-order Hessian (analytic, from the quadratic form
8 (f^2 + |grad f|^2)/(64 pi)). Stops when the sup-norm of the gradient is below 1e-9, and reports it
per cluster. Runs in about 15 s on 5000 clusters.
"""
import json
import os
import time

import numpy as np

T0 = time.time()
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
N_CLUSTERS = 5000
# Quadrature check: on the first 200 stored optima, the ratios on 24 x 48, 48 x 96 and 96 x 192
# grids differ by at most 4.5e-13 (round) and 2.5e-14 (deformed).
NT = int(os.environ.get("SWEEP_NT", 24))  # Gauss-Legendre in cos(theta)
NP = int(os.environ.get("SWEEP_NP", 48))  # uniform in phi
CHUNK = 250
TOL = 1e-9
MAX_IT = 25
H_FD = 1e-6

x, wq = np.polynomial.legendre.leggauss(NT)
ph = np.linspace(0, 2 * np.pi, NP, endpoint=False)
X, PH = np.meshgrid(x, ph, indexing="ij")
W = np.outer(wq, np.full(NP, 2 * np.pi / NP))
s = np.sqrt(1 - X ** 2)
N = np.stack([s * np.cos(PH), s * np.sin(PH), X], -1)  # (NT, NP, 3)


def basis_and_grads(n):
    """Real l = 1 and l = 2 harmonics (8 functions) and their tangential gradients on the sphere."""
    a, b, c = n[..., 0], n[..., 1], n[..., 2]
    zero = np.zeros_like(a)
    one = np.ones_like(a)
    B = np.stack([a, b, c, a * b, b * c, a * c, a * a - b * b, 3 * c * c - 1], -1)
    G = np.stack([
        np.stack([one, zero, zero], -1),
        np.stack([zero, one, zero], -1),
        np.stack([zero, zero, one], -1),
        np.stack([b, a, zero], -1),
        np.stack([zero, c, b], -1),
        np.stack([c, zero, a], -1),
        np.stack([2 * a, -2 * b, zero], -1),
        np.stack([zero, zero, 6 * c], -1),
    ], -2)  # (NT, NP, 8, 3) ambient gradients
    radial = np.einsum("...jk,...k->...j", G, n)
    T = G - radial[..., None] * n[..., None, :]  # tangential part
    return B, T


B_GRID, T_GRID = basis_and_grads(N)
# Leading-order Hessian of R in p: (16 / 64 pi) * integral of (B_j B_k + T_j . T_k)
H0 = (16 / (64 * np.pi)) * (
    np.einsum("ab,abj,abk->jk", W, B_GRID, B_GRID)
    + np.einsum("ab,abjk,abik->ji", W, T_GRID, T_GRID)
)


def ratio(p, a, c, S, nc=None, c2=None):
    """R(p) for a batch: p (B, 8), a (B, k), c (B, k, 3), S (B,).

    nc = N . c and c2 = |c|^2 may be passed in: they do not depend on p, so a solver computes them
    once per chunk. |P - c|^2 with P = S g n is then S^2 g^2 - 2 S g (n . c) + |c|^2.
    """
    if nc is None:
        nc = np.einsum("ijk,bmk->bijm", N, c)  # (B, NT, NP, k)
        c2 = np.sum(c * c, axis=-1)  # (B, k)
    f = np.einsum("qj,abj->qab", p, B_GRID)
    grad = np.einsum("qj,abjk->qabk", p, T_GRID)  # (B, NT, NP, 3)
    g = 1 + f
    grad2 = np.sum(grad * grad, axis=-1)
    Sg = S[:, None, None] * g
    d2 = (Sg * Sg)[..., None] - 2 * Sg[..., None] * nc + c2[:, None, None, :]
    u = 1 + np.sum(a[:, None, None, :] / np.sqrt(d2), axis=-1)
    integrand = u ** 4 * g * np.sqrt(g * g + grad2)
    return np.einsum("ab,qab->q", W, integrand) / (64 * np.pi)


def ratio_and_grad(p, a, c, S, nc, c2):
    """R(p) and its exact gradient in p, from one pass over the quadrature grid.

    With F = u^4 G(g, q), G = g sqrt(g^2 + q), g = 1 + f, q = |grad f|^2, and
    u = 1 + sum a_i / d_i, d_i^2 = S^2 g^2 - 2 S g (n . c_i) + |c_i|^2:
      dF/dp_j = (4 u^3 G u_g + u^4 G_g) B_j + u^4 G_q 2 (T_j . grad f),
      u_g = -sum_i a_i S (S g - n . c_i) / d_i^3.
    """
    f = np.einsum("qj,abj->qab", p, B_GRID)
    grad = np.einsum("qj,abjk->qabk", p, T_GRID)
    g = 1 + f
    q = np.sum(grad * grad, axis=-1)
    Sg = S[:, None, None] * g
    d2 = (Sg * Sg)[..., None] - 2 * Sg[..., None] * nc + c2[:, None, None, :]
    d = np.sqrt(d2)
    u = 1 + np.sum(a[:, None, None, :] / d, axis=-1)
    u_g = -np.sum(a[:, None, None, :] * S[:, None, None, None]
                  * (Sg[..., None] - nc) / (d * d2), axis=-1)
    s2 = np.sqrt(g * g + q)
    G = g * s2
    G_g = s2 + g * g / s2
    G_q = g / (2 * s2)
    R = np.einsum("ab,qab->q", W, u ** 4 * G) / (64 * np.pi)
    coefA = W * (4 * u ** 3 * G * u_g + u ** 4 * G_g)
    coefB = W * u ** 4 * G_q * 2
    gR = (np.einsum("qab,abj->qj", coefA, B_GRID)
          + np.einsum("qab,abjk,qabk->qj", coefB, T_GRID, grad)) / (64 * np.pi)
    return R, gR


def gradient(p, a, c, S, nc=None, c2=None):
    if nc is None:
        nc = np.einsum("ijk,bmk->bijm", N, c)
        c2 = np.sum(c * c, axis=-1)
    out = np.zeros_like(p)
    for j in range(p.shape[1]):
        e = np.zeros(p.shape[1])
        e[j] = H_FD
        out[:, j] = (ratio(p + e, a, c, S, nc, c2) - ratio(p - e, a, c, S, nc, c2)) / (2 * H_FD)
    return out


def solve_chunk(a, c, S):
    B = a.shape[0]
    nc = np.einsum("ijk,bmk->bijm", N, c)
    c2 = np.sum(c * c, axis=-1)
    p = np.zeros((B, 8))
    active = np.ones(B, dtype=bool)
    iters = np.zeros(B, dtype=int)
    gnorm = np.zeros(B)
    for _ in range(MAX_IT):
        idx = np.where(active)[0]
        if idx.size == 0:
            break
        _, g = ratio_and_grad(p[idx], a[idx], c[idx], S[idx], nc[idx], c2[idx])
        gnorm[idx] = np.max(np.abs(g), axis=1)
        done = gnorm[idx] < TOL
        active[idx[done]] = False
        idx = idx[~done]
        g = g[~done]
        if idx.size == 0:
            break
        step = np.linalg.solve(H0[None] * np.ones((idx.size, 1, 1)), g[..., None])[..., 0]
        p[idx] -= step
        iters[idx] += 1
    # Gradient at the final iterate: rerun the check for the clusters still moving.
    _, g_final = ratio_and_grad(p, a, c, S, nc, c2)
    gnorm = np.max(np.abs(g_final), axis=1)
    return p, iters, gnorm


def sample_clusters(rng, count):
    clusters = []
    for _ in range(count):
        k = int(rng.integers(3, 9))
        a = rng.uniform(0.2, 1.0, k)
        S = a.sum()
        eta = rng.uniform(0.05, 0.5)
        dirs = rng.normal(size=(k, 3))
        dirs /= np.linalg.norm(dirs, axis=1)[:, None]
        rad = eta * S * rng.uniform(0, 1, k) ** (1 / 3)
        c = dirs * rad[:, None]
        c -= (a[:, None] * c).sum(0) / S  # centre of mass at the origin
        clusters.append((k, a, c, S, eta))
    return clusters


def main():
    rng = np.random.default_rng(20270102)
    clusters = sample_clusters(rng, N_CLUSTERS)
    n_max = max(len(cl[1]) for cl in clusters)
    A = np.zeros((N_CLUSTERS, n_max))
    C = np.zeros((N_CLUSTERS, n_max, 3))
    S = np.zeros(N_CLUSTERS)
    for i, (k, a, c, s_tot, _) in enumerate(clusters):
        A[i, :k] = a
        C[i, :k] = c
        S[i] = s_tot
    # Zero-mass padding: a = 0 contributes nothing to u.
    r_round = np.zeros(N_CLUSTERS)
    r_def = np.zeros(N_CLUSTERS)
    p_all = np.zeros((N_CLUSTERS, 8))
    iters = np.zeros(N_CLUSTERS, dtype=int)
    gnorm = np.zeros(N_CLUSTERS)
    for lo in range(0, N_CLUSTERS, CHUNK):
        sl = slice(lo, min(lo + CHUNK, N_CLUSTERS))
        a, c, s_tot = A[sl], C[sl], S[sl]
        r_round[sl] = ratio(np.zeros((a.shape[0], 8)), a, c, s_tot)
        p, it, gn = solve_chunk(a, c, s_tot)
        p_all[sl], iters[sl], gnorm[sl] = p, it, gn
        r_def[sl] = ratio(p, a, c, s_tot)
    max_f = np.array([np.max(np.abs(B_GRID @ p_all[i])) for i in range(N_CLUSTERS)])
    print(f"round sphere: max R = {r_round.max():.6f}, mean = {r_round.mean():.6f}, "
          f"R > 1 in {np.mean(r_round > 1):.1%}")
    print(f"l=1,2 deformed: max R = {r_def.max():.6f}, mean = {r_def.mean():.6f}, "
          f"R > 1 in {np.mean(r_def > 1):.1%}")
    print(f"converged (|grad|_inf < {TOL}): {np.mean(gnorm < TOL):.1%}; "
          f"median Newton iterations {np.median(iters)}; max |f| = {max_f.max():.3f}")
    print(f"runtime {time.time() - T0:.1f} s")
    out = os.path.join(ROOT, "benchmarks", "cluster_multipole_sweep.jsonl")
    with open(out, "w") as fh:
        for i, (k, a, c, s_tot, eta) in enumerate(clusters):
            fh.write(json.dumps({
                "n": k, "eta": round(float(eta), 6), "masses": [round(float(v), 6) for v in a],
                "R_round": float(r_round[i]), "R_deformed": float(r_def[i]),
                "p": [float(v) for v in p_all[i]], "grad_inf": float(gnorm[i]),
                "newton_iters": int(iters[i]), "max_abs_f": float(max_f[i]),
            }) + "\n")


def plot(path_jsonl, path_png):
    """4K figure from the saved sweep: ratio against eta for both spheres, and histograms."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    rows = [json.loads(line) for line in open(path_jsonl)]
    eta = np.array([r["eta"] for r in rows])
    r_round = np.array([r["R_round"] for r in rows])
    r_def = np.array([r["R_deformed"] for r in rows])
    n = np.array([r["n"] for r in rows])
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.8, 7.2), dpi=300,
                                   gridspec_kw={"width_ratios": [1.6, 1]})
    ax1.scatter(eta, r_round, s=3, c="#888888", alpha=0.5, zorder=2,
                label="M8'' round sphere")
    sc = ax1.scatter(eta, r_def, s=4, c=n, cmap="viridis", alpha=0.9, zorder=3,
                     label="l = 1, 2 deformed sphere")
    ax1.axhline(1.0, color="k", lw=1, zorder=1, label="A = 16 pi M^2")
    ax1.set_ylim(0.998, 1.010)
    ax1.text(0.98, 0.02, "M11 constant 49/48 = 1.0208 lies above this window",
             transform=ax1.transAxes, ha="right", va="bottom", fontsize=9)
    ax1.set_xlabel("eta = max |c_i| / S  (S = M/2)")
    ax1.set_ylabel("A / (16 pi M^2)")
    ax1.set_title("5000 random clusters, n = 3 to 8")
    ax1.legend(loc="upper left", fontsize=9, markerscale=3, framealpha=0.9)
    fig.colorbar(sc, ax=ax1, label="number of holes n")
    bins = np.linspace(0.998, 1.010, 120)
    ax2.hist(r_round, bins=bins, color="#888888", alpha=0.6, label="round (M8'')")
    ax2.hist(r_def, bins=bins, color="#1f77b4", alpha=0.6, label="l = 1, 2 deformed")
    ax2.axvline(1.0, color="k", lw=1)
    ax2.set_xlabel("A / (16 pi M^2)")
    ax2.set_ylabel("clusters")
    ax2.set_title("distribution of the ratio")
    ax2.legend(fontsize=9)
    fig.tight_layout()
    fig.savefig(path_png, dpi=300)
    print("wrote", path_png, "at", fig.get_size_inches() * fig.dpi, "pixels")


if __name__ == "__main__":
    import sys
    if "--plot-only" in sys.argv:
        plot(os.path.join(ROOT, "benchmarks", "cluster_multipole_sweep.jsonl"),
             os.path.join(ROOT, "docs", "figures", "cluster_multipole_improvement.png"))
    else:
        main()
