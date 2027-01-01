"""Multipole tensors of a cluster of black holes, in exact arithmetic (sum of alpha = 1, M = 2).

Second-order area defect of any tight cluster, centre of mass at 0 (derivation in
docs/ARITHMETIC_TENSOR_GEOMETRY.md; on paper, checked here against exact quadrature):
  1 - A/16piM^2 = sum_(l>=2) (l-1)(l+2) / (2 (l^2+l+1)(2l+1)) * K_l + higher order,
  K_l = sum_ij a_i a_j |c_i|^l |c_j|^l P_l(cos angle_ij), the squared norm of the l-th tensor.
"""
import itertools
import json
from fractions import Fraction as Q
import numpy as np

rng = np.random.default_rng(0)
PHI = (1 + 5**.5) / 2


def leg(l, x):
    a, b = 1, x
    if l == 0:
        return a
    for k in range(1, l):
        a, b = b, ((2 * k + 1) * x * b - k * a) / (k + 1)
    return b


def weight(l):
    return Q((l - 1) * (l + 2), 2 * (l * l + l + 1) * (2 * l + 1))


signs = list(itertools.product((1, -1), repeat=3))
cyc = lambda v: [np.roll(v, k) for k in range(3)]
golden = lambda p: [w for s, t in itertools.product((1, -1), repeat=2) for w in cyc((0, s * p[0], t * p[1]))]
SOLIDS = {"tetrahedron": [s for s in signs if np.prod(s) == 1],
          "octahedron": [s * np.eye(3)[i] for i in range(3) for s in (1, -1)],
          "cube": signs, "icosahedron": golden((1, PHI)),
          "dodecahedron": signs + golden((1 / PHI, PHI))}
SOLIDS = {k: np.array(v, float) / np.linalg.norm(v[0]) for k, v in SOLIDS.items()}

# quadrature on the sphere, exact for degree < 80
xg, wg = np.polynomial.legendre.leggauss(40)
ph = np.arange(80) * np.pi / 40
X, F = np.meshgrid(xg, ph, indexing="ij"); ST = np.sqrt(1 - X * X)
OM = np.stack([ST * np.cos(F), ST * np.sin(F), X], -1)
WT = np.repeat(wg[:, None], 80, 1) / 160


def dlegs(L, x):
    """P_l and P_l' for l <= L."""
    P, D = [np.ones_like(x), x], [np.zeros_like(x), np.ones_like(x)]
    for l in range(1, L):
        P.append(((2 * l + 1) * x * P[l] - l * P[l - 1]) / (l + 1))
        D.append(D[l - 1] + (2 * l + 1) * P[l])
    return P, D


def trial_area(a, c, L=14, shift=lambda l: (2 * l + 1) / (l * l + l + 1)):
    """A/16piM^2 - 1 of the surface r = exp(sum_l shift(l) h_l): an upper bound for the least area."""
    W, grad = np.zeros(X.shape), np.zeros(OM.shape)
    for ai, ci in zip(a, c):
        n = np.linalg.norm(ci)
        if n < 1e-14:
            continue
        u = np.clip(OM @ (ci / n), -1, 1); P, D = dlegs(L, u)
        W += ai * sum(shift(l) * n**l * P[l] for l in range(2, L + 1))
        dd = ai * sum(shift(l) * n**l * D[l] for l in range(2, L + 1))
        grad += dd[..., None] * (ci / n - u[..., None] * OM)
    r = np.exp(W)
    psi = 1 + sum(ai / np.linalg.norm(r[..., None] * OM - ci, axis=-1) for ai, ci in zip(a, c))
    return float(np.sum(WT * (psi**4 * r * r * np.sqrt(1 + (grad**2).sum(-1)) / 16 - 1)))


def predicted(a, c, L=14):
    G = c @ c.T; n = np.sqrt(np.diag(G)); nn = np.maximum(np.outer(n, n), 1e-300)
    K = [a @ (nn**l * leg(l, np.clip(G / nn, -1, 1))) @ a for l in range(2, L + 1)]
    return -sum(float(weight(l)) * k for l, k in zip(range(2, L + 1), K))


def quadrupole(a, c):
    """Exact trace-free tensor Q_ij = sum a (c_i c_j - |c|^2 delta_ij / 3), centre of mass at 0."""
    S = sum(a); a = [t / S for t in a]
    cm = [sum(t * v[k] for t, v in zip(a, c)) for k in range(3)]
    c = [[v[k] - cm[k] for k in range(3)] for v in c]
    M = [[sum(t * v[i] * v[j] for t, v in zip(a, c)) for j in range(3)] for i in range(3)]
    q = sum(M[i][i] for i in range(3))
    return [[M[i][j] - (q / 3 if i == j else 0) for j in range(3)] for i in range(3)], q


def invariants(T):
    t2 = sum(T[i][j] * T[i][j] for i in range(3) for j in range(3))
    det = sum(T[0][i] * (T[1][(i + 1) % 3] * T[2][(i + 2) % 3]
                         - T[1][(i + 2) % 3] * T[2][(i + 1) % 3]) for i in range(3))
    return t2, det


def jinv(t2, det):
    """j of y^2 = det(x - Q) = x^3 - (t2/2) x - det; None when the cubic is singular."""
    a = t2 / 2; disc = 4 * a**3 - 27 * det**2
    return None if disc == 0 else 1728 * 4 * a**3 / disc


if __name__ == "__main__":
    out = {"platonic": []}
    for name, v in SOLIDS.items():                       # first tensor that survives the symmetry
        a = np.ones(len(v)) / len(v); cosg = v @ v.T
        l = next(l for l in range(1, 20) if a @ leg(l, cosg) @ a > 1e-9)
        K = Q(a @ leg(l, cosg) @ a).limit_denominator(2000)
        assert abs(float(K) - a @ leg(l, cosg) @ a) < 1e-12
        coef, d = weight(l) * K, {3: .15, 4: .2, 6: .3}[l]
        got = -trial_area(a, d * v) / d**(2 * l)
        out["platonic"].append(dict(solid=name, holes=len(v), degree=l, eisenstein_norm=l * l + l + 1,
                                    coefficient=str(coef), value=float(coef), quadrature=got, delta=d))
        print(f"{name:12} defect = {str(coef):>9} d^{2*l:<2}  = {float(coef):.6f}   quadrature {got:.6f}")
        assert abs(got / float(coef) - 1) < .05
    rows = []                                            # random clusters, any shape and masses
    for _ in range(300):
        n = rng.integers(2, 8); a = rng.random(n)**2 + 1e-3; a /= a.sum()
        c = rng.normal(size=(n, 3)); c -= a @ c; c *= .3 * rng.random() / np.linalg.norm(c, axis=1).max()
        rows.append((trial_area(a, c), predicted(a, c)))
    rows = np.array(rows); big = rows[:, 1] < -1e-9
    out["random_clusters"] = dict(samples=len(rows), largest_defect_sign=float(rows[:, 0].max()),
                                  median_ratio=float(np.median(rows[big, 0] / rows[big, 1])))
    assert rows[:, 0].max() < 1e-13
    tri = []                                             # three holes: exact identities over Q
    for _ in range(2000):
        a = [Q(int(rng.integers(1, 30))) for _ in range(3)]; S = sum(a)
        c = [[Q(int(t), int(rng.integers(1, 9))) for t in rng.integers(-9, 10, 3)] for _ in range(3)]
        T, q = quadrupole(a, c); t2, det = invariants(T)
        e, f = ([c[k][i] - c[0][i] for i in range(3)] for k in (1, 2))
        x = [e[1] * f[2] - e[2] * f[1], e[2] * f[0] - e[0] * f[2], e[0] * f[1] - e[1] * f[0]]
        area2 = sum(v * v for v in x) / 4                # squared area of the triangle
        assert t2 == Q(2, 3) * q * q - 8 * a[0] * a[1] * a[2] * area2 / S**3
        assert -(-q / 3)**3 + t2 / 2 * (-q / 3) + det == 0         # -q/3 is always a rational root
        j = jinv(t2, det); assert j is None or j >= 1728
        if j is not None:
            tri.append(j)
    out["three_holes"] = dict(samples=2000, smallest_j=float(min(tri)), nonsingular=len(tri))
    hank = []                                            # number of holes = rank of the Hankel matrix
    for n in range(1, 7):
        z = [Q(int(t), 7) for t in rng.choice(np.arange(-20, 21), n, replace=False)]
        a = [Q(int(t)) for t in rng.integers(1, 9, n)]
        m = [sum(s * y**k for s, y in zip(a, z)) for k in range(2 * n + 1)]

        def det(k):
            A = [[m[i + j] for j in range(k)] for i in range(k)]; d = Q(1)
            for i in range(k):
                p = next((r for r in range(i, k) if A[r][i]), None)
                if p is None:
                    return Q(0)
                if p != i:
                    A[i], A[p] = A[p], A[i]; d = -d
                d *= A[i][i]
                for r in range(i + 1, k):
                    t = A[r][i] / A[i][i]; A[r] = [u - t * v for u, v in zip(A[r], A[i])]
            return d
        vdm = np.prod([(z[i] - z[j])**2 for i in range(n) for j in range(i)]) if n > 1 else 1
        assert det(n) == np.prod(a) * vdm and det(n + 1) == 0
        hank.append(n)
    out["hankel_rank_checked_for_holes"] = hank
    json.dump(out, open("benchmarks/atg_clusters.json", "w"), indent=1)
    print("[PASS] tensor identities exact; formula agrees with quadrature; "
          f"{len(rows)} random clusters, none violates the inequality")
