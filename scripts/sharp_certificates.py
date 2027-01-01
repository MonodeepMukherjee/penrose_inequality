"""Exact certificates for two sharp bounds proved on paper in docs/WRITEUP.md (M11, M12), with S = 1.

M11  all distances >= 61/50: three polynomial inequalities on (0, 1/2], by Bernstein coefficients.
M12  cluster within 1/8 of its centre of mass: the error budget is below 40/9, with every series
     and exponential replaced by a rational upper bound.
Then both are compared with quadrature on random configurations (floating point, a check only).
"""
import json
from fractions import Fraction as F
from math import comb
import numpy as np


# --- polynomials with rational coefficients, lowest degree first
def add(p, q, s=1):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + s * (q[i] if i < len(q) else F(0)) for i in range(n)]


def mul(*ps):
    r = [F(1)]
    for p in ps:
        t = [F(0)] * (len(r) + len(p) - 1)
        for i, a in enumerate(r):
            for j, b in enumerate(p):
                t[i + j] += a * b
        r = t
    return r


def sc(c, p): return [F(c) * a for a in p]
def der(p): return [i * p[i] for i in range(1, len(p))]


def compose(p, a, b):                       # p(a + b x)
    r = [F(0)]
    for c in reversed(p):
        r = add(mul(r, [F(a), F(b)]), [c])
    return r


def positive(p):                            # all Bernstein coefficients on [0, 1/2] positive
    q = compose(p, 0, F(1, 2))
    n = len(q) - 1
    return all(sum(F(comb(i, j), comb(n, j)) * q[j] for j in range(i + 1)) > 0
               for i in range(n + 1))


def separation(k):
    """g(x) = x^2 num/den bounds the share of a hole of mass x; returns the three checks."""
    k = F(k)
    X, B, E = [F(0), F(1)], [F(1), F(-1)], [k + 1, F(-1)]           # r = k x / E
    a = sc(1 / k, add([k], E))
    E2, X2 = mul(E, E), mul(X, X)
    U = add(E2, X2, -1)                                             # 1 - z^2 = U / E2
    T = sc(3, mul(a, a, a, a, U, U))
    T = add(T, sc(12 / k, mul(a, a, a, B, U, U)))
    T = add(T, sc(6 / k**2, mul(a, a, B, B, U, add(sc(3, U), X2))))
    T = add(T, sc(12 / k**3, mul(a, B, B, B, E2, U)))
    T = add(T, sc(3 / k**4, mul(B, B, B, B, E2, E2)))
    num, den = sc(k * k, T), sc(48, mul(E2, U, U))
    n1 = mul(X, num)
    nr, dr = compose(num, 1, -1), compose(den, 1, -1)
    Q = add(add(mul(den, dr), mul(X2, num, dr), -1), mul(B, B, nr, den), -1)
    assert Q[0] == 0
    return (positive(add(den, n1, -1)), positive(add(mul(der(n1), den), mul(n1, der(den)), -1)),
            positive(Q[1:])), (num, den)


def up(x, digits=12):                       # round a fraction up
    return F(-((-x.numerator * 10**digits) // x.denominator), 10**digits)


def budget(d):
    """Rational upper bound for the error of M12 in units of <h^2>."""
    d, n = F(d), 30
    w = up(2 * sum(d**l / (l + 1) for l in range(2, n)) + 2 * d**n / (1 - d))
    y = w / 2
    e = up(1 + y + y**2 / 2 + y**3)                                 # >= exp(y), as 0 <= y <= 1
    assert 0 <= y <= 1
    half = F(1, 2)
    # tails: (l + 1/2)^2 <= 4^l for l >= 2, and 4 d e^2 < 1
    q = 4 * d * e * e
    assert q < 1
    g1 = up(sum((l + half) * d**l for l in range(2, n)) + (4 * d)**n / (1 - 4 * d))
    G = up(sum((l + half)**2 * d**l * e**(2 * l + 1) for l in range(2, n)) + e * q**n / (1 - q))
    k = d * d / (1 - d)
    s = up(w * e / 4 + g1 + w * G / 2)                              # cosh(w/2) <= e
    Y = up(k + w * s)
    return (32 * w**2 * e / 192 * F(4, 9) + 16 * G * F(4, 9) + 24 * (F(4, 3) * s + F(4, 9) * s**2)
            + (8 * Y + Y**2) * (1 + F(2, 3) * s)**2 + 2 * ((2 + Y)**4 - 16))


checks, (num, den) = separation(F(61, 50))
print("M11 at 61/50: g <= x, g/x increasing, g(y) + g(1-y) < 1:", checks)
assert all(checks)
assert all(separation(F(5, 4))[0])
b = budget(F(1, 8))
print(f"M12 at 1/8: error budget < {float(up(b, 4))} < 40/9 = {40/9:.4f}")
assert b < F(40, 9)

# --- quadrature on random configurations
rng = np.random.default_rng(3)
m, wm = np.polynomial.legendre.leggauss(28)
ph = np.arange(56) * np.pi / 28
M, P = np.meshgrid(m, ph, indexing="ij")
TH = np.stack([np.sqrt(1 - M**2) * np.cos(P), np.sqrt(1 - M**2) * np.sin(P), M], -1).reshape(-1, 3)
W = np.repeat(wm, 56) / 112


def psi(x, a, c): return 1 + sum(ai / np.linalg.norm(x - ci, axis=1) for ai, ci in zip(a, c))


worst_sep = 0
for _ in range(100):
    n = rng.integers(2, 6)
    a = rng.dirichlet(np.ones(n) * rng.choice([.3, 1, 5]))
    c = rng.normal(size=(n, 3))
    dist = min(np.linalg.norm(c[i] - c[j]) for i in range(n) for j in range(i))
    c *= 1.22 / dist
    r = a / (1 + (1 - a) / 1.22)
    area = sum(ri**2 * (W * psi(ci + ri * TH, a, c)**4).sum() for ri, ci in zip(r, c)) / 16
    worst_sep = max(worst_sep, area)
t, wt = np.polynomial.legendre.leggauss(12)
t, wt = (t + 1) / 2, wt / 2
worst_tight = -9
for _ in range(100):
    n = rng.integers(2, 8)
    a = rng.dirichlet(np.ones(n))
    c = rng.normal(size=(n, 3))
    c -= a @ c
    c *= .125 / np.linalg.norm(c, axis=1).max()
    w, G = np.zeros(len(TH)), np.zeros_like(TH)
    for ai, ci in zip(a, c):
        for tk, wk in zip(t, wt):
            R = np.linalg.norm(TH - tk * ci, axis=1)
            w += 2 * ai * wk * (1 / R - 1)
            G += 2 * ai * wk * tk * ci / R[:, None]**3
    G -= (G * TH).sum(1)[:, None] * TH
    h = psi(TH, a, c) - 2
    R = np.exp(w)
    area = (W * psi(R[:, None] * TH, a, c)**4 * R**2 * np.sqrt(1 + (G**2).sum(1))).sum()
    worst_tight = max(worst_tight, (area - 16) / (W * h * h).sum())
print(f"100 random separated sets at distance 1.22: largest area / 16 pi M^2 = {worst_sep:.5f}")
print(f"100 random tight clusters: largest (area/4pi - 16) / <h^2> = {worst_tight:.4f}, "
      f"second order predicts <= {-40/9:.4f}")
assert worst_sep < 1 and worst_tight < float(b) - 40 / 9
json.dump(dict(separation="61/50", budget_upper=float(up(b, 6)), worst_separated=worst_sep,
               worst_tight=worst_tight), open("benchmarks/sharp_certificates.json", "w"), indent=1)
print("PASS")
