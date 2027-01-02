"""Random spherical charged data: M >= rho/2 + Q^2/(2 rho), and how it fails without its hypotheses.

Setting. Area radius r >= 1, horizon at r = 1 (rho = 1), h = dr/ds, K = (kappa, p/r), q(r) the charge
inside radius r, Misner-Sharp mass m = r (1 - h^2 + p^2) / 2, outside untrapped (|p| <= h). Then
  4 pi r^2 J = r h (kappa - p'),   m' = 4 pi r^2 (mu - J p / h),   4 pi r^2 mu_EM = q^2 / (2 r^2),
and the electromagnetic momentum is zero. "Matter DEC" means mu - mu_EM >= |J|. Past the last grid
point the data are continued as Reissner-Nordstrom, so M = m(R) + q(R)^2 / (2 R) exactly.

Families (J and p are nonzero unless stated):
  matter_dec     q = Q constant, matter DEC: the bound must hold. A third are exact RN (equality).
  no_dec         q = Q, matter of either sign: violations must appear.
  total_dec_only q = Q, J = 0, mu >= |J| but mu < mu_EM: the charged bound must fail while the
                 uncharged M >= rho/2 survives.
  charged_matter matter DEC, q(r) varies: the bound with horizon or total charge can fail; the bound
                 M >= rho/2 + int_rho^oo q^2/(2 r^2) dr must hold.
An audit rebuilds mu and J from (h, p, kappa) alone by finite differences of the constraints.

What this does not prove: nothing is proved here. It samples spherical data only. The bound itself is
a one-line integration of m' >= q^2/(2 r^2), so the sweep tests signs, hypotheses and code, not a
hard inequality. Nothing is said about nonspherical data. Exit status is nonzero if a check fails.
"""
import json
import numpy as np

rng = np.random.default_rng(40)
TOL = 1e-9


def bumps(x, n, amp, k=3):
    """Random sums of Gaussians in x = log r, with their x-derivatives."""
    f, df = np.zeros((n, x.size)), np.zeros((n, x.size))
    for _ in range(k):
        a, c, w = amp * rng.normal(size=(n, 1)), rng.uniform(0, 3, (n, 1)), rng.uniform(.2, 1, (n, 1))
        g = a * np.exp(-((x - c) / w)**2)
        f, df = f + g, df - 2 * (x - c) / w**2 * g
    return f, df


def cumtrapz(f, r):
    out = np.zeros_like(f)
    out[:, 1:] = np.cumsum(.5 * (f[:, 1:] + f[:, :-1]) * np.diff(r), axis=1)
    return out


def sample(kind, n, N=800):
    """Draw n data sets of the given family and keep those with an untrapped exterior."""
    r = np.concatenate([[1.], 1 + np.geomspace(1e-4, 1e4, N)])
    x = np.log(r)
    Q = rng.uniform(-1.3, 1.3, (n, 1))           # |Q| > 1 should be rejected as trapped
    P, dP = bumps(x, n, .4)
    p, dp = P / r, (dP - P) / r**2
    size = 10**rng.uniform(-3, -.3, (n, 1))
    matter = size * bumps(x, n, 1.)[0] / r**2    # matter part of m'
    q = np.repeat(Q, r.size, axis=1)
    m_em = .5 * Q**2 * (1 - 1 / r)               # exact for constant q
    theta, s = rng.choice([0, .5, 1], (n, 1)), rng.choice([-1, 1], (n, 1))
    if kind in ("matter_dec", "charged_matter"):
        matter = np.abs(matter) * rng.choice([0, 1, 1], (n, 1))
    if kind == "total_dec_only":
        matter, theta = -rng.uniform(.01, 1, (n, 1)) * q**2 / (2 * r**2), 0 * theta
    if kind == "charged_matter":
        q = q * rng.choice([0, 1], (n, 1)) + bumps(x, n, .6)[0]
        m_em = cumtrapz(q**2 / (2 * r**2), r)
    m = .5 + m_em + cumtrapz(matter, r)
    f = 1 - 2 * m / r                            # f = h^2 - p^2, so untrapped iff f >= 0
    f[:, 0] = 0
    M = m[:, -1] + q[:, -1]**2 / (2 * r[-1])
    ok = f[:, 1:].min(axis=1) > 0
    h = np.sqrt(np.maximum(f, 0) + p**2)
    v = np.divide(p, h, out=np.zeros_like(p), where=h > 0)
    J = s * theta * np.abs(matter) / np.maximum(1 - s * v, .05)          # 4 pi r^2 J; 1 saturates
    kappa = dp + np.divide(J, r * h, out=np.zeros_like(p), where=h > 0)
    d = dict(q=q, p=p, h=h, kappa=kappa, J=J, mu_m=matter + J * v, M=M, mu_em=q**2 / (2 * r**2),
             q_int=m_em[:, -1] + q[:, -1]**2 / (2 * r[-1]))
    return r, {k: a[ok] for k, a in d.items()}


def audit(kind, n=60, N=20000):
    """Finite-difference mu and J from (h, p, kappa); return worst errors and worst DEC slack."""
    r, d = sample(kind, n, N)
    h, p, k, q = d["h"], d["p"], d["kappa"], d["q"]
    grad = lambda f: np.gradient(f, r, axis=1)
    J = r * h * (k - grad(p))
    mu = (1 - h**2) / 2 - r * grad(h**2) / 2 + r * k * p + p**2 / 2      # 4 pi r^2 mu
    mu_m = mu - q**2 / (2 * r**2)
    cut = slice(2, -2)
    worst = lambda a: float(a[:, cut].max())
    return dict(data=len(h), max_abs_J=worst(np.abs(J)), J_error=worst(np.abs(J - d["J"])),
                mu_error=worst(np.abs(mu_m - d["mu_m"])),
                min_matter_dec_slack=-worst(np.abs(J) - mu_m))


out, good = {}, True
for kind in ("matter_dec", "no_dec", "total_dec_only", "charged_matter"):
    parts = [sample(kind, 500)[1] for _ in range(20)]
    M = np.concatenate([d["M"] for d in parts])
    QH = np.concatenate([d["q"][:, 0] for d in parts])
    QT = np.concatenate([d["q"][:, -1] for d in parts])
    qi = np.concatenate([d["q_int"] for d in parts])
    dec = np.concatenate([(d["mu_m"] >= np.abs(d["J"]) - 1e-12).all(axis=1) for d in parts])
    total = np.concatenate([(d["mu_m"] + d["mu_em"] >= np.abs(d["J"]) - 1e-12).all(axis=1)
                            for d in parts])
    gap = dict(horizon_charge=M - .5 - QH**2 / 2, total_charge=M - .5 - QT**2 / 2,
               charge_integral=M - .5 - qi, uncharged=M - .5)
    out[kind] = dict(samples=len(M), matter_dec_holds=int(dec.sum()), total_dec_holds=int(total.sum()),
                     with_momentum=int(sum((np.abs(d["J"]).max(axis=1) > 1e-6).sum() for d in parts)),
                     max_abs_horizon_charge=float(np.abs(QH).max()),
                     **{k: dict(min_gap=float(g.min()), violations=int((g < -TOL).sum()))
                        for k, g in gap.items()})
out["audit"] = {k: audit(k) for k in ("matter_dec", "charged_matter")}

D, N, T, C = (out[k] for k in ("matter_dec", "no_dec", "total_dec_only", "charged_matter"))
checks = {
    "matter DEC holds as built": D["matter_dec_holds"] == D["samples"] > 1000
    and C["matter_dec_holds"] == C["samples"] > 1000,
    "no violation under matter DEC": D["horizon_charge"]["violations"] == 0,
    "RN equality reached": abs(D["horizon_charge"]["min_gap"]) < TOL,
    "untrapped exterior forces |Q| <= rho": D["max_abs_horizon_charge"] < 1 + 1e-3,
    "violations without DEC": N["horizon_charge"]["violations"] > 0,
    "total DEC is not enough": T["total_dec_holds"] == T["samples"]
    and T["horizon_charge"]["violations"] == T["samples"] and T["uncharged"]["violations"] == 0,
    "charged matter breaks both charge forms": C["horizon_charge"]["violations"] > 0
    and C["total_charge"]["violations"] > 0,
    "integral form survives charged matter": C["charge_integral"]["violations"] == 0,
    "constraint audit": all(a["J_error"] < 1e-3 and a["mu_error"] < 1e-3
                            and a["min_matter_dec_slack"] > -1e-3 for a in out["audit"].values()),
}
out["checks"] = {k: bool(v) for k, v in checks.items()}
json.dump(out, open("benchmarks/charged_spherical.json", "w"), indent=1)
print(json.dumps(out, indent=1))
if not all(checks.values()):
    raise SystemExit("[FAIL] " + "; ".join(k for k, v in checks.items() if not v))
print("[PASS] no violation under the matter DEC; violations once it is weakened or charge varies")
