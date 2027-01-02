"""Random spherical data with a cosmological constant: M >= (rho/2)(1 - Lam rho^2 / 3), and its limits.

Setting. Area radius r >= 1, horizon at r = 1 (rho = 1, which only fixes units), h = dr/ds,
K = (kappa, p/r), and m_Lam = r (1 - h^2 + p^2) / 2 - Lam r^3 / 6. "DEC" means
mu - Lam / (8 pi) >= |J|; "untrapped" means |p| <= h. With E = 4 pi r^2 (mu - Lam / (8 pi)) and
Y = 4 pi r^2 J = r h (kappa - dp/dr), the first law is dm_Lam/dr = E - Y p / h.

1. jets: random pointwise values (r, h, h_s, p, p_s, kappa, Lam), s = proper distance. mu, J and
   dm_Lam/ds are computed from their definitions, not from the first law. DEC and untrapped must give
   dm_Lam/ds >= 0; dropping untrapped, or using the plain mu >= |J| when Lam > 0, must break it.
2. profiles, J and p nonzero unless stated. Here m_Lam is integrated from a chosen matter profile, so
   its monotonicity is built in and what is tested is the inequality, the signs and the code:
     neg_dec     Lam < 0, DEC: the bound must hold; a third are vacuum (equality).
     neg_no_dec  Lam < 0, matter of either sign: violations must appear.
     pos_dec     0 < Lam, DEC, cut off at the cosmological horizon r_c: m_Lam(r) >= bound for r <= r_c,
                 and the consequence 1 + r_c + r_c^2 <= 3 / Lam.
     pos_weak    Lam > 0, J = 0 and only mu >= 0: the bound must fail.
     pos_beyond  Lam > 0, explicit slices with r -> oo that cross r_c. DEC holds everywhere, yet null
                 matter with J > 0 past r_c, where p > h (every sphere expands), lowers m_Lam, so its
                 limit at infinity violates the bound. (J = T(n, d/ds) here: J > 0 moves inwards.)
   Every pos_dec sample must stop at a finite r_c: f = h^2 - p^2 = 1 - 2 m_Lam / r - Lam r^2 / 3 has to
   turn negative, so for Lam > 0 no untrapped DEC slice reaches r = oo.
3. audit: for each family mu, J and m_Lam are rebuilt from (h, p, kappa) by finite differences.

M is the limit of m_Lam, by definition. For Lam < 0 it is exact here because the data are continued as
vacuum past the last grid point.

What this does not prove: nothing is proved here. It samples spherical data only; the bound is a
one-line integration (Lean: PenroseInequality/SphericalLambda.lean). Nothing is said about
nonspherical data with Lam != 0. Exit status is nonzero if a check fails.
"""
import json
import numpy as np

rng = np.random.default_rng(41)
TOL = 1e-9
bound = lambda lam: .5 - lam / 6                 # (rho/2)(1 - Lam rho^2 / 3) at rho = 1


def jets(n=1_000_000):
    """Pointwise test of the sign of dm_Lam/ds, straight from the definitions."""
    r = np.exp(rng.normal(0, 1, n))
    h, p = np.abs(rng.normal(0, 1, n)), rng.normal(0, 1, n)
    hs, ps, k = rng.normal(0, 1, (3, n)) / r
    lam = rng.normal(0, 1, n) / r**2
    R = 2 / r**2 * (1 - h**2 - 2 * r * hs)
    mu16 = R + (k + 2 * p / r)**2 - k**2 - 2 * (p / r)**2                # 16 pi mu
    J8 = 2 * h / r * (k - p / r) - 2 * (ps * r - p * h) / r**2           # 8 pi J
    dm = h / 2 * (1 - h**2 + p**2) + r * (p * ps - h * hs) - lam * r**2 * h / 2
    dec, weak = mu16 / 2 - lam >= np.abs(J8), mu16 / 2 >= np.abs(J8)     # both times 8 pi
    unt, bad = np.abs(p) <= h, dm < -1e-9 * (1 + r)
    count = lambda c: dict(jets=int(c.sum()), decreasing=int((c & bad).sum()))
    return dict(dec_untrapped=count(dec & unt), dec_untrapped_neg_lam=count(dec & unt & (lam < 0)),
                dec_untrapped_pos_lam=count(dec & unt & (lam > 0)), dec_trapped=count(dec & ~unt),
                weak_dec_untrapped_pos_lam=count(weak & unt & (lam > 0)),
                no_dec_untrapped=count(~dec & unt))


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


def outer_root(m, lam):
    """Largest root of 1 - 2 m / r - lam r^2 / 3, for 0 < lam and 3 m sqrt(lam) <= 1."""
    return 2 / np.sqrt(lam) * np.cos(np.arccos(np.clip(-3 * m * np.sqrt(lam), -1, 1)) / 3)


def sample(kind, n, N=800, R=1e4):
    """Draw n data sets. `in_` marks grid points inside the untrapped region starting at r = 1."""
    r = np.concatenate([[1.], 1 + np.geomspace(1e-4, R, N)])
    x = np.log(r)
    if kind == "pos_beyond":
        return r, beyond(r, n)
    neg = kind.startswith("neg")
    lam = -10**rng.uniform(-3, 2, (n, 1)) if neg else 1.3 * rng.uniform(0, 1, (n, 1))**2 + 1e-3
    P, dP = bumps(x, n, .4)
    p, dp = P / r, (dP - P) / r**2
    size = 10**rng.uniform(-3, -.3, (n, 1)) * (1 + np.abs(lam))
    matter = size * bumps(x, n, 1.)[0] / r**2                            # dm_Lam/dr
    theta, s = rng.choice([0, .5, 1], (n, 1)), rng.choice([-1, 1], (n, 1))
    if kind.endswith("_dec") and kind != "neg_no_dec":
        matter = np.abs(matter) * rng.choice([0, 1, 1], (n, 1))
    if kind == "pos_weak":                                               # 0 < 8 pi mu < Lam
        matter, theta = -rng.uniform(.01, .99, (n, 1)) * lam * r**2 / 2, 0 * theta
    m = bound(lam) + cumtrapz(matter, r)
    f = 1 - 2 * m / r - lam * r**2 / 3                                   # h^2 - p^2
    f[:, 0] = 0
    in_ = np.cumsum(f[:, 1:] <= 0, axis=1) == 0
    in_ = np.concatenate([in_[:, :1], in_], axis=1)
    ok = in_.all(axis=1) if neg else in_[:, 2]
    h = np.sqrt(np.maximum(f, 0) + p**2)
    v = np.divide(p, h, out=np.zeros_like(p), where=h > 0)
    Y = s * theta * np.abs(matter) / np.maximum(1 - s * v, .05)          # theta = 1 saturates
    kappa = dp + np.divide(Y, r * h, out=np.zeros_like(p), where=h > 0)
    d = dict(lam=lam, p=p, h=h, kappa=kappa, Y=Y, E=matter + Y * v, m=m, in_=in_)
    return r, {k: a[ok] for k, a in d.items()}


def beyond(r, n):
    """Kottler slices p = H r - c / r^2, Lam = 3 H^2, c = 1 + H: p = -h at r = 1 and p > h past r_c,
    where ingoing null matter (J = mu - Lam / 8 pi) is switched on."""
    H = rng.uniform(.05, .45, (n, 1))
    lam, c = 3 * H**2, 1 + H
    rc = outer_root(bound(lam), lam)
    t = np.clip((r / rc - 1.2) / 1.8, 0, 1)
    drop = rng.uniform(.01, 1, (n, 1)) * bound(lam)
    m = bound(lam) - drop * t**3 * (10 - 15 * t + 6 * t**2)
    dm = -drop * 30 * t**2 * (1 - t)**2 / (1.8 * rc)
    p, dp = H * r - c / r**2, H + 2 * c / r**3
    h = np.sqrt(1 - 2 * m / r - lam * r**2 / 3 + p**2)
    Y = np.divide(dm, 1 - p / h, out=np.zeros_like(p), where=dm < 0)
    trapped = ((p > h) | (r < rc * (1 + 1e-9))).all(axis=1)
    return dict(lam=lam, p=p, h=h, kappa=dp + Y / (r * h), Y=Y, E=Y, m=m, in_=r <= rc,
                trapped=trapped)


def audit(kind, n=60, N=20000):
    """Finite-difference E and Y from (h, p, kappa). Errors are relative to 1 + |Lam| r^2."""
    r, d = sample(kind, n, N, R=100. if kind == "pos_beyond" else 20.)
    h, p, k, lam = d["h"], d["p"], d["kappa"], d["lam"]
    grad = lambda f: np.gradient(f, r, axis=1)
    Y = r * h * (k - grad(p))
    E = (1 - h**2) / 2 - r * grad(h**2) / 2 + r * k * p + p**2 / 2 - lam * r**2 / 2
    m = r * (1 - h**2 + p**2) / 2 - lam * r**3 / 6
    use = np.ones_like(h, bool) if kind == "pos_beyond" else d["in_"].copy()
    use[:, :-3] &= use[:, 3:]                                            # stay off the cut at r_c
    use[:, :2] = use[:, -3:] = False
    w = 1 + np.abs(lam) * r**2
    worst = lambda a: float((a / w)[use].max())
    dm = np.diff(m, axis=1)[use[:, 1:] & use[:, :-1]]
    return dict(data=len(h), max_abs_J=worst(np.abs(Y)), J_error=worst(np.abs(Y - d["Y"])),
                mu_error=worst(np.abs(E - d["E"])), m_error=worst(np.abs(m - d["m"])),
                min_dec_slack=-worst(np.abs(Y) - E), min_mass_step=float(dm.min()))


out, KINDS = dict(jets=jets()), ("neg_dec", "neg_no_dec", "pos_dec", "pos_weak", "pos_beyond")
for kind in KINDS:
    parts = [sample(kind, 500)[1] for _ in range(8)]
    cat = lambda fn: np.concatenate([fn(d) for d in parts])
    last = lambda d: np.take_along_axis(d["m"], d["in_"].sum(axis=1)[:, None] - 1, axis=1)[:, 0]
    lam, b = cat(lambda d: d["lam"][:, 0]), cat(lambda d: bound(d["lam"][:, 0]))
    seen = lambda d: d["in_"] | (kind == "pos_beyond")                   # where DEC is required
    row = dict(samples=len(lam), min_lam=float(lam.min()), max_lam=float(lam.max()),
               with_momentum=int(cat(lambda d: np.abs(d["Y"] * seen(d)).max(axis=1) > 1e-6).sum()),
               dec_holds=int(cat(lambda d: ((d["E"] >= np.abs(d["Y"]) - TOL) | ~seen(d)).all(1)).sum()),
               end_inside_grid=int(cat(lambda d: ~d["in_"].all(axis=1)).sum()))
    gaps = dict(mass_at_untrapped_end=cat(last) - b)
    if kind == "pos_dec":                        # vacuum from the last good point to the horizon
        rc = outer_root(cat(last), lam)
        gaps["horizon_pair"] = 3 / lam - (1 + rc + rc**2)
        row["max_r_c"] = float(rc.max())
    if kind == "pos_beyond":
        gaps["mass_at_infinity"] = cat(lambda d: d["m"][:, -1]) - b
        row["trapped_past_r_c"] = int(cat(lambda d: d["trapped"]).sum())
    row.update({k: dict(min_gap=float(g.min()), violations=int((g < -TOL).sum()))
                for k, g in gaps.items()})
    out[kind] = row
out["audit"] = {k: audit(k) for k in KINDS}

A, N, P, W, B = (out[k] for k in KINDS)
jet, end = out["jets"], "mass_at_untrapped_end"
checks = {
    "jets: DEC and untrapped give monotone mass": jet["dec_untrapped"]["decreasing"] == 0
    and min(jet["dec_untrapped_" + k]["jets"] for k in ("neg_lam", "pos_lam")) > 1000,
    "jets: each dropped hypothesis breaks it": all(jet[k]["decreasing"] > 0 for k in (
        "dec_trapped", "weak_dec_untrapped_pos_lam", "no_dec_untrapped")),
    "DEC holds as built": all(d["dec_holds"] == d["samples"] > 1000 for d in (A, P, B)),
    "J is nonzero in the DEC families": min(d["with_momentum"] for d in (A, P, B)) > 1000,
    "Lam < 0: no violation under DEC": A[end]["violations"] == 0,
    "Lam < 0: equality reached": abs(A[end]["min_gap"]) < TOL,
    "Lam < 0: violations without DEC": N[end]["violations"] > 0,
    "Lam > 0: no violation up to r_c": P[end]["violations"] == P["horizon_pair"]["violations"] == 0,
    "Lam > 0: every slice stops at r_c": P["end_inside_grid"] == P["samples"],
    "Lam > 0: untrapped forces Lam rho^2 <= 1": P["max_lam"] < 1 + 1e-3,
    "Lam > 0: mu >= |J| alone is not enough": W[end]["violations"] == W["samples"] > 1000,
    "Lam > 0: bound holds at r_c but fails at infinity": B[end]["violations"] == 0
    and B["mass_at_infinity"]["violations"] == B["trapped_past_r_c"] == B["samples"],
    "constraint audit": all(a["data"] > 10 and max(a["J_error"], a["mu_error"]) < 1e-3
                            and a["m_error"] < 1e-9 for a in out["audit"].values()),
    "audit: DEC and mass steps": all(out["audit"][k]["min_dec_slack"] > -1e-3 for k in (
        "neg_dec", "pos_dec", "pos_beyond")) and all(
        out["audit"][k]["min_mass_step"] > -TOL for k in ("neg_dec", "pos_dec")),
}
out["checks"] = {k: bool(v) for k, v in checks.items()}
json.dump(out, open("benchmarks/lambda_spherical.json", "w"), indent=1)
print(json.dumps(out, indent=1))
if not all(checks.values()):
    raise SystemExit("[FAIL] " + "; ".join(k for k, v in checks.items() if not v))
print("[PASS] the bound holds under its hypotheses; for Lam > 0 only up to the cosmological horizon")
