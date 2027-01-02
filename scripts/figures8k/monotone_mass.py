"""8K figure: the Misner-Sharp mass rises from rho_a/2 to M in random spherical data, K != 0.

    OMP_NUM_THREADS=1 python3 scripts/figures8k/monotone_mass.py [preview.png]

Notation of PenroseInequality/Spherical.lean, area radius r as coordinate, horizon at r = 1:
h^2 = 1 - 2m/r + p^2. Random p(r) and m'(r) >= 0 fix the metric; a random share of the
largest allowed flux fixes J, hence the radial eigenvalue kappa of K. Then mu and J are
recomputed from (h, p, kappa) with the constraint equations, and DEC (|J| <= mu), no trapped
sphere (|p| <= h) and the first law m' = 4 pi r^2 (mu - J p / h) are checked on the grid.
The violating set is built by hand: mu and J are given and the first law is integrated.
With an argument: 1920 x 1080 preview written there.
"""
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2, GRID = "#0b0e1a", "#f4f6ff", "#b9c1dc", "#222943"
COLS = ["#22d3ee", "#a3e635", "#fbbf24", "#a78bfa", "#34d399", "#f9a8d4"]
RED, EQ = "#ff3b4e", "#ffffff"
NFAINT, XMAX = 300, 100
t = np.linspace(0, np.log(1000), 6001)           # t = log r
r = np.exp(t)
rng = np.random.default_rng(60)


def bump(c, w):
    """Gaussian in log r, and its r-derivative."""
    g = np.exp(-((t - c) / w)**2)
    return g, -2 * (t - c) / w**2 * g / r


def cumint(f):
    """Integral of f dr from r = 1 (trapezoid rule in log r)."""
    g = f * r
    return np.concatenate([[0], np.cumsum(.5 * (g[1:] + g[:-1]) * np.diff(t))])


def geometry(m, dm, p, dp, J):
    """mu, J, p/h from the constraint equations; kappa is solved from the given J."""
    h = np.sqrt(1 - 2 * m / r + p**2)
    hs = -dm / r + m / r**2 + p * dp              # h' = d h / ds = h dh/dr
    k = p / r
    kappa = k + r * 4 * np.pi * J / h + r * (dp / r - p / r**2)
    R = 2 / r**2 * (1 - h**2 - 2 * r * hs)
    mu = (R + (kappa + 2 * k)**2 - (kappa**2 + 2 * k**2)) / (16 * np.pi)
    J2 = (2 * h / r * (kappa - k) - 2 * (h * dp * r - p * h) / r**2) / (8 * np.pi)
    law = 4 * np.pi * r**2 * (mu - J2 * p / h)
    assert np.abs(law - dm).max() < 1e-9 and np.abs(J2 - J).max() < 1e-9
    return dict(m=m, mu=mu, J=J2, ph=p / h, M=m[-1], kappa=kappa)


def random_set():
    p, dp = 0 * r, 0 * r
    for i in range(3):
        g, dg = bump(0 if i == 0 else rng.uniform(0, 2.5), rng.uniform(.3, 1))
        a = rng.normal() * .6
        p, dp = p + a * g, dp + a * dg
    dm = 0 * r
    for _ in range(rng.integers(1, 4)):
        g, _ = bump(rng.uniform(.2, 2.8), rng.uniform(.12, .5))
        dm = dm + rng.exponential(.35) * g / r
    m = .5 + cumint(dm)
    h2 = 1 - 2 * m / r + p**2
    if abs(p[0]) < .05 or np.any(2 * m[1:] > r[1:]):    # K = 0 at horizon, or trapped
        return None
    s = np.clip(sum(rng.normal() * bump(rng.uniform(0, 3), .5)[0] for _ in range(4)), -1, 1)
    J = s * dm / (4 * np.pi * r**2) / (1 + np.abs(p) / np.sqrt(h2))
    return geometry(m, dm, p, dp, J)


def violating_set():
    """mu > 0 everywhere, but |J| > mu in a shell, so that J p / h > mu there."""
    p, dp = .55 * bump(.9, 1.1)[0], .55 * bump(.9, 1.1)[1]
    early, shell = bump(.35, .16)[0], bump(1.25, .32)[0]
    f = 1e-4 * bump(1, 1.2)[0]
    mu4 = .22 * early / r + .10 * shell + f       # 4 pi r^2 mu
    J4 = .05 * early / r + .45 * shell            # 4 pi r^2 J
    rhs = lambda i, m: mu4[i] - J4[i] * p[i] / np.sqrt(1 - 2 * m / r[i] + p[i]**2)
    m = np.full_like(r, .5)
    for i in range(len(r) - 1):                   # Heun
        d = r[i + 1] - r[i]
        k1 = rhs(i, m[i])
        m[i + 1] = m[i] + d / 2 * (k1 + rhs(i + 1, m[i] + d * k1))
    dm = mu4 - J4 * p / np.sqrt(1 - 2 * m / r + p**2)
    assert np.all(2 * m[1:] <= r[1:]) and mu4.min() > 0
    return geometry(m, dm, p, dp, J4 / (4 * np.pi * r**2))


good, tried = [], 0
while len(good) < NFAINT:
    tried += 1
    d = random_set()
    if d:
        good.append(d)
for d in good:                                    # hypotheses and conclusion, on the grid
    assert np.all(d["mu"] - np.abs(d["J"]) > -1e-12) and np.abs(d["ph"]).max() < 1 + 1e-9
    assert np.diff(d["m"]).min() > -1e-13 and d["M"] >= .5
bad = violating_set()
fail = bad["mu"] < np.abs(bad["J"])
lo, hi = r[fail][0], r[fail][-1]
assert fail.sum() == np.ptp(np.flatnonzero(fail)) + 1 and bad["M"] < .5
Ms = np.array([2 * d["M"] for d in good])
pick = []                                         # six sets with well separated final masses
for y in (1.25, 1.65, 2.05, 2.5, 2.95, 3.7):
    near = [i for i in np.argsort(np.abs(Ms - y))[:6] if i not in pick]
    pick.append(max(near, key=lambda i: np.ptp(good[i]["ph"])))
print(f"tried {tried}, kept {len(good)}, M/(rho_a/2) in [{Ms.min():.3f}, {Ms.max():.3f}]")
print("shown:", Ms[pick].round(3), " violating:", round(2 * bad["M"], 4),
      f"DEC fails for r in [{lo:.2f}, {hi:.2f}], A/16piM^2 = {1 / (2 * bad['M'])**2:.3f}")

plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
    "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#3a4468", "axes.grid": True, "grid.color": GRID, "axes.axisbelow": True,
    "axes.spines.top": False, "axes.spines.right": False, "xtick.major.size": 0,
    "ytick.major.size": 0, "xtick.minor.size": 0, "font.size": 14,
    "lines.solid_capstyle": "round"})
HALO = [pe.withStroke(linewidth=5, foreground=BG)]
fig = plt.figure(figsize=(16, 9))
fig.text(.04, .945, "Mass never falls outwards, unless energy outruns light", size=31,
         weight="bold", va="center")
fig.text(.04, .889, "Spherical data with K ≠ 0: the Misner–Sharp mass climbs from the horizon "
         "value ρₐ/2 to the ADM mass M, so M ≥ √(A/16π).", size=17, color=INK2, va="center")
ax = fig.add_axes([.065, .42, .775, .425])
b1 = fig.add_axes([.065, .145, .40, .17])
b2 = fig.add_axes([.55, .145, .40, .17])


def glow(a, y, c, lw, z):
    for w, al in ((5, .07), (3, .12)):
        a.plot(r, y, color=c, lw=lw * w, alpha=al, zorder=z)
    a.plot(r, y, color=c, lw=lw, zorder=z + .1)


for a in (ax, b1, b2):
    a.set_xscale("log")
    a.set_xlim(1, XMAX)
    a.set_xticks([1, 2, 5, 10, 20, 50, 100], ["1", "2", "5", "10", "20", "50", "100"])
    a.minorticks_off()
    a.axvspan(lo, hi, color=RED, alpha=.10, lw=0, zorder=0)
TOP = 4.7
ax.set_ylim(0, TOP)
ax.axhspan(0, 1, color=RED, alpha=.07, lw=0, zorder=0)
s = np.linspace(1, TOP, 200)
ax.fill_between(s, s, TOP, color="#3b2a78", alpha=.55, lw=0, zorder=0)
ax.plot(s, s, color="#8b7bd8", lw=1.6, zorder=1)
for d in good:
    ax.plot(r, 2 * d["m"], color="#7f9cff", lw=.8, alpha=.22, zorder=1)
ax.axhline(1, color=EQ, lw=2, ls=(0, (6, 4)), zorder=3)
for i, c in zip(pick, COLS):
    d = good[i]
    glow(ax, 2 * d["m"], c, 3, 4)
    ax.plot(XMAX, 2 * d["M"], "o", ms=11, color=c, mec=BG, mew=1.5, clip_on=False, zorder=9)
    ax.annotate(f"M = {2 * d['M']:.2f}", (XMAX, 2 * d["M"]), (16, 0), size=17, weight="bold",
                textcoords="offset points", va="center")
    b1.plot(r, 4 * np.pi * r**2 * (d["mu"] - np.abs(d["J"])), color=c, lw=2.2)
    b2.plot(r, d["ph"], color=c, lw=2.2)
yb = 2 * bad["m"]
glow(ax, yb, RED, 4, 6)
ax.plot(XMAX, yb[-1], "X", ms=14, color=RED, mec=BG, mew=1.5, clip_on=False, zorder=9)
ax.annotate(f"M = {yb[-1]:.2f}", (XMAX, yb[-1]), (16, 0), size=17, weight="bold",
            textcoords="offset points", va="center")
ax.text(1.03, 4.3, "TRAPPED  (m > ρ/2)", size=14, color="#d6ccff", weight="bold", va="center")
ax.text(hi * .97, 4.3, "DEC fails here,\nfor the red set only", size=14, ha="right",
        va="center", color="#ffb3ba", weight="bold", path_effects=HALO, zorder=12)
ax.text(98, .3, "dashed: horizon value ρₐ/2  (equality: Schwarzschild)", size=14, ha="right",
        va="center", path_effects=HALO, zorder=12)
ax.text(1.05, .3, "FORBIDDEN under DEC:  M < √(A/16π)", size=14, color="#ffb3ba",
        weight="bold", va="center", zorder=12)
ax.set_ylabel("Misner–Sharp mass  m / (ρₐ/2)", size=15, labelpad=10)
ax.set_xlabel("area radius  ρ / ρₐ   (log scale; horizon at the left edge)", size=14, labelpad=5)
b1.plot(r, 4 * np.pi * r**2 * (bad["mu"] - np.abs(bad["J"])), color=RED, lw=3.2)
b2.plot(r, bad["ph"], color=RED, lw=3.2)
for a in (b1, b2):
    a.axhline(0, color=EQ, lw=1.3, alpha=.8, zorder=1)
    a.set_xlabel("ρ / ρₐ", size=13, labelpad=1)
b1.set_title("Energy condition:  4πρ² (μ − |J|)  must be ≥ 0", size=15, loc="left",
             weight="bold", pad=9)
b2.set_title("K ≠ 0:  p/h  starts at ±1 on the horizon, stays in [−1, 1]", size=15, loc="left",
             weight="bold", pad=9)
b2.set_ylim(-1.08, 1.08)
b2.set_yticks([-1, 0, 1], ["−1", "0", "1"])
b1.text(hi * 1.1, -.25, "|J| > μ, although μ > 0", size=14, color="#ffb3ba", weight="bold",
        va="center", path_effects=HALO)
fig.text(.04, .02, f"THEOREM (Lean, Spherical.lean): monotone m and M ≥ √(A/16π) under DEC, "
         f"horizon boundary, no trapped sphere outside, decay of K.   NUMERICS: {NFAINT} random\n"
         "sets satisfying these (thin blue), 6 of them highlighted for spread; the red set is "
         f"built by hand.  M in units of ρₐ/2.  p = ρ × tangential K, h = dρ/ds.",
         size=12.5, color=INK2, va="bottom", linespacing=1.35)

path = sys.argv[1] if len(sys.argv) > 1 else \
    os.path.join(ROOT, "docs", "figures", "monotone_mass.png")
fig.savefig(path, dpi=120 if len(sys.argv) > 1 else 480)
Image.MAX_IMAGE_PIXELS = None
im = Image.open(path).convert("RGB")
im.save(path, optimize=True)
print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")
