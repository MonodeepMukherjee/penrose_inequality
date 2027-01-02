"""Jacobian targeting for the two-unequal-holes ellipsoid bound (numbers behind TwoUnequal.lean).

The certified family is the ellipsoid with half-axes A = 1 + 0.7 v and B = 1 - 0.37 v, where
v = q (1 - q) d^2, in units S = M/2 = 1, for mass share q and separation d. The defect

    F(q, d) = (area - 1) / v^2

is what the certificate must keep below a constant. This script

  1. evaluates F on a grid in (q, d), using the area formula of scripts/two_unequal_holes.py;
  2. computes the gradient of F, and the Jacobian of the raw map (q, d) -> (area - 1, v);
  3. refines the worst point with a bounded quasi-Newton search;
  4. writes benchmarks/jacobian_targets.json and docs/figures/jacobian_targets.png.

Reading the Jacobian as a target: a large |grad F| marks where a small change in mass share or
separation moves the bound most, so the lemma there needs the most slack. A large condition number
kappa of the raw map means the bound responds to one direction only; the top right-singular vector
at the worst point names the parameter combination that a split lemma should isolate.
These are numerical guides for the Lean work. They prove nothing.

    python3 scripts/jacobian_targets.py [--out DIR] [--dpi 480] [--n 81]
"""
import argparse
import json
import os

import numpy as np
from scipy.optimize import minimize
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, LogNorm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BG, INK, INK2, GRID, AXIS = "#191919", "#efefef", "#b4b4b4", "#303030", "#474747"
ORANGE, AQUA = "#e76624", "#00a888"
RAMP = ["#191919", "#0e3d7e", "#1757ac", "#2370cd", "#519ced", "#9dc8f7", "#cce3fd"]
SEQ = LinearSegmentedColormap.from_list("seq", RAMP, N=4096)
Q_RANGE, D_RANGE = (1/3, 2/3), (0.1, 1.22)          # the range scanned in two_unequal_holes.py
KAPPA_CAP = 1e6   # dv/dq = (1 - 2q) d^2 vanishes on q = 1/2, so kappa diverges there
X, W = np.polynomial.legendre.leggauss(200)


def area(A, B, q, d, shift=0.):
    """Area over 16 pi M^2 of the ellipsoid (same formula as scripts/two_unequal_holes.py)."""
    if min(A, B) <= 0 or A - abs(shift) <= max(q, 1 - q) * d:
        return 9.
    s2, z = 1 - X * X, shift + A * X
    psi = (1 + q / np.sqrt(B*B*s2 + (z - (1-q)*d)**2)
           + (1-q) / np.sqrt(B*B*s2 + (z + q*d)**2))
    return (W * psi**4 * B * np.sqrt(A*A*s2 + B*B*X*X)).sum() / 32


def v_of(q, d):
    return q * (1 - q) * d * d


def raw(q, d):
    """The raw map (q, d) -> (area - 1, v) for the certified ellipsoid family."""
    v = v_of(q, d)
    return np.array([area(1 + .7*v, 1 - .37*v, q, d) - 1, v])


def defect(q, d):
    """F(q, d) = (area - 1) / v^2, the normalised quantity the certificate bounds."""
    return raw(q, d)[0] / v_of(q, d)**2


def jac(fun, q, d, h=1e-6):
    """Central-difference Jacobian of fun: R^2 -> R^m at (q, d), shape (m, 2)."""
    cols = []
    for dq, dd in ((h, 0.), (0., h)):
        plus = np.atleast_1d(fun(q + dq, d + dd))
        minus = np.atleast_1d(fun(q - dq, d - dd))
        cols.append((plus - minus) / (2*h))
    return np.stack(cols, axis=1)


def scan(n):
    qs, ds = np.linspace(*Q_RANGE, n), np.linspace(*D_RANGE, n)
    F, gF, kappa = np.empty((n, n)), np.empty((n, n, 2)), np.empty((n, n))
    for i, q in enumerate(qs):
        for j, d in enumerate(ds):
            F[i, j] = defect(q, d)
            gF[i, j] = jac(defect, q, d)[0]
            s = np.linalg.svd(jac(raw, q, d), compute_uv=False)
            kappa[i, j] = min(s[0] / max(s[1], 1e-300), KAPPA_CAP)
    return qs, ds, F, gF, kappa


def refine(q0, d0):
    """Bounded quasi-Newton search for the worst point, started from the best grid point."""
    res = minimize(lambda p: -defect(p[0], p[1]), x0=[q0, d0], bounds=[Q_RANGE, D_RANGE],
                   method="L-BFGS-B", options={"ftol": 1e-15, "gtol": 1e-11})
    q, d = res.x
    on_bound = bool(min(abs(q - Q_RANGE[0]), abs(q - Q_RANGE[1]),
                        abs(d - D_RANGE[0]), abs(d - D_RANGE[1])) < 1e-6)
    grad = jac(defect, q, d)[0]
    U, s, Vt = np.linalg.svd(jac(raw, q, d))
    return dict(q=q, d=d, F=defect(q, d), on_boundary=on_bound,
                grad_F=grad.tolist(), grad_norm=float(np.linalg.norm(grad)),
                raw_singular_values=s.tolist(),
                kappa=float(min(s[0] / max(s[1], 1e-300), KAPPA_CAP)),
                sharpest_direction_dq_dd=Vt[0].tolist(), v=float(v_of(q, d)))


def plot(out, dpi, qs, ds, F, gF, kappa, worst):
    W_IN, H_IN = 16, 9
    f = plt.figure(figsize=(W_IN, H_IN), facecolor=BG)
    plt.rcParams.update({"font.family": ["DejaVu Sans"], "text.color": INK,
                         "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
                         "axes.edgecolor": AXIS, "axes.facecolor": BG,
                         "figure.facecolor": BG, "savefig.facecolor": BG})
    f.text(.04, .945, "Jacobian targets for the two-unequal-hole bound", size=27,
           weight="bold", va="center")
    f.text(.04, .905, "Defect F = (area - 1)/v^2 on the certified ellipsoid family; "
           "its gradient and conditioning show where the next lemma must be sharp",
           size=15, color=INK2, va="center")
    f.text(.04, .022, "Numerical guide only. Units S = M/2 = 1, v = q(1-q)d^2. "
           "Grid of %dx%d points; worst point refined by L-BFGS-B. The proof depends on none "
           "of this." % (len(qs), len(ds)), size=13, color=INK2, va="bottom")
    ext = [Q_RANGE[0], Q_RANGE[1], D_RANGE[0], D_RANGE[1]]

    ax = f.add_axes([.06, .12, .50, .66])
    im = ax.imshow(F.T, origin="lower", extent=ext, aspect="auto", cmap=SEQ)
    QQ, DD = np.meshgrid(qs, ds, indexing="ij")
    ax.contour(QQ, DD, F, levels=12, colors=INK2, linewidths=.8, alpha=.6)
    step = max(1, len(qs) // 14)
    g = gF[::step, ::step]
    mag = np.linalg.norm(g, axis=2, keepdims=True) + 1e-30
    gu = g / mag
    ax.quiver(QQ[::step, ::step], DD[::step, ::step], gu[..., 0] * .016, gu[..., 1] * .06,
              color=AQUA, angles="xy", scale_units="xy", scale=1, width=.0026, pivot="mid")
    ax.plot(worst["q"], worst["d"], "o", ms=16, mfc=ORANGE, mec=INK, mew=1.5, zorder=5)
    ax.annotate(f"worst F = {worst['F']:.4f}", (worst["q"], worst["d"]),
                xytext=(34, -58), textcoords="offset points", color=INK, size=15)
    ax.set_xlabel("mass share q")
    ax.set_ylabel("separation d  (units of S)")
    ax.set_title("A   F(q, d) with grad F (aqua arrows, uphill)", loc="left", color=INK,
                 size=17, pad=14)
    cb = f.colorbar(im, ax=ax, fraction=.046, pad=.02)
    cb.set_label("F = (area - 1)/v^2", color=INK2)
    cb.ax.tick_params(colors=INK2)

    ax2 = f.add_axes([.64, .52, .32, .33])
    im2 = ax2.imshow(kappa.T, origin="lower", extent=ext, aspect="auto", cmap=SEQ,
                     norm=LogNorm(vmin=1.0, vmax=KAPPA_CAP))
    ax2.axvline(.5, color=AQUA, lw=1.6, ls=(0, (3, 3)))
    ax2.text(.502, D_RANGE[0] + .04, "q = 1/2: dv/dq = 0", color=AQUA, size=13)
    ax2.set_xlabel("mass share q")
    ax2.set_ylabel("separation d")
    ax2.set_title("B   kappa of the raw map (area - 1, v)", loc="left", color=INK, size=17,
                  pad=14)
    cb2 = f.colorbar(im2, ax=ax2, fraction=.046, pad=.02)
    cb2.set_label("condition number (capped at 1e6)", color=INK2)
    cb2.ax.tick_params(colors=INK2)

    ax3 = f.add_axes([.64, .10, .32, .28])
    env = F.max(axis=0)
    ax3.plot(ds, env, color=ORANGE, lw=3, label="max over q")
    ax3.plot(ds, F[len(qs)//2], color=INK, lw=2.2, ls=(0, (6, 4)), label="q = 1/2")
    ax3.set_xlabel("separation d")
    ax3.set_ylabel("F")
    ax3.set_title("C   worst case by separation", loc="left", color=INK, size=17, pad=14)
    ax3.legend(frameon=False, labelcolor=INK2, fontsize=13)

    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, "jacobian_targets.png")
    f.savefig(path, dpi=dpi)
    plt.close(f)
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, "docs", "figures"))
    ap.add_argument("--dpi", type=int, default=480)
    ap.add_argument("--n", type=int, default=81)
    a = ap.parse_args()

    qs, ds, F, gF, kappa = scan(a.n)
    i, j = np.unravel_index(np.argmax(F), F.shape)
    worst = refine(qs[i], ds[j])
    gmax = np.unravel_index(np.argmax(np.linalg.norm(gF, axis=2)), F.shape)
    k_top = np.argsort(kappa.ravel())[::-1][:3]
    top_k = [dict(q=float(qs[t // a.n]), d=float(ds[t % a.n]),
                  kappa=float(kappa.ravel()[t])) for t in k_top]
    data = dict(
        description="Jacobian study of the two-unequal-hole ellipsoid defect F = (area-1)/v^2",
        family="A = 1 + 0.7 v, B = 1 - 0.37 v, v = q(1-q)d^2, units S = M/2 = 1",
        grid=dict(n=a.n, q_range=Q_RANGE, d_range=D_RANGE),
        grid_max=dict(q=float(qs[i]), d=float(ds[j]), F=float(F[i, j])),
        steepest_grid_point=dict(q=float(qs[gmax[0]]), d=float(ds[gmax[1]]),
                                 grad_F=gF[gmax].tolist()),
        refined_worst=worst,
        most_ill_conditioned=top_k,
        targets=[
            "Split the lemma along the sharpest direction at the refined worst point "
            "(raw_singular_values, sharpest_direction_dq_dd).",
            "Give the steepest grid point the largest margin: it moves F most per unit change.",
            "If on_boundary is true, the worst case sits on the edge of the scanned box and the "
            "box itself needs a separate lemma.",
        ],
    )
    os.makedirs(os.path.join(ROOT, "benchmarks"), exist_ok=True)
    with open(os.path.join(ROOT, "benchmarks", "jacobian_targets.json"), "w",
              encoding="utf-8") as fh:
        json.dump(data, fh, indent=2)
    path = plot(a.out, a.dpi, qs, ds, F, gF, kappa, worst)
    print(json.dumps({"refined_worst": worst, "grid_max": data["grid_max"]}, indent=2))
    print("figure:", path)


if __name__ == "__main__":
    main()
