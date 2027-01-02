"""8K figure: the spherical Penrose bound with a cosmological constant.

    python3 scripts/figures8k/lambda_mass.py [--preview PATH]

Colour map of B(rho, Lambda) = (rho / 2) (1 - Lambda rho^2 / 3), the lower bound on the mass
M (the limit of m - Lambda rho^3 / 6) proved in PenroseInequality/SphericalLambda.lean
(`penrose_lambda`, sharp for Lambda <= 0 by `exists_sharp`). Spherical symmetry only.
Lengths are in units of an arbitrary fixed length, so Lambda is in units of 1 / length^2.
"""
import argparse
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.colors import LinearSegmentedColormap, PowerNorm
from matplotlib.patches import Rectangle
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BG, INK, INK2, GRID = "#0b0e1a", "#f4f6ff", "#b9c0d8", "#242a40"
CYAN, AMBER = "#22d3ee", "#ffb020"
CMAP = LinearSegmentedColormap.from_list("heat", [
    "#1b1464", "#5b21d6", "#b517c9", "#f72585", "#ff6b35", "#ffb020", "#fff275"], N=4096)
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "font.size": 17, "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "mathtext.cal": "Inter:italic",
    "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
    "text.color": INK, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
    "axes.edgecolor": "#48506e", "axes.linewidth": 1.2, "xtick.major.size": 0,
    "ytick.major.size": 0, "xtick.major.pad": 8, "ytick.major.pad": 8,
    "axes.labelsize": 18, "hatch.linewidth": 1.2})
RMAX, LMAX = 2.5, 1.0


def bound(rho, lam):
    return rho / 2 * (1 - lam * rho**2 / 3)


def check():
    """Closed forms marked in the figure, against a direct search on a grid."""
    r = np.linspace(0, 3, 300001)
    for lam in (.5, 1.):
        b = bound(r, lam)
        assert abs(r[b.argmax()] - lam**-.5) < 2e-5
        assert abs(b.max() - 1 / (3 * lam**.5)) < 1e-9
        assert abs(bound((3 / lam)**.5, lam)) < 1e-12


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--preview", metavar="PATH")
    path = ap.parse_args().preview
    dpi = 120 if path else 480
    path = path or os.path.join(ROOT, "docs", "figures", "lambda_mass.png")
    check()
    halo = [pe.withStroke(linewidth=3, foreground=BG)]

    f = plt.figure(figsize=(16, 9))
    f.text(.04, .94, "A negative cosmological constant raises the price of a horizon",
           size=32, weight="bold", va="center")
    f.text(.04, .875, r"Spherical symmetry, $K\neq 0$ allowed:  $M\;\geq\;(\rho/2)\,"
           r"(1-\Lambda\rho^2/3)$,  with $\rho$ the area radius of the horizon",
           size=20, color=INK2, va="center")

    # ---- colour map
    ax = f.add_axes([.075, .2, .42, .555])
    r = np.linspace(0, RMAX, 1700)
    lam = np.linspace(-LMAX, LMAX, 1300)
    R, Y = np.meshgrid(r, lam)
    B = bound(R, Y)
    top = B.max()
    im = ax.imshow(np.where(B > 0, B, np.nan), origin="lower", aspect="auto", cmap=CMAP,
                   extent=[0, RMAX, -LMAX, LMAX], norm=PowerNorm(.6, 0, top),
                   interpolation="bilinear")
    lz = np.linspace(3 / RMAX**2, LMAX, 400)
    ax.fill_betweenx(lz, np.sqrt(3 / lz), RMAX, facecolor=BG, edgecolor="#4a5478",
                     hatch="//", lw=0)
    ax.plot(np.sqrt(3 / lz), lz, color=INK, lw=3)
    levels = [.25, .5, 1, 1.5, 2, 2.5, 3]
    cs = ax.contour(R, Y, B, levels, colors="white", linewidths=1.5, alpha=.85)
    at = []                                       # label every contour on one slanted line
    for v in levels:
        lam0 = -.10 - .80 * (v - .25) / 2.75
        root = brent(v, lam0)
        at.append((root, lam0))
    for t in ax.clabel(cs, levels, fmt=lambda v: f"{v:g}", fontsize=16, manual=at,
                       inline_spacing=6):
        t.set(color="white", weight="bold", alpha=1, rotation=0)
        t.set_path_effects([pe.withStroke(linewidth=3.5, foreground="#2a0f45")])
    lp = np.linspace(1 / RMAX**2, LMAX, 400)
    ax.plot(1 / np.sqrt(lp), lp, color=AMBER, lw=3.4, ls=(0, (4, 2.5)), path_effects=halo)
    ax.axhline(0, color="white", lw=3)
    ax.text(.06, .03, r"$\Lambda=0$:  $M\geq\rho/2$", size=17, weight="semibold",
            va="bottom", path_effects=halo)
    ax.text(1.0, .8, "largest bound\n" + r"at $\rho=1/\sqrt{\Lambda}$", size=16.5, ha="right",
            va="center", color=AMBER, weight="semibold", path_effects=halo)
    ax.text(2.25, .9, "bound ≤ 0", size=16, ha="center",
            va="center", bbox=dict(fc=BG, ec="none", pad=4))
    ax.set(xlim=(0, RMAX), ylim=(-LMAX, LMAX), yticks=[-1, -.5, 0, .5, 1],
           xlabel=r"horizon area radius  $\rho$")
    ax.set_yticklabels(["−1", "−0.5", "0", "0.5", "1"])
    ax.set_ylabel(r"cosmological constant  $\Lambda$", labelpad=4)
    ax.spines[:].set_visible(False)
    cax = f.add_axes([.27, .785, .225, .022])
    cb = f.colorbar(im, cax=cax, orientation="horizontal", ticks=[0, .5, 1, 2, 3])
    cb.outline.set_visible(False)
    cax.xaxis.set_ticks_position("top")
    cax.tick_params(pad=3, labelsize=15)
    f.text(.075, .796, r"Lower bound on mass $M$", size=17, va="center", weight="semibold")

    # ---- what the theorem says on each side of Lambda = 0
    side = f.add_axes([.501, .2, .042, .555])
    side.set(xlim=(0, 1), ylim=(-LMAX, LMAX))
    side.axis("off")
    side.add_patch(Rectangle((0, -LMAX), 1, LMAX - .012, fc=CYAN, ec="none"))
    side.add_patch(Rectangle((0, .012), 1, LMAX - .012, fc=AMBER, ec="none"))
    kw = dict(rotation=90, ha="center", va="center", color=BG, weight="bold", size=15,
              linespacing=1.25)
    side.text(.5, -.5, "Λ < 0: asymptotically\nhyperbolic, sharp", **kw)
    side.text(.5, .5, "Λ > 0: only if ρ\nstays bounded", **kw)

    # ---- slices
    bx = f.add_axes([.605, .2, .275, .555])
    f.text(.605, .796, r"Slices at fixed $\Lambda$", size=17, va="center", weight="semibold")
    bx.grid(color=GRID, lw=1.1)
    bx.set_axisbelow(True)
    bx.spines[["top", "right"]].set_visible(False)
    for lm, c, name in ((-1, "#22d3ee", "Λ = −1"), (-.5, "#4f8dff", "Λ = −0.5"),
                        (0, "#ffffff", "Λ = 0"), (.5, "#ffb020", "Λ = 0.5"),
                        (1, "#ff4d8d", "Λ = 1")):
        end = RMAX if lm <= 0 else min(RMAX, (3 / lm)**.5)
        x = np.linspace(0, end, 800)
        bx.plot(x, bound(x, lm), color=c, lw=4.2, solid_capstyle="round", zorder=3)
        if lm <= 0:
            bx.text(RMAX + .06, bound(RMAX, lm), f"{name}\nM ≥ {bound(RMAX, lm):.2f}",
                    va="center", size=16.5, weight="semibold", linespacing=1.3)
        else:
            p = lm**-.5
            bx.plot(p, bound(p, lm), "o", ms=11, color=c, mec=BG, mew=2, zorder=4)
    bx.plot([2.46, 2.56], [.06, .36], color=AMBER, lw=1.6, clip_on=False)
    bx.text(RMAX + .06, .47, "Λ = 0.5", va="center", size=16.5, weight="semibold")
    bx.text(1.0, .15, "Λ = 1", size=16, weight="semibold", ha="center", va="center")
    bx.text(.1, 3.35, "At Λ = −1, ρ = 2.5 the\n"
            f"bound is {bound(2.5, -1) / bound(2.5, 0):.1f} times\nthe Λ = 0 bound",
            size=17, va="center", linespacing=1.35)
    bx.set(xlim=(0, RMAX), ylim=(0, 4), xticks=[0, .5, 1, 1.5, 2, 2.5], yticks=range(5),
           xlabel=r"horizon area radius  $\rho$")
    bx.set_ylabel(r"lower bound on  $M$", labelpad=6)

    f.text(.04, .03, "Theorem, checked in Lean (SphericalLambda.lean: penrose_lambda, "
           "exists_sharp), not the general spacetime inequality. Matter obeys the "
           "dominant\nenergy condition; no trapped spheres outside the horizon; M is defined as the "
           "limit of m − Λρ³/6, m the Misner–Sharp mass. Λ in 1/length².", size=14, color=INK2, va="bottom", linespacing=1.35)
    f.savefig(path, dpi=dpi)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB")


def brent(v, lam):
    """The rho with bound(rho, lam) = v, for lam <= 0 (the bound is increasing there)."""
    lo, hi = 0., 10.
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(mid, lam) < v else (lo, mid)
    return lo


if __name__ == "__main__":
    main()
