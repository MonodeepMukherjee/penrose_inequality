"""The two figures of kerr_schwarzschild_sweep.py, 3840 x 2160. Run that script, not this one.

    python3 scripts/kerr_schwarzschild_figures.py     redraw from the stored numbers
"""
import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D
from matplotlib.patches import Circle, Patch

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import kerr_schwarzschild_sweep as sweep

BG, INK, INK2, GRID, AXIS = "#191919", "#efefef", "#b4b4b4", "#303030", "#5a5a5a"
BLUE, ORANGE, AQUA = "#338ced", "#e76624", "#00a888"
SEQ = LinearSegmentedColormap.from_list("blue", ["#0e3d7e", "#1b64be", "#338ced", "#84b9f3",
                                                 "#cce3fd"])
OUT = ROOT / "docs/figures"


def style():
    plt.rcParams.update({
        "figure.facecolor": BG, "axes.facecolor": BG, "savefig.facecolor": BG,
        "text.color": INK, "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2,
        "axes.edgecolor": AXIS, "grid.color": GRID, "axes.grid": True, "grid.linewidth": .6,
        "axes.spines.top": False, "axes.spines.right": False, "font.size": 7.5,
        "axes.titlesize": 9, "axes.titleweight": "bold", "axes.titlelocation": "left",
        "legend.frameon": False, "legend.fontsize": 7, "font.family": ["Inter", "DejaVu Sans"],
        "mathtext.fontset": "dejavusans", "axes.axisbelow": True})


def page(title, sub, foot):
    f = plt.figure(figsize=(12.8, 7.2), dpi=300)
    f.text(.035, .957, title, fontsize=15, weight="bold")
    f.text(.035, .925, sub, fontsize=8.5, color=INK2)
    f.text(.035, .018, foot, fontsize=6.8, color=INK2, linespacing=1.45)
    return f


def save(f, name):
    f.savefig(OUT / name, dpi=300)
    plt.close(f)
    print("wrote", OUT / name)


def kerr_figure(out):
    f = page("Kerr meets the Penrose bound with spin exactly; Bowen–York black holes stay below it",
             "χ = J/M².  Kerr area from the exact formula (equality proved in Lean); Bowen–York points "
             "are numerics for initial data with K ≠ 0.",
             "Areas of Bowen–York data come from minimising over axisymmetric surfaces, so they bound "
             "the least enclosing area from above. Floating point, not proofs.\n"
             "One Bowen–York hole cannot pass χ ≈ 0.928, however large J is: beyond that only Kerr is "
             "shown. The inequality with the spin term is not proved for general data.")
    # (a) surface
    ax = f.add_axes([.005, .10, .46, .80], projection="3d", computed_zorder=False)
    chi, M = np.meshgrid(np.linspace(0, 1, 160)**.5, np.linspace(.2, 1, 80))
    Z = M**2 * sweep.kerr(chi)
    ax.plot_surface(chi, M, Z, cmap=SEQ, rstride=2, cstride=2, lw=0, antialiased=True, alpha=.97)
    for m in (.4, .6, .8, 1):
        x = np.linspace(0, 1, 300)
        ax.plot(x, m + 0 * x, m * m * sweep.kerr(x), color=BG if m < 1 else INK, lw=.8, zorder=5)
    y = np.linspace(.2, 1, 50)
    ax.plot(0 * y, y, y * y, color=ORANGE, lw=2.2, zorder=6)
    ax.plot(0 * y + 1, y, y * y / 2, color=AQUA, lw=2.2, zorder=6)
    ax.text(-.03, .60, .70, "no spin:\nA = 16πM²", color=INK, fontsize=7.5, ha="right", zorder=9)
    ax.text(.80, .50, .30, "maximal spin:\nA = 8πM²", color=INK, fontsize=7.5, ha="right",
            zorder=9)
    ax.set(xlabel="spin χ", ylabel="mass M", zlabel="A / 16π", xlim=(0, 1), ylim=(.2, 1),
           zlim=(0, 1))
    for a in (ax.xaxis, ax.yaxis, ax.zaxis):
        a.set_pane_color((.11, .11, .11, 1))
        a._axinfo["grid"].update(color=GRID, linewidth=.5)
    ax.view_init(24, -58)
    ax.set_box_aspect((1.15, 1, .85), zoom=.98)
    f.text(.035, .872, "(a) Kerr horizon area against mass and spin", fontsize=9, weight="bold")

    # (b) phase diagram
    ax = f.add_axes([.515, .495, .46, .385])
    x, a = np.meshgrid(np.linspace(0, 1, 500), np.linspace(.3, 1.08, 500))
    F = sweep.spin_sum(a, x)
    ok = np.ma.masked_where((F > 1) | (a < x / 2), F)
    ax.contourf(x, a, ok, levels=np.linspace(.3, 1, 15), cmap=SEQ, alpha=.55)
    c = ax.contour(x, a, ok, levels=[.6, .7, .8, .9], colors=INK2, linewidths=.5)
    ax.clabel(c, fontsize=6, fmt="%.1f", manual=[(.25, .55), (.25, .65), (.25, .75), (.25, .87)])
    k = np.linspace(0, 1, 800)
    ax.plot(k, sweep.kerr(k), color=INK, lw=2)
    ax.axhline(1, color=INK2, lw=.9, ls=(0, (5, 3)))
    ax.plot(k[k > .6], k[k > .6] / 2, color=INK2, lw=.9, ls=(0, (1, 2)))
    two = [r for r in out["binary"] if r["sign"] > 0]
    o = [r for r in two if r["one_surface"]]
    s = [r for r in two if not r["one_surface"]]
    dots = dict(s=20, edgecolor=BG, linewidth=.7)
    ax.scatter([r["chi"] for r in s], [r["ratio"] for r in s], color=AQUA, marker="^", **dots)
    ax.scatter([r["chi"] for r in o], [r["ratio"] for r in o], color=ORANGE, marker="s", **dots)
    ax.scatter([r["chi"] for r in out["single"]], [r["ratio"] for r in out["single"]], color=BLUE,
               **dots)
    ax.text(.02, 1.015, "Penrose bound without spin, A = 16πM²", color=INK2, fontsize=6.8)
    ax.annotate("Kerr: equality", (.8, .8), (.845, .90), color=INK, fontsize=7.5,
                arrowprops=dict(arrowstyle="-", color=INK2, lw=.6))
    ax.text(.985, .435, "A = 8π|J|", color=INK2, fontsize=6.8, ha="right")
    ax.set(xlim=(0, 1), ylim=(.42, 1.06), xlabel="spin χ = J/M²", ylabel="A / 16πM²")
    ax.set_title("(b) Where (A/16π + 4πJ²/A) / M² ≤ 1 (shaded, lines: its value)")
    ax.legend(handles=[
        Line2D([], [], marker="o", ls="", color=BLUE, label="one Bowen–York hole"),
        Line2D([], [], marker="s", ls="", color=ORANGE, label="two holes, one surface"),
        Line2D([], [], marker="^", ls="", color=AQUA, label="two holes, two surfaces")],
        loc="lower left", bbox_to_anchor=(0, .0), handletextpad=.3)

    # (c) slack
    ax = f.add_axes([.515, .115, .46, .29])
    marks = "osD^v"
    one = [r for r in out["single"]]
    ax.plot([r["chi"] for r in one], [1 - r["with_spin"] for r in one], color=BLUE, lw=1.6,
            marker="o", ms=4, mec=BG, mew=.6)
    ramp = ["#f6b28f", "#ee8a55", "#e76624", "#b84d17", "#8a390f"]
    for d, col, mk in zip((.15, .3, .5, 1, 2.5), ramp, marks):
        q = [r for r in two if r["d"] == d]
        ax.plot([r["chi"] for r in q], [1 - r["with_spin"] for r in q], color=col, lw=1.3, marker=mk,
                ms=3.6, mec=BG, mew=.5)
        ax.text(-.008, 1 - q[0]["with_spin"], f"d = {d}", fontsize=6.5, ha="right", va="center",
                color=INK2)
    ax.axvline(.9282, color=INK2, lw=.8, ls=(0, (4, 3)))
    ax.text(.934, 1.1e-7, "one hole:\nχ < 0.928", fontsize=6.5, color=INK2,
            va="bottom")
    ax.text(.12, 1.0e-6, "one hole", fontsize=7, color=INK)
    ax.text(.12, .022, "two equal holes, spins aligned", fontsize=7, color=INK)
    ax.set(yscale="log", xlim=(-.085, 1.02), ylim=(1e-7, 1), xlabel="spin χ = J/M²",
           ylabel="1 − (A/16π + 4πJ²/A)/M²", xticks=np.arange(0, 1.01, .2))
    ax.set_title("(c) Margin left in the bound with spin (d in units of the bare mass)")
    save(f, "kerr_spin_area_landscape.png")


def shape_panel(ax, r, label):
    """Cross-section in units of M; the sweep uses S = M / 2 = 1."""
    y, a = r["y"], r["d_over_M"]
    d, p = 2 * a, np.array(r["egg_coeffs"])
    zc = -d * y                                             # centre of mass to the origin
    th = np.linspace(0, 2 * np.pi, 900)
    rad = np.exp(np.polynomial.legendre.legval(np.cos(th), p[1:]))
    ex, ey = (p[0] + rad * np.cos(th) + zc) / 2, rad * np.sin(th) / 2
    g = np.linspace(-.95, 1.0, 500)
    X, Y = np.meshgrid(g, np.linspace(-.8, .8, 420))
    psi = 1 + (1 - y) / np.hypot(2 * X - zc, 2 * Y) + y / np.hypot(2 * X - zc - d, 2 * Y)
    ax.contourf(X, Y, np.log(psi), levels=np.log(np.geomspace(1.5, 12, 30)), cmap=SEQ, alpha=.38,
                extend="both")
    ax.plot(ex, ey, color=ORANGE, lw=2)
    for z, m in ((zc / 2, 1 - y), ((zc + d) / 2, y)):       # throat radius m_i / 2, M = 1
        ax.add_patch(Circle((z, 0), m / 2, fill=False, ec=INK, lw=1, ls=(0, (4, 2.5))))
        ax.plot(z, 0, "o", color=INK, ms=2.6)
    if y <= 1 / 8:                                          # the sphere of shell_area_le
        R = (1 + 1.5 * y) / 2
        ax.add_patch(Circle((zc / 2, 0), R, fill=False, ec="#84b9f3", lw=1.3))
        ax.text(zc / 2 - .02, -R - .035, "sphere used in Lean (M14)", fontsize=6.8, color=INK,
                ha="center", va="top")
    ax.set(xlim=(-.95, 1.0), ylim=(-.8, .8), aspect="equal", xticks=[], yticks=[])
    ax.grid(False)
    for s in ax.spines.values():
        s.set_visible(False)
    ax.set_title(label, fontsize=8.5)
    ax.text(.5, -.045, f"egg {r['egg']:.4f}   best two spheres {r['spheres']:.4f}",
            transform=ax.transAxes, ha="center", va="top", fontsize=7.2, color=INK)


def throat_figure(out):
    ratios = ["1 : 1", "7 : 3", "5 : 1", "10 : 1"]
    f = page("An egg-shaped surface beats the throats when a light hole comes close",
             "Two holes at rest. Dashed: the throat each hole would have alone, isotropic radius "
             "mᵢ/2. Orange: best single surface found. Areas in units of 16πM²; the Penrose bound "
             "is 1.",
             "Curves and surfaces are numerics: areas are upper bounds for the least enclosing area. "
             "Blue regions in (c) are Lean theorems for that area. In the grey region no sharp "
             "elementary bound is proved here;\n"
             "the constants there are the proved ones, on M. For these data, K = 0, Bray's theorem "
             "(2001) gives the sharp bound everywhere.")
    f.text(.035, .885, "(a) Cross-sections at distance d = 0.5 M, by mass ratio", fontsize=9,
           weight="bold")
    for k, (r, q) in enumerate(zip(out["shapes"], ratios)):
        shape_panel(f.add_axes([.03 + .24 * k, .545, .225, .30]), r, q)
    # (b) bifurcation
    data = json.load(open(ROOT / "benchmarks/two_hole_axisym.json"))
    rows = data["rows"]
    ax = f.add_axes([.055, .12, .385, .335])
    for key, col in (("common", ORANGE), ("separate", AQUA)):
        q = [(r["d_over_M"], r[key]) for r in rows if r[key] is not None]
        ax.plot(*np.array(q).T, color=col, lw=2)
    ten = [r for r in out["shapes"][len(ratios):]]
    ax.plot([r["d_over_M"] for r in ten], [r["spheres"] for r in ten], color=BLUE, lw=1.8,
            ls=(0, (5, 2)))
    ax.axhline(1, color=INK2, lw=.9)
    ax.text(.985, 1.004, "Penrose bound", fontsize=6.8, color=INK2, ha="right")
    for x, s in ((data["crossover_d"], "least area\njumps: 0.612"),
                 (data["common_disappears_d"], "common surface\nends: 0.766")):
        ax.axvline(x, color=INK2, lw=.7, ls=(0, (1, 2)))
        ax.text(x + .006, 1.095, s, fontsize=6.8, color=INK, va="top")
    ax.text(.315, .983, "1 : 1, one surface", fontsize=7.2, va="top")
    ax.text(.80, .895, "1 : 1, two surfaces", fontsize=7.2)
    ax.text(.445, 1.055, "10 : 1,\ntwo spheres", fontsize=7.2)
    ax.set(xlim=(.3, 1), ylim=(.78, 1.10), xlabel="coordinate distance d / M", ylabel="A / 16πM²")
    ax.set_title("(b) One surface or two: where the least area switches")
    # (c) coverage
    ax = f.add_axes([.525, .12, .45, .335])
    q = np.linspace(1e-4, .5, 800)
    line = np.where(q <= .3, np.minimum(sweep.sharp_distance(q) / 2, .61), .61)
    ax.fill_between(q, .61, .8, color="#1757ac", lw=0)
    ax.fill_between(q[q >= .3], 0, .61, color="#1b64be", lw=0)
    w = q <= .3
    ax.fill_between(q[w], line[w], .61, color="#6aabf1", lw=0)
    ax.fill_between(q[w], 0, line[w], color="#3a3a3a", lw=0)
    ax.plot(q[w], line[w], color=INK, lw=1.6)
    ax.plot([0, .5], [.61, .61], color=BG, lw=1.2)
    ax.plot([.3, .3], [0, .61], color=BG, lw=1.2)
    ax.plot([.125, .125], [0, sweep.sharp_distance(.125) / 2], color=INK2, lw=.8, ls=(0, (4, 3)))
    ax.text(.25, .70, "M8: any number of holes, d ≥ 0.61 M", ha="center", va="center", fontsize=7.5)
    ax.text(.40, .32, "M10′: lighter hole\nat least 30%", ha="center", va="center", fontsize=7.5)
    ax.annotate("new, M14: sharp", (.035, .575), (.065, .655), fontsize=7.5, color=INK,
                arrowprops=dict(arrowstyle="-", color=INK, lw=.7))
    ax.text(.0625, .27, "new, M14:\nconstant\n1 + q/6", ha="center", va="center", fontsize=7.5)
    ax.text(.2125, .27, "M11:\nconstant 49/48", ha="center", va="center", fontsize=7.5)
    for x, n in zip((1 / 11, 1 / 6, .3, .5), ("10:1", "5:1", "7:3", "1:1")):
        ax.text(min(x, .49), .012, n, fontsize=6.5, color=INK2 if x < .3 else INK, ha="center")
    ax.grid(False)
    ax.set(xlim=(0, .5), ylim=(0, .8), xlabel="mass share q of the lighter hole",
           ylabel="distance d / M")
    ax.set_title("(c) What is proved in Lean for two holes")
    ax.legend(handles=[Patch(color="#1b64be", label="sharp"), Patch(color="#6aabf1",
              label="sharp, new"), Patch(color="#3a3a3a", label="not sharp")], ncols=3,
              loc="lower right", bbox_to_anchor=(1.0, 1.0), borderaxespad=.1)
    save(f, "schwarzschild_throat_enclosure.png")


def draw(out):
    style()
    OUT.mkdir(parents=True, exist_ok=True)
    kerr_figure(out)
    throat_figure(out)


if __name__ == "__main__":
    draw(json.load(open(ROOT / "benchmarks/kerr_schwarzschild_sweep.json")))
