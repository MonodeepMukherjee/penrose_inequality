"""8K map of the Lean library: what each module proves and what it imports.

    python3 scripts/figures8k/proof_map.py [--preview FILE]

Everything except the one-line summaries and the card positions is read from the repository:
* status: the file exists, and the last entry of its module in benchmarks/results.jsonl is a
  strict pass (success, no sorry, no source or axiom issue). Run again to update the figure.
* arrows: the `import PenroseInequality.*` lines, without those implied by other arrows.
"""
import argparse
import json
import logging
import math
import os
import re
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import FancyBboxPatch, Circle, Polygon
from PIL import Image

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LIB = "PenroseInequality"
BG, INK, INK2 = "#0b0e1a", "#f4f6ff", "#b9c1de"
TOPIC = {"base": "#ffb829", "sph": "#2f9bff", "holes": "#f0328c", "area": "#19dcb4",
         "var": "#b98cff"}
WARN = "#ff8a3d"
plt.rcParams.update({
    "font.family": ["Inter", "DejaVu Sans"], "mathtext.fontset": "custom",
    "mathtext.rm": "Inter", "mathtext.it": "Inter:italic", "mathtext.bf": "Inter:bold",
    "mathtext.cal": "Inter:italic", "text.color": INK, "figure.facecolor": BG})
for _n in ("mathtext", "_mathtext"):        # a harmless message about square roots
    logging.getLogger("matplotlib." + _n).addFilter(
        lambda r: "radicalbig" not in r.getMessage())
K2 = 18 / (128 * math.log(2) - 75)          # SharperConstant, as a factor on 16 pi M^2
KN = math.ceil((49 / 48)**2 * 1e4) / 1e4                # AreaNearSharp, rounded up
K3 = math.ceil(27 * math.sqrt(7) / 64 * 1e4) / 1e4      # FluxConstant, rounded up
K1 = math.ceil(math.sqrt(K2) * 1e4) / 1e4   # the same as a factor on M, rounded up

# module: (topic, column, row, label in the README or NEW, summary)
CARDS = {
    "Basic": ("base", 0, 4, "M4", "Definitions. Sum over $n$\nhorizons: factor $1/\\sqrt{n}$"),
    "Spherical": ("sph", 1, .5, "M1", "$\\sqrt{A/16\\pi} \\leq M$ with $K \\neq 0$,\n"
                  "sharp; equality case"),
    "Schwarzschild": ("sph", 2, 0, "M2", "Equality holds; decay\nof $K$ is necessary"),
    "Jang": ("sph", 3, 0, "M5", "Radial Jang graph: no\nblow-up further out"),
    "PositiveMass": ("sph", 4, 0, "ADDED", "$M \\geq 0$; outer horizon if\nthe boundary is trapped"),
    "SphericalHigherDim": ("sph", 5, 0, "ADDED", "The inequality in every\ndimension $n \\geq 3$"),
    "Charged": ("sph", 2, 1, "ADDED", "With charge: $M \\geq$\n"
                "$\\rho_a/2 + Q^2/(2\\rho_a)$"),
    "ReissnerNordstrom": ("sph", 3, 1, "ADDED", "Equality in the\ncharged inequality"),
    "SphericalLambda": ("sph", 4, 1, "ADDED", "With $\\Lambda$; sharp\nfor every $\\Lambda \\leq 0$"),
    "BrillLindquist": ("holes", 1, 3, None, "Sharp bound when\n$d \\geq 3M/2$"),
    "AnyDistance": ("holes", 2, 2, None, "Any distance, factor\n"
                    "$\\sqrt{243/128} < 1.378$ on $M$"),
    "SharperConstant": ("holes", 3, 2, "M3\u2032", "Any distance, factor\n"
                        f"{K1:.4f} on $M$"),
    "CloserHoles": ("holes", 2, 3, "M3", "Sharp bound when\n$d \\geq M/\\sqrt{2}$"),
    "DistanceConstant": ("holes", 3, 4, "ADDED", "Factor $\\leq 1.275$ on\n$16\\pi M^2$ for $d \\geq M/2$"),
    "Capacity": ("area", 3, 3, "M3\u2033", "M3 and M3\u2032 for\nthe capacity $C$"),
    "FarLimit": ("area", 4, 5, "ADDED", "Far apart: lim sup $C$\n"
                 "$\\leq 16\\pi \\Sigma m_i^2$"),
    "AreaDefinition": ("area", 4, 3, "ADDED", "Definition of the least\nenclosing area $A$"),
    "CapacitySum": ("area", 4, 4, "ADDED", "$C \\geq 16\\pi \\Sigma m_i^2$\nat any distance"),
    "CapacityScaling": ("area", 4, 2, "ADDED", "Scaling, symmetry and\nmonotonicity of $C$"),
    "InteractionBound": ("area", 5, 4, "ADDED", "Lower bound on $C$ that\nsees the distances"),
    "Coarea": ("area", 5, 3, "ADDED", "$A \\leq C$: this step was\non paper before"),
    "LowerBound": ("area", 5, 2, "ADDED", "$A \\geq 16\\pi \\Sigma m_i^2$\nby calibration"),
    "Sandwich": ("area", 5, 5, "ADDED", "Both bounds for $A$ itself,\nno area hypothesis"),
    "FluxConstant": ("area", 3, 5, "ADDED", "Any distance: $C$ at most\n"
                     f"{K3:.4f} $\\cdot\\, 16\\pi M^2$"),
    "SecondVariation": ("var", 0, 5, "M6", "Algebra of the\nquadratic form"),
    "SecondVariationExpansion": ("var", 1, 5, "ADDED", "Derives the M6 form"),
}
# a parallel development, drawn as one panel without arrows
SECOND = ("CapacityLower", "CapacityInteraction", "Perimeter", "PerimeterLower",
          "AreaComparison")
# spheres below M/sqrt(2), drawn as one card without arrows
CLOSER = ("EqualHoles", "SphericalMean", "CloserStill", "EnclosingSphere", "CentredSphere",
          "TwoHoles", "TwoHolesCertificate", "PolyCheck", "PolyPack", "TwoUnequal",
          "TwoUnequalCertificate", "RadialSurface", "PolyMean", "SurfaceCell",
          "SurfaceCellBound", "CellQuarterThird", "CellNineFortieths", "CellFifth",
          "TwoUnequalFour", "PolyCheck3", "UnequalHolesCertificate", "UnequalHoles",
          "RevolutionSurface", "TightEstimates", "TightIntegrand", "TightCluster", "AreaCollinear")
# the constant 49/48, drawn as one card without arrows
NEAR = ("BrunnMinkowski.Plane", "BrunnMinkowski.Space", "Isoperimetric", "Flux", "Layer",
        "VolumeBound", "NearSharp", "Punctures", "AreaNearSharp", "Smear",
        "MomentumScalar", "Momentum", "MomentumArea", "AreaMomentum")
W, H = 2.24, .87
X0, DX = .30, 2.58
YC = [6.98, 5.72, 4.40, 3.25, 2.10, .95]       # centres of the rows


def center(m):
    _, c, r, _, _ = CARDS[m]
    y = YC[int(r)] if r == int(r) else (YC[int(r)] + YC[int(r) + 1]) / 2
    return X0 + W / 2 + c * DX, y


def mix(c, t, base=BG):
    return tuple(t * a + (1 - t) * b for a, b in zip(to_rgb(c), to_rgb(base)))


def read_repo():
    """Status (pass / open / absent) and reduced import edges."""
    last = {}
    with open(os.path.join(ROOT, "benchmarks", "results.jsonl"), encoding="utf-8") as fh:
        for line in fh:
            if line.strip():
                e = json.loads(line)
                last[e["module"]] = e
    status, deps = {}, {}
    top = os.path.join(ROOT, LIB)
    on_disk = {os.path.relpath(os.path.join(p, f), top)[:-5].replace(os.sep, ".")
               for p, _, fs in os.walk(top) for f in fs if f.endswith(".lean")}
    for m in sorted(on_disk - set(CARDS) - set(SECOND) - set(CLOSER) - set(NEAR)):
        print("warning: no card for", m)
    for m in (*CARDS, *SECOND, *CLOSER, *NEAR):
        if m not in on_disk:
            status[m], deps[m] = "absent", set()
            continue
        path = os.path.join(ROOT, LIB, *m.split(".")) + ".lean"
        with open(path, encoding="utf-8") as fh:
            deps[m] = set(re.findall(rf"^(?:public )?import {LIB}\.([\w.]+)", fh.read(), re.M))
        e = last.get(f"{LIB}.{m}", {})
        s = e.get("strict") or {}
        ok = (e.get("success") and not e.get("has_sorry")
              and s.get("source_issues") == 0 and s.get("axiom_issues") == 0)
        status[m] = "pass" if ok else "open"

    def above(m):
        return set().union(*[{d} | above(d) for d in deps[m] if d in deps]) if deps[m] else set()
    edges = [(d, m) for m in CARDS for d in deps[m]
             if d in CARDS and not any(d in above(o) for o in deps[m] - {d} if o in deps)]
    return status, edges


def arrow(ax, pts, col, z=2):
    xs, ys = zip(*pts)
    ax.plot(xs, ys, color=BG, lw=7, zorder=z, solid_joinstyle="round", solid_capstyle="butt")
    ax.plot(xs, ys, color=col, lw=2.6, zorder=z + .1, solid_joinstyle="round",
            solid_capstyle="butt")
    (x0, y0), (x1, y1) = pts[-2:]
    d = math.hypot(x1 - x0, y1 - y0)
    u, v = (x1 - x0) / d, (y1 - y0) / d
    a, b = .13, .075
    ax.add_patch(Polygon([(x1, y1), (x1 - a * u - b * v, y1 - a * v + b * u),
                          (x1 - a * u + b * v, y1 - a * v - b * u)], color=col, zorder=z + .2))


def route(ax, src, dst):
    (x0, y0), (x1, y1) = center(src), center(dst)
    col = mix(TOPIC[CARDS[src][0]], .85)
    gap = (DX - W) / 2
    if src == "Spherical":                       # one bus between the two rows of results
        s = 1 if y1 > y0 else -1
        arrow(ax, [(x0 + W / 2, y0), (x1, y0), (x1, y1 - s * H / 2)], col)
    elif dst == "Sandwich" and abs(x0 - x1) < .01 and abs(y0 - y1) > 1.5:
        xb = x0 + W / 2 + .2                     # a bus along the right edge
        arrow(ax, [(x0 + W / 2, y0), (xb, y0), (xb, y1), (x1 + W / 2, y1)], col)
    elif (src, dst) == ("FluxConstant", "Sandwich"):       # below the bottom row
        xm, yl = x1 - W / 2 - gap, y0 - H / 2 - .1
        arrow(ax, [(x0, y0 - H / 2), (x0, yl), (xm, yl), (xm, y1), (x1 - W / 2, y1)], col)
    elif abs(x0 - x1) < .01:
        s = 1 if y1 > y0 else -1
        arrow(ax, [(x0, y0 + s * H / 2), (x1, y1 - s * H / 2)], col)
    elif abs(y0 - y1) < .01:
        arrow(ax, [(x0 + W / 2, y0), (x1 - W / 2, y1)], col)
    elif x1 < x0:                                # back to the left, between two rows
        ym = y1 + H / 2 + .2
        arrow(ax, [(x0, y0 - H / 2), (x0, ym), (x1, ym), (x1, y1 + H / 2)], col)
    else:
        xm = x1 - W / 2 - gap
        arrow(ax, [(x0 + W / 2, y0), (xm, y0), (xm, y1), (x1 - W / 2, y1)], col)


def box(ax, x, y, w, h, fc, ec, lw=2.2, z=3, r=.1, ls="-"):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={r}",
                                fc=fc, ec=ec, lw=lw, zorder=z, ls=ls))


def mark(ax, x, y, st, col):
    """Status by shape: tick in a disc, orange ring with a dot, dashed ring."""
    if st == "pass":
        ax.add_patch(Circle((x, y), .115, fc=col, ec="none", zorder=5))
        ax.plot([x - .052, x - .012, x + .058], [y - .002, y - .045, y + .045], color=BG,
                lw=2.6, zorder=6, solid_capstyle="round", solid_joinstyle="round")
    elif st == "open":
        ax.add_patch(Circle((x, y), .1, fc=BG, ec=WARN, lw=2.4, zorder=5))
        ax.add_patch(Circle((x, y), .035, fc=WARN, ec="none", zorder=6))
    else:
        ax.add_patch(Circle((x, y), .1, fc=BG, ec=INK2, lw=1.8, ls=(0, (2, 1.5)), zorder=5))


def card(ax, m, st):
    topic, _, _, tag, text = CARDS[m]
    col = TOPIC[topic]
    x, y = center(m)
    l, b = x - W / 2, y - H / 2
    faded = st != "pass"
    box(ax, l, b, W, H, mix(col, .1 if faded else .27), mix(col, .6) if faded else col,
        ls=(0, (4, 2.5)) if faded else "-")
    mark(ax, l + .2, b + H - .2, st, col)
    name = m if len(m) < 20 else re.sub(r"(Expansion)", r"\n\1", m)
    two = "\n" in name
    size = 13.5 if len(max(name.split("\n"), key=len)) < 17 else 12.4
    ax.text(l + .38, b + H - .2, name.split("\n")[0], size=size, weight="bold", va="center",
            zorder=6)
    if two:
        ax.text(l + .38, b + H - .4, name.split("\n")[1], size=size, weight="bold",
                va="center", zorder=6)
    ax.text(l + .14, b + (.16 if two else .285), text, size=12, color=INK, va="center",
            zorder=6, linespacing=1.22)
    if tag:
        w = .68 if tag == "ADDED" else .5
        box(ax, l + W - w - .1, b + H - .1, w, .22, BG if tag == "ADDED" else col, col, 1.8, 7, .08)
        ax.text(l + W - w / 2 - .1, b + H + .005, tag, size=10.5, weight="bold", ha="center",
                va="center", color=col if tag == "ADDED" else BG, zorder=8)


def draw(path, dpi):
    status, edges = read_repo()
    f = plt.figure(figsize=(16, 9))
    ax = f.add_axes([0, 0, 1, 1])
    ax.set(xlim=(0, 16), ylim=(0, 9))
    ax.axis("off")
    n = sum(s == "pass" for s in status.values())
    ax.text(X0, 8.55, "What is proved, and what rests on what", size=31, weight="bold",
            va="center")
    ax.text(X0, 7.93, f"{n} of {len(status)} modules pass the strict Lean check. They cover "
            "special cases of the Penrose inequality, not the general spacetime theorem.",
            size=16, color=INK2, va="center")

    right = X0 + 5 * DX + W + .34
    col = [X0 + k * DX - .15 for k in range(6)]
    for x, y, w, h, t in [(col[1], 5.19, right - col[1], 2.4, "sph"),
                          (col[1], 1.56, right - col[1], 3.51, "holes"),
                          (col[2], .4, right - col[2], 1.9, "holes"),
                          (col[0], .4, DX + W + .24, 1.08, "var")]:
        box(ax, x, y, w, h, mix(TOPIC[t], .085), "none", 0, .5, .16)
    x1 = X0 + DX
    ax.text(x1, 7.5, "SPHERICAL\nSYMMETRY", size=14.5, weight="bold", color=TOPIC["sph"],
            va="top", linespacing=1.15)
    ax.text(x1, 5.62, "$K \\neq 0$ allowed", size=13, color=INK2, va="center")
    ax.text(x1, 4.94, "MANY BLACK\nHOLES, $K = 0$", size=14.5, weight="bold",
            color=TOPIC["holes"], va="top", linespacing=1.15)
    ax.text(x1, 4.32, "Bray (2001) proved the\nsharp bound in full", size=12, color=INK2,
            va="top", linespacing=1.2)

    # legend
    y = 7.46
    ax.text(X0, y, "HOW TO READ", size=14.5, weight="bold", va="top")
    for st, t in [("pass", "Lean check passes"), ("open", "no passing check yet"),
                  ("absent", "not written yet")]:
        y -= .33 if st != "pass" else .45
        mark(ax, X0 + .12, y, st, INK)
        ax.text(X0 + .34, y, t, size=12.5, va="center")
    y -= .33
    arrow(ax, [(X0, y), (X0 + .27, y)], INK)
    ax.text(X0 + .34, y, "is imported by", size=12.5, va="center")
    y -= .42
    for t, s in [("base", "definitions"), ("sph", "spherical symmetry"),
                 ("holes", "many black holes"), ("area", "area and capacity"),
                 ("var", "second variation")]:
        box(ax, X0 + .01, y - .085, .22, .17, TOPIC[t], "none", 0, 3, .04)
        ax.text(X0 + .34, y, s, size=12.5, va="center")
        y -= .3
    ax.text(X0, y + .02, "$M$ ADM mass, $m_i$ hole masses,\n$d$ least coordinate distance\n"
            "of two holes; M1 to M13 as in\nthe README", size=11.5, color=INK2, va="top",
            linespacing=1.25)

    # not formalized
    xr = X0 + 5 * DX
    ax.text(xr, YC[1] + .47, "On paper only", size=13.5, weight="bold", va="top")
    ax.text(xr, YC[1] + .23, "how $\\mu$ and $J$ follow from a\ngeneral metric; $M$ is the\n"
            "limit of the sphere masses", size=11.5, color=INK2, va="top", linespacing=1.25)
    # what Sandwich combines
    need = ("Coarea", "LowerBound", "Capacity", "Sandwich")
    ok = all(status[m] == "pass" for m in need)
    x, w, y = right - 5.5, 5.5, 8.5
    box(ax, x, y - .34, w, .7, mix(TOPIC["area"], .27) if ok else BG, TOPIC["area"], 2.2, 3,
        ls="-" if ok else (0, (4, 2.5)))
    mark(ax, x + .24, y + .17, "pass" if ok else "open", TOPIC["area"])
    ax.text(x + .45, y + .17, "$16\\pi \\Sigma m_i^2 \\,\\leq\\, A \\,\\leq\\, C \\,\\leq\\, 16\\pi M^2$"
            + ("" if ok else "  once all checks pass"), size=14.5, va="center", zorder=6)
    ax.text(x + .45, y - .15, f"many holes; last step for $d \\geq 0.61 M$, otherwise times "
            f"{KN if all(status[m] == 'pass' for m in NEAR) else K3:.4f}", size=12, color=INK2, va="center", zorder=6)

    for e in edges:
        route(ax, *e)
    for m in CARDS:
        card(ax, m, status[m])
    x, y = X0 + DX, YC[4] - .5
    ok = all(status[m] == "pass" for m in SECOND)
    box(ax, x, y, W, 1.06, mix(TOPIC["area"], .2), TOPIC["area"], 2.2, 3,
        ls="-" if ok else (0, (4, 2.5)))
    mark(ax, x + .2, y + .88, "pass" if ok else "open", TOPIC["area"])
    ax.text(x + .38, y + .88, "A second proof", size=13.5, weight="bold",
            va="center", zorder=6)
    ax.text(x + .12, y + .72, "Over open sets: $A \\leq C$ and lower\nbounds. Perimeter, PerimeterLower,\n"
            "CapacityLower, CapacityInteraction;\nAreaComparison links the two $A$",
            size=8.6, va="top", linespacing=1.2, zorder=6)
    x = X0 + 2 * DX
    ok = all(status[m] == "pass" for m in NEAR)
    box(ax, x, y, W, 1.06, mix(TOPIC["area"], .27), TOPIC["area"], 2.2, 3,
        ls="-" if ok else (0, (4, 2.5)))
    mark(ax, x + .2, y + .88, "pass" if ok else "open", TOPIC["area"])
    ax.text(x + .38, y + .88, "M11, M12: 49/48", size=13, weight="bold", va="center", zorder=6)
    ax.text(x + .12, y + .72, "Factor on $M$, any distance; $K \\neq 0$ with\na source and momentum allowed.\n"
            "9 files to AreaNearSharp (M11),\n5 to AreaMomentum (M12)",
            size=8.6, va="top", linespacing=1.2, zorder=6)
    x, y = X0 + 2 * DX, YC[5] - H / 2
    ok = all(status[m] == "pass" for m in CLOSER)
    box(ax, x, y - .05, W, H + .17, mix(TOPIC["holes"], .27), TOPIC["holes"], 2.2, 3,
        ls="-" if ok else (0, (4, 2.5)))
    mark(ax, x + .2, y + H - .08, "pass" if ok else "open", TOPIC["holes"])
    ax.text(x + .38, y + H - .08, "Sharp below $M/\\sqrt{2}$", size=12.4, weight="bold",
            va="center", zorder=6)
    ax.text(x + .12, y + .62, "Many holes: CloserStill, EqualHoles,\n"
            "EnclosingSphere, CentredSphere.\nOn a line: AreaCollinear (M13).\n"
            "Two: TwoHoles, TwoUnequalFour", size=8.6, va="top",
            linespacing=1.12, zorder=6)
    ax.text(X0, .19, "Status: last entry of benchmarks/results.jsonl. Arrows: Lean imports, "
            "without those implied by others. Cards are summaries. ADDED: a new file here, not a "
            "claim that the result is new.", size=11.5, color=INK2, va="center")
    f.savefig(path, dpi=dpi)
    plt.close(f)
    Image.MAX_IMAGE_PIXELS = None
    im = Image.open(path).convert("RGB")
    im.save(path, optimize=True)
    print(path, im.size, f"{os.path.getsize(path) / 1e6:.2f} MB", f"{n}/{len(status)} pass;",
          "not passing:", [m for m in status if status[m] != "pass"])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--preview", metavar="FILE", help="write 1920 x 1080 to FILE instead")
    a = p.parse_args()
    if a.preview:
        draw(a.preview, 120)
    else:
        draw(os.path.join(ROOT, "docs", "figures", "proof_map.png"), 480)
