"""Numerical check of the coarea step: int psi^4 |grad f| dx = int_0^1 area{f = t} dt.

Two Brill-Lindquist holes on the z axis, psi = 1 + a_1/|x-c_1| + a_2/|x-c_2|, a_1 + a_2 = 1, M = 2.
Each f is explicit, axisymmetric, Lipschitz, compactly supported and 1 near both punctures, so
every level {f = t}, 0 < t < 1, encloses them. The two sides are computed separately:
  left   midpoint rule on an (rho, z) grid, |grad f| by central differences, grids N and N/2;
  right  level curves by marching squares, area = sum 2 pi rho psi^4 ds, midpoint rule in t.
Checked, and a failure gives a nonzero exit status:
  (a) the two sides agree to 1e-3, and the left side changes by less than 1e-3 from N/2 to N;
  (b) some sampled level has area <= the left side;
  (c) every sampled level has area >= 64 pi sum a_i^2 = 16 pi sum m_i^2 (calibration bound);
  (d) marching squares gives the area of a sphere found by one-dimensional quadrature;
  (e) control: with psi^3 in place of psi^4 on the right only, (a) fails by a wide margin.
Not proved here: the coarea formula for general Lipschitz f, anything about non-axisymmetric f,
or a sharp bound. The printed areas are upper bounds on the least enclosing area only up to
quadrature error, which is estimated, not rigorously bounded.
"""
import json
import os
import sys
import numpy as np
from contourpy import contour_generator

N, NC, NT, TOL = 1000, 600, 100, 1e-3    # left grid, contour grid, levels
UNIT = 64 * np.pi                                 # 16 pi M^2 with M = 2


def radii(c, r, z):
    return np.hypot(r, z - c[0]), np.hypot(r, z - c[1])


def psi(a, c, r, z):
    r1, r2 = radii(c, r, z)
    return 1 + a[0] / r1 + a[1] / r2


def families(a, c):
    """name -> (g, half-width of a box containing {g >= 0}); f = min(1, max(0, g))."""
    d, far = c[1] - c[0], max(abs(c[0]), abs(c[1]))

    def shell(p, r0, r1):
        return lambda r, z: (r1 - np.hypot(r, z - p)) / (r1 - r0)

    def logshell(r0, r1):
        return lambda r, z: np.log(r1 / np.hypot(r, z)) / np.log(r1 / r0)

    def ellipsoid(s0, s1):
        return lambda r, z: (s1 - sum(radii(c, r, z))) / (s1 - s0)

    def balls(q0, q1):
        def g(r, z):
            r1, r2 = radii(c, r, z)
            return (q1 - np.minimum(r1 / a[0], r2 / a[1])) / (q1 - q0)
        return g

    def potential(u0, u1):
        return lambda r, z: (psi(a, c, r, z) - 1 - u0) / (u1 - u0)

    def wavy(r0, r1):
        return lambda r, z: ((r1 - np.hypot(r, z)) / (r1 - r0)
                             + .25 * np.sin(7 * z + 1) * np.cos(6 * r))
    R = far + .5
    return {
        "thin shell": (shell(0, R, R + .05), R + .05),
        "off-centre shell": (shell(.2, R + .1, R + 1), R + 1.2),
        "logarithmic shell": (logshell(R, 2.5 * R), 2.5 * R),
        "confocal ellipsoids": (ellipsoid(d + .5, d + 2), d / 2 + 1 + far),
        "union of two balls": (balls(.4, 1.6), far + 1.6 * max(a)),
        "levels of psi": (potential(.6, 3), far + 1 / .6),
        "wavy, not monotone": (wavy(R + .2, R + 1.2), R + 1.5),
    }


def left(a, c, g, L, n):
    """Midpoint rule; cells cut by {g = 0} or {g = 1} are weighted by the fraction inside."""
    h = L / n
    r = (np.arange(n) + .5) * h
    z = -L + (np.arange(2 * n) + .5) * h
    r, z = np.meshgrid(r, z)
    v = g(r, z)
    near = (v > -.2) & (v < 1.2)                  # elsewhere f is constant on the cell
    r, z, v, e = r[near], z[near], v[near], 1e-6
    gr = (g(r + e, z) - g(r - e, z)) / (2 * e)
    gz = (g(r, z + e) - g(r, z - e)) / (2 * e)
    s = h * (abs(gr) + abs(gz)) + 1e-12           # variation of g over the cell
    assert s.max() < .4
    w = np.clip(.5 + v / s, 0, 1) - np.clip(.5 + (v - 1) / s, 0, 1)
    return float(np.sum(w * psi(a, c, r, z)**4 * np.hypot(gr, gz) * r) * 2 * np.pi * h * h)


def curve_area(a, c, line, p=4):
    m, v = (line[1:] + line[:-1]) / 2, np.diff(line, axis=0)
    return 2 * np.pi * np.sum(m[:, 0] * psi(a, c, m[:, 0], m[:, 1])**p * np.hypot(*v.T))


def levels(a, c, g, L, ts, n):
    """Areas of {f = t}, the same with psi^3, and the number of components (curves)."""
    r, z = np.linspace(0, 1.01 * L, n + 1), np.linspace(-1.01 * L, 1.01 * L, 2 * n + 2)
    with np.errstate(divide="ignore"):
        G = np.minimum(g(*np.meshgrid(r, z)), 4)
    # admissible: {f > 0} stays inside the box, and f = 1 near the punctures
    assert G[0].max() < 0 and G[-1].max() < 0 and G[:, -1].max() < 0
    for ci in c:
        w = np.linspace(0, np.pi, 50)
        assert np.min(g(1e-2 * np.sin(w), ci + 1e-2 * np.cos(w))) >= 1
    gen = contour_generator(r, z, G)
    out = []
    for t in ts:
        ls = gen.lines(t)
        out.append([sum(curve_area(a, c, q, p) for q in ls) for p in (4, 3)] + [len(ls)])
    return np.array(out).T


def sphere_area(a, c, R):
    x, w = np.polynomial.legendre.leggauss(200)
    return 2 * np.pi * R * R * (w @ psi(a, c, R * np.sqrt(1 - x * x), R * x)**4)


def main():
    ts = (np.arange(NT) + .5) / NT
    rows, bad = [], []
    for a1, d in ((.5, .2), (.5, 1.), (.5, 3.), (.8, 1.5)):
        a = (a1, 1 - a1)
        c = (-d * a[1], d * a[0])
        floor = 64 * np.pi * (a[0]**2 + a[1]**2)
        for name, (g, L) in families(a, c).items():
            lo, hi = left(a, c, g, L, N // 2), left(a, c, g, L, N)
            A, A3, k = levels(a, c, g, L, ts, NC)
            right = float(A.mean())
            i = int(A.argmin())
            row = {
                "a1": a1, "d_over_M": d / 2, "f": name,
                "integral": hi / UNIT, "mean_level_area": right / UNIT,
                "relative_gap": right / hi - 1, "left_grid_change": hi / lo - 1,
                "best_level": float(ts[i]), "best_area": float(A[i]) / UNIT,
                "best_over_integral": float(A[i]) / hi, "worst_area": float(A.max()) / UNIT,
                "least_area_over_calibration": float(A.min()) / floor,
                "curves_min_max": [int(k.min()), int(k.max())],
                "control_gap_psi3": float(A3.mean()) / hi - 1,
            }
            if name == "thin shell":
                R = L - .05 * ts
                row["sphere_error"] = float(max(
                    abs(A[j] / sphere_area(a, c, R[j]) - 1) for j in (0, NT // 2, NT - 1)))
            fails = [s for s, ok in (
                ("a", abs(row["relative_gap"]) < TOL and abs(row["left_grid_change"]) < TOL),
                ("b", A[i] <= hi), ("c", A.min() >= floor),
                ("d", row.get("sphere_error", 0) < 1e-4),
                ("e", abs(row["control_gap_psi3"]) > 50 * TOL)) if not ok]
            row["failed_checks"] = fails
            bad += fails
            rows.append(row)
            print(f"a1={a1} d/M={d/2:4.2f} {name:20s} int {row['integral']:7.4f} "
                  f"mean {row['mean_level_area']:7.4f} gap {row['relative_gap']:+.1e} "
                  f"grid {row['left_grid_change']:+.1e} best {row['best_area']:7.4f} "
                  f"at t={row['best_level']:.3f} curves {k.min():.0f}-{k.max():.0f} {fails or ''}")
    out = {
        "unit": "areas and integrals are divided by 16 pi M^2",
        "left_grid": N, "contour_grid": NC, "levels": NT, "tolerance": TOL,
        "max_abs_relative_gap": max(abs(r["relative_gap"]) for r in rows),
        "max_abs_left_grid_change": max(abs(r["left_grid_change"]) for r in rows),
        "max_sphere_error": max(r.get("sphere_error", 0) for r in rows),
        "max_best_over_integral": max(r["best_over_integral"] for r in rows),
        "min_area_over_calibration": min(r["least_area_over_calibration"] for r in rows),
        "min_abs_control_gap": min(abs(r["control_gap_psi3"]) for r in rows),
        "all_checks_pass": not bad, "cases": rows,
    }
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                        "benchmarks", "coarea_check.json")
    with open(path, "w") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print({k: v for k, v in out.items() if k != "cases"})
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
