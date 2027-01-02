/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyCheck
public import Mathlib.Analysis.Real.Sqrt

/-!
# The polynomial inequalities behind the two-hole theorem

Units `S = 1`. Two equal holes sit at `± a` on an axis, `s = a²`, and the ellipsoid has half-axes
`A = 1 + 3s/5` along the axis and `B = 1 - 2s/5` across it. At axis coordinate `t` of the unit
sphere put `y = a t`. Then the squared distance from the ellipsoid to a hole is `distSq s y`.

* `inv_sqrt_distSq_le`: `1 / r ≤ distBound s y`, a polynomial.
* `stretch_le`: the area factor is at most `stretchBound s (y²)`, a polynomial.
* `integral_mean_le`: the mean of `stretchBound (1 + evenPart)⁴` over the sphere is at most `16`.

These are proved in `TwoHoles.lean`. Each is a polynomial inequality on a square, and this file
checks it in the kernel with `PolyCheck`. The
coefficients were found by linear programming; how they were found does not matter to the
proof.
-/

@[expose] public section

namespace Penrose.TwoHoles

open PolyCheck PolyCheck.PolyExpr

/-- Squared distance from a hole to the ellipsoid. -/
noncomputable def distSq (s y : ℝ) : ℝ :=
  (1 - 2 / 5 * s) ^ 2 + s - 2 * (1 + 3 / 5 * s) * y + (2 + s / 5) * y ^ 2

/-- The part of `distBound` that is even in `y`, as a polynomial in `z = y²`. -/
noncomputable def evenPart (s z : ℝ) : ℝ :=
  (1000 - 100 * s - 46 * s ^ 2 + (500 + 1267 * s - 473 * s ^ 2) * z
    + (-1655 + 1602 * s - 99 * s ^ 2) * z ^ 2 + (-1108 + 112 * s - 27 * s ^ 2) * z ^ 3) / 1000

/-- The part of `distBound` that is odd in `y`, divided by `y`. -/
noncomputable def oddPart (s z : ℝ) : ℝ :=
  (1000 + 300 * s - 286 * s ^ 2 + (-500 + 2209 * s - 557 * s ^ 2) * z
    + (-2243 + 608 * s + 222 * s ^ 2) * z ^ 2) / 1000

/-- Polynomial upper bound for `1 / r`. -/
noncomputable def distBound (s y : ℝ) : ℝ := evenPart s (y ^ 2) + y * oddPart s (y ^ 2)

/-- Polynomial upper bound for the area factor. -/
noncomputable def stretchBound (s z : ℝ) : ℝ :=
  (1000 + 200 * s - 238 * s ^ 2 + 2 * s ^ 3 + (-1000 + 900 * s - 403 * s ^ 2) * z
    + (-498 + 714 * s) * z ^ 2 - 302 * z ^ 3) / 1000

/-! ### The same polynomials as syntax -/

/-- `k · b ^ i · c ^ j`. -/
def term (k : ℤ) (b : PolyExpr) (i : ℕ) (d : PolyExpr) (j : ℕ) : PolyExpr :=
  mul (c k) (mul (pow b i) (pow d j))

/-- `1000 · 49⁵ · evenPart` at `s = S / 49`, `z = Z / 49`. -/
def evenExpr (S Z : PolyExpr) : PolyExpr := sum [
  term (1000 * 49 ^ 5) S 0 Z 0, term (-100 * 49 ^ 4) S 1 Z 0, term (-46 * 49 ^ 3) S 2 Z 0,
  term (500 * 49 ^ 4) S 0 Z 1, term (1267 * 49 ^ 3) S 1 Z 1, term (-473 * 49 ^ 2) S 2 Z 1,
  term (-1655 * 49 ^ 3) S 0 Z 2, term (1602 * 49 ^ 2) S 1 Z 2, term (-99 * 49) S 2 Z 2,
  term (-1108 * 49 ^ 2) S 0 Z 3, term (112 * 49) S 1 Z 3, term (-27) S 2 Z 3]

/-- `1000 · 49⁵ · y · oddPart` at `s = S / 49`, `y = Y / 7`. -/
def oddExpr (S Y : PolyExpr) : PolyExpr := sum [
  term (1000 * 7 ^ 9) S 0 Y 1, term (300 * 7 ^ 7) S 1 Y 1, term (-286 * 7 ^ 5) S 2 Y 1,
  term (-500 * 7 ^ 7) S 0 Y 3, term (2209 * 7 ^ 5) S 1 Y 3, term (-557 * 7 ^ 3) S 2 Y 3,
  term (-2243 * 7 ^ 5) S 0 Y 5, term (608 * 7 ^ 3) S 1 Y 5, term (222 * 7) S 2 Y 5]

/-- `1000 · 49³ · stretchBound` at `s = S / 49`, `z = Z / 49`. -/
def stretchExpr (S Z : PolyExpr) : PolyExpr := sum [
  term (1000 * 49 ^ 3) S 0 Z 0, term (200 * 49 ^ 2) S 1 Z 0, term (-238 * 49) S 2 Z 0,
  term 2 S 3 Z 0, term (-1000 * 49 ^ 2) S 0 Z 1, term (900 * 49) S 1 Z 1, term (-403) S 2 Z 1,
  term (-498 * 49) S 0 Z 2, term 714 S 1 Z 2, term (-302) S 0 Z 3]

/-- `25 · 49² · distSq`. -/
def distExpr (S Y : PolyExpr) : PolyExpr := sum [
  term (25 * 49 ^ 2) S 0 Y 0, term (5 * 49) S 1 Y 0, term 4 S 2 Y 0, term (-50 * 343) S 0 Y 1,
  term (-30 * 7) S 1 Y 1, term (50 * 49) S 0 Y 2, term 5 S 1 Y 2]

/-- `49 s` with `a = 5 x / 7`. -/
def sA : PolyExpr := mul (c 25) (pow x 2)

/-- `7 y` with `a = 5 x / 7` and `t = 2 y - 1`. -/
def yA : PolyExpr := mul (mul (c 5) x) (add (mul (c 2) y) (c (-1)))

/-- `1000 · 49⁵ · distBound`. -/
def boundExpr : PolyExpr := add (evenExpr sA (pow yA 2)) (oddExpr sA yA)

def distCert : PolyExpr :=
  add (mul (pow boundExpr 2) (distExpr sA yA)) (c (-((1000 * 49 ^ 5) ^ 2 * (25 * 49 ^ 2))))

/-- `49 s` with `s = 25 x / 49`. -/
def sB : PolyExpr := mul (c 25) x

/-- `49 z` with `z = s y`. -/
def zB : PolyExpr := mul sB y

def stretchCert : PolyExpr :=
  add (mul (c 625) (pow (stretchExpr sB zB) 2))
    (mul (c (-(10 ^ 6 * 49 ^ 2))) (mul (pow (add (c (5 * 49)) (mul (c (-2)) sB)) 2)
      (add (pow (add (c (5 * 49)) (mul (c 3) sB)) 2)
        (mul (c (-1)) (mul (add (c (50 * 49)) (mul (c 5) sB)) zB)))))

set_option maxRecDepth 100000 in
theorem check_bound : checkAll 7 12 boundExpr.coeffs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_stretch : checkAll 7 12 (stretchExpr sB zB).coeffs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_stretchCert : checkAll 7 12 stretchCert.coeffs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_dist : checkAll 15 14 distCert.coeffs = true := by decide +kernel

/-- `1000 · 49³ · (1000 · 49⁵)⁴` times `stretchBound (1 + evenPart)⁴`, with `x = t²`. -/
def meanExpr : PolyExpr :=
  mul (stretchExpr (mul (c 25) y) (mul (c 25) (mul x y)))
    (pow (add (c (1000 * 49 ^ 5)) (evenExpr (mul (c 25) y) (mul (c 25) (mul x y)))) 4)

/-- A common multiple of `1, 3, …, 31`. -/
def oddLcm : ℤ := 4512611027925

/-- `16` minus the mean, scaled. -/
def meanCert : List ℤ :=
  add1 [16 * (1000 * 49 ^ 3 * (1000 * 49 ^ 5) ^ 4) * oddLcm]
    (smul1 (-1) (meanFrom oddLcm 0 meanExpr.coeffs))

set_option maxRecDepth 100000 in
theorem check_dvd : dvdFrom oddLcm 0 meanExpr.coeffs = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_mean : checkAll 1 4 (outer meanCert) = true := by decide +kernel

end Penrose.TwoHoles

end
