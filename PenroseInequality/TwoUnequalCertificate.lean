/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyPack
public import Mathlib.Analysis.Real.Sqrt

/-!
# The polynomial inequalities behind the theorem for two unequal holes

Units `S = 1`. The holes sit at `z₁` and `-z₂` on an axis, with the centre of mass at `0`, and
`v = z₁ z₂`. The ellipsoid has half-axes `1 + 7v/10` along the axis and `1 - 37v/100`
across it. At axis coordinate `t` of the unit sphere:

* `distPoly v z t` is an upper bound for the inverse distance to the hole at `z`;
* `stretchPoly v (t²)` is an upper bound for the area factor;
* `evenPoly + t (z₁ - z₂) oddPoly` is `1` plus the sum of the two bounds `distPoly`, weighted
  by the masses, as a polynomial in `t²`, `v` and `(z₁ - z₂)²`.

The kernel checks the inequalities with `PolyPack`. Every variable runs through an interval
`[a, b)`, written as `(a + b u) / (1 + u)` with `u ≥ 0`. The coefficients come from linear
programming (`scripts/two_unequal_holes.py`). How they were found does not matter to the proof.
-/

@[expose] public section

namespace Penrose.Unequal

open PolyCheck PolyCheck.PolyExpr3

/-- Squared distance from the hole at `z` to the ellipsoid. -/
noncomputable def distSq (v z t : ℝ) : ℝ :=
  (1 - 37 / 100 * v) ^ 2 * (1 - t ^ 2) + ((1 + 7 / 10 * v) * t - z) ^ 2

/-- Polynomial upper bound for the inverse distance. -/
noncomputable def distPoly (v z t : ℝ) : ℝ :=
  (10000 + 10000 * z * t - 5000 * z ^ 2 + 15000 * z ^ 2 * t ^ 2 - 15000 * z ^ 3 * t
    + 25000 * z ^ 3 * t ^ 3 + 3634 * z ^ 4 - 36808 * z ^ 4 * t ^ 2 + 42883 * z ^ 4 * t ^ 4
    + 17617 * z ^ 5 * t - 82739 * z ^ 5 * t ^ 3 + 73448 * z ^ 5 * t ^ 5 - 1411 * z ^ 6
    + 46886 * z ^ 6 * t ^ 2 - 143368 * z ^ 6 * t ^ 4 + 102273 * z ^ 6 * t ^ 6 - 8488 * z ^ 7 * t
    + 69535 * z ^ 7 * t ^ 3 - 133155 * z ^ 7 * t ^ 5 + 72515 * z ^ 7 * t ^ 7 - 728 * z ^ 8
    - 3850 * z ^ 8 * t ^ 2 + 8111 * z ^ 8 * t ^ 4 + 33383 * z ^ 8 * t ^ 6 - 38332 * z ^ 8 * t ^ 8
    + 3700 * v - 10700 * v * t ^ 2 + 18100 * v * z * t - 32100 * v * z * t ^ 3 - 5269 * v * z ^ 2
    + 63019 * v * z ^ 2 * t ^ 2 - 78041 * v * z ^ 2 * t ^ 4 - 35401 * v * z ^ 3 * t
    + 185636 * v * z ^ 3 * t ^ 3 - 174040 * v * z ^ 3 * t ^ 5 + 3038 * v * z ^ 4
    - 113628 * v * z ^ 4 * t ^ 2 + 378998 * v * z ^ 4 * t ^ 4 - 285429 * v * z ^ 4 * t ^ 6
    + 18541 * v * z ^ 5 * t - 183168 * v * z ^ 5 * t ^ 3 + 386689 * v * z ^ 5 * t ^ 5
    - 226250 * v * z ^ 5 * t ^ 7 + 896 * v * z ^ 6 + 1153 * v * z ^ 6 * t ^ 2
    + 10351 * v * z ^ 6 * t ^ 4 - 134676 * v * z ^ 6 * t ^ 6 + 125987 * v * z ^ 6 * t ^ 8
    + 1318 * v ^ 2 - 12819 * v ^ 2 * t ^ 2 + 16202 * v ^ 2 * t ^ 4 + 14801 * v ^ 2 * z * t
    - 82386 * v ^ 2 * z * t ^ 3 + 80588 * v ^ 2 * z * t ^ 5 - 1566 * v ^ 2 * z ^ 2
    + 63088 * v ^ 2 * z ^ 2 * t ^ 2 - 228269 * v ^ 2 * z ^ 2 * t ^ 4
    + 181119 * v ^ 2 * z ^ 2 * t ^ 6 - 9325 * v ^ 2 * z ^ 3 * t + 112070 * v ^ 2 * z ^ 3 * t ^ 3
    - 258062 * v ^ 2 * z ^ 3 * t ^ 5 + 160362 * v ^ 2 * z ^ 3 * t ^ 7 + 50 * v ^ 2 * z ^ 4
    + 4933 * v ^ 2 * z ^ 4 * t ^ 2 - 27483 * v ^ 2 * z ^ 4 * t ^ 4
    + 124218 * v ^ 2 * z ^ 4 * t ^ 6 - 104307 * v ^ 2 * z ^ 4 * t ^ 8) / 10000

/-- Polynomial upper bound for the area factor; `τ = t²`. -/
noncomputable def stretchPoly (v τ : ℝ) : ℝ :=
  (10000 + 3300 * v - 10700 * v * τ - 2588 * v ^ 2 + 9696 * v ^ 2 * τ - 5729 * v ^ 2 * τ ^ 2
    + 35 * v ^ 3 - 5383 * v ^ 3 * τ + 10070 * v ^ 3 * τ ^ 2 - 4708 * v ^ 3 * τ ^ 3) / 10000

/-- Part of the bound for the conformal factor that is even in `t`; `G = (z₁ - z₂)²`. -/
noncomputable def evenPoly (τ v G : ℝ) : ℝ :=
  (20000 - 1300 * v + 3634 * v * G - 1411 * v * G ^ 2 - 728 * v * G ^ 3 - 317 * v ^ 2
    - 1195 * v ^ 2 * G - 2744 * v ^ 2 * G ^ 2 + 61 * v ^ 3 - 1630 * v ^ 3 * G + 218 * v ^ 4
    + 4300 * τ * v - 36808 * τ * v * G + 46886 * τ * v * G ^ 2 - 3850 * τ * v * G ^ 3
    + 13392 * τ * v ^ 2 + 27030 * τ * v ^ 2 * G - 18097 * τ * v ^ 2 * G ^ 2 - 3654 * τ * v ^ 3
    - 14708 * τ * v ^ 3 * G + 2236 * τ * v ^ 4 + 42883 * τ ^ 2 * v * G
    - 143368 * τ ^ 2 * v * G ^ 2 + 8111 * τ ^ 2 * v * G ^ 3 - 18956 * τ ^ 2 * v ^ 2
    - 51106 * τ ^ 2 * v ^ 2 * G + 50906 * τ ^ 2 * v ^ 2 * G ^ 2 + 7361 * τ ^ 2 * v ^ 3
    + 52236 * τ ^ 2 * v ^ 3 * G - 9021 * τ ^ 2 * v ^ 4 + 102273 * τ ^ 3 * v * G ^ 2
    + 33383 * τ ^ 3 * v * G ^ 3 + 21390 * τ ^ 3 * v ^ 2 * G + 32239 * τ ^ 3 * v ^ 2 * G ^ 2
    - 2037 * τ ^ 3 * v ^ 3 - 79512 * τ ^ 3 * v ^ 3 * G + 22925 * τ ^ 3 * v ^ 4
    - 38332 * τ ^ 4 * v * G ^ 3 - 65673 * τ ^ 4 * v ^ 2 * G ^ 2 + 43662 * τ ^ 4 * v ^ 3 * G
    - 16652 * τ ^ 4 * v ^ 4) / 10000

/-- The odd part, divided by `t (z₁ - z₂)`. -/
noncomputable def oddPoly (τ v G : ℝ) : ℝ :=
  (- 15000 * v + 17617 * v * G - 8488 * v * G ^ 2 - 167 * v ^ 2 - 15411 * v ^ 2 * G
    + 2293 * v ^ 3 + 25000 * τ * v - 82739 * τ * v * G + 69535 * τ * v * G ^ 2
    + 20158 * τ * v ^ 2 + 94972 * τ * v ^ 2 * G - 45661 * τ * v ^ 3 + 73448 * τ ^ 2 * v * G
    - 133155 * τ ^ 2 * v * G ^ 2 - 27144 * τ ^ 2 * v ^ 2 - 145931 * τ ^ 2 * v ^ 2 * G
    + 115851 * τ ^ 2 * v ^ 3 + 72515 * τ ^ 3 * v * G ^ 2 + 63810 * τ ^ 3 * v ^ 2 * G
    - 74593 * τ ^ 3 * v ^ 3) / 10000

/-- `a + b u` and `k (1 + u)`, the numerator and denominator of a point of `[a / k, b / k)`. -/
def num (a b : ℤ) (u : PolyExpr3) : PolyExpr3 := add (c a) (mul (c b) u)

def den (k : ℤ) (u : PolyExpr3) : PolyExpr3 := mul (c k) (add (c 1) u)

/-! ### The bound for the inverse distance, at `v = ρ z²` -/

/-- The term `k v ^ i z ^ j t ^ l`, without denominators. -/
def dTerm (rn rd zn zd tn td : PolyExpr3) (k : ℤ) (i j l : ℕ) : PolyExpr3 :=
  mul (c k) (mul (mul (pow rn i) (pow rd (2 - i)))
    (mul (mul (pow zn (2 * i + j)) (pow zd (8 - 2 * i - j))) (mul (pow tn l) (pow td (8 - l)))))

/-- `10000 ρ_d² z_d⁸ t_d⁸ · distPoly (ρ z²) z t` at `ρ = rn / rd`, `z = zn / zd`, `t = tn / td`. -/
def distExpr (rn rd zn zd tn td : PolyExpr3) : PolyExpr3 := sum [
  dTerm rn rd zn zd tn td (10000) 0 0 0, dTerm rn rd zn zd tn td (10000) 0 1 1,
  dTerm rn rd zn zd tn td (-5000) 0 2 0, dTerm rn rd zn zd tn td (15000) 0 2 2,
  dTerm rn rd zn zd tn td (-15000) 0 3 1, dTerm rn rd zn zd tn td (25000) 0 3 3,
  dTerm rn rd zn zd tn td (3634) 0 4 0, dTerm rn rd zn zd tn td (-36808) 0 4 2,
  dTerm rn rd zn zd tn td (42883) 0 4 4, dTerm rn rd zn zd tn td (17617) 0 5 1,
  dTerm rn rd zn zd tn td (-82739) 0 5 3, dTerm rn rd zn zd tn td (73448) 0 5 5,
  dTerm rn rd zn zd tn td (-1411) 0 6 0, dTerm rn rd zn zd tn td (46886) 0 6 2,
  dTerm rn rd zn zd tn td (-143368) 0 6 4, dTerm rn rd zn zd tn td (102273) 0 6 6,
  dTerm rn rd zn zd tn td (-8488) 0 7 1, dTerm rn rd zn zd tn td (69535) 0 7 3,
  dTerm rn rd zn zd tn td (-133155) 0 7 5, dTerm rn rd zn zd tn td (72515) 0 7 7,
  dTerm rn rd zn zd tn td (-728) 0 8 0, dTerm rn rd zn zd tn td (-3850) 0 8 2,
  dTerm rn rd zn zd tn td (8111) 0 8 4, dTerm rn rd zn zd tn td (33383) 0 8 6,
  dTerm rn rd zn zd tn td (-38332) 0 8 8, dTerm rn rd zn zd tn td (3700) 1 0 0,
  dTerm rn rd zn zd tn td (-10700) 1 0 2, dTerm rn rd zn zd tn td (18100) 1 1 1,
  dTerm rn rd zn zd tn td (-32100) 1 1 3, dTerm rn rd zn zd tn td (-5269) 1 2 0,
  dTerm rn rd zn zd tn td (63019) 1 2 2, dTerm rn rd zn zd tn td (-78041) 1 2 4,
  dTerm rn rd zn zd tn td (-35401) 1 3 1, dTerm rn rd zn zd tn td (185636) 1 3 3,
  dTerm rn rd zn zd tn td (-174040) 1 3 5, dTerm rn rd zn zd tn td (3038) 1 4 0,
  dTerm rn rd zn zd tn td (-113628) 1 4 2, dTerm rn rd zn zd tn td (378998) 1 4 4,
  dTerm rn rd zn zd tn td (-285429) 1 4 6, dTerm rn rd zn zd tn td (18541) 1 5 1,
  dTerm rn rd zn zd tn td (-183168) 1 5 3, dTerm rn rd zn zd tn td (386689) 1 5 5,
  dTerm rn rd zn zd tn td (-226250) 1 5 7, dTerm rn rd zn zd tn td (896) 1 6 0,
  dTerm rn rd zn zd tn td (1153) 1 6 2, dTerm rn rd zn zd tn td (10351) 1 6 4,
  dTerm rn rd zn zd tn td (-134676) 1 6 6, dTerm rn rd zn zd tn td (125987) 1 6 8,
  dTerm rn rd zn zd tn td (1318) 2 0 0, dTerm rn rd zn zd tn td (-12819) 2 0 2,
  dTerm rn rd zn zd tn td (16202) 2 0 4, dTerm rn rd zn zd tn td (14801) 2 1 1,
  dTerm rn rd zn zd tn td (-82386) 2 1 3, dTerm rn rd zn zd tn td (80588) 2 1 5,
  dTerm rn rd zn zd tn td (-1566) 2 2 0, dTerm rn rd zn zd tn td (63088) 2 2 2,
  dTerm rn rd zn zd tn td (-228269) 2 2 4, dTerm rn rd zn zd tn td (181119) 2 2 6,
  dTerm rn rd zn zd tn td (-9325) 2 3 1, dTerm rn rd zn zd tn td (112070) 2 3 3,
  dTerm rn rd zn zd tn td (-258062) 2 3 5, dTerm rn rd zn zd tn td (160362) 2 3 7,
  dTerm rn rd zn zd tn td (50) 2 4 0, dTerm rn rd zn zd tn td (4933) 2 4 2,
  dTerm rn rd zn zd tn td (-27483) 2 4 4, dTerm rn rd zn zd tn td (124218) 2 4 6,
  dTerm rn rd zn zd tn td (-104307) 2 4 8]

/-- `(100 ρ_d z_d² t_d)² · distSq`. -/
def sqExpr (rn rd zn zd tn td : PolyExpr3) : PolyExpr3 :=
  add (mul (pow (add (mul (c 100) (mul rd (pow zd 2))) (mul (c (-37)) (mul rn (pow zn 2)))) 2)
      (add (pow td 2) (mul (c (-1)) (pow tn 2))))
    (pow (add (mul (add (mul (c 100) (mul rd (pow zd 2))) (mul (c 70) (mul rn (pow zn 2)))) tn)
      (mul (c (-100)) (mul rd (mul zd (mul zn td))))) 2)

/-- `distPoly² · distSq - 1`, scaled. -/
def distCert (rn rd zn zd tn td : PolyExpr3) : PolyExpr3 :=
  add (mul (pow (distExpr rn rd zn zd tn td) 2) (sqExpr rn rd zn zd tn td))
    (mul (c (-1)) (mul (pow (mul (c 10000) (mul (pow rd 2) (mul (pow zd 8) (pow td 8)))) 2)
      (pow (mul (c 100) (mul rd (mul (pow zd 2) td))) 2)))

/-- Both checks for `20 ρ` in `[r, r')`, `1000 z` in `[z, z')` and `1000 t` in `[t, t')`. -/
def boxCheck (r r' z z' t t' : ℤ) : Bool :=
  packed 640 19 21 7 (distExpr (num r r' w) (den 20 w) (num z z' x) (den 1000 x) (num t t' y)
    (den 1000 y)) &&
  packed 640 19 21 7 (distCert (num r r' w) (den 20 w) (num z z' x) (den 1000 x) (num t t' y)
    (den 1000 y))

theorem check_box0 : boxCheck 10 11 0 814 (-1000) 0 = true := by decide +kernel
theorem check_box1 : boxCheck 10 11 0 407 0 1001 = true := by decide +kernel
theorem check_box2 : boxCheck 10 11 407 814 0 500 = true := by decide +kernel
theorem check_box3 : boxCheck 10 11 407 814 500 750 = true := by decide +kernel
theorem check_box4 : boxCheck 10 11 407 814 750 1001 = true := by decide +kernel
theorem check_box5 : boxCheck 11 12 0 788 (-1000) 0 = true := by decide +kernel
theorem check_box6 : boxCheck 11 12 0 788 0 500 = true := by decide +kernel
theorem check_box7 : boxCheck 11 12 0 788 500 1001 = true := by decide +kernel
theorem check_box8 : boxCheck 12 14 0 763 (-1000) 0 = true := by decide +kernel
theorem check_box9 : boxCheck 12 14 0 763 0 500 = true := by decide +kernel
theorem check_box10 : boxCheck 12 14 0 763 500 1001 = true := by decide +kernel
theorem check_box11 : boxCheck 14 17 0 718 (-1000) 0 = true := by decide +kernel
theorem check_box12 : boxCheck 14 17 0 718 0 500 = true := by decide +kernel
theorem check_box13 : boxCheck 14 17 0 718 500 1001 = true := by decide +kernel
theorem check_box14 : boxCheck 17 20 0 660 (-1000) 0 = true := by decide +kernel
theorem check_box15 : boxCheck 17 20 0 660 0 500 = true := by decide +kernel
theorem check_box16 : boxCheck 17 20 0 660 500 1001 = true := by decide +kernel
theorem check_box17 : boxCheck 20 25 0 611 (-1000) 0 = true := by decide +kernel
theorem check_box18 : boxCheck 20 25 0 611 0 500 = true := by decide +kernel
theorem check_box19 : boxCheck 20 25 0 611 500 1001 = true := by decide +kernel
theorem check_box20 : boxCheck 25 32 0 543 (-1000) 0 = true := by decide +kernel
theorem check_box21 : boxCheck 25 32 0 543 0 500 = true := by decide +kernel
theorem check_box22 : boxCheck 25 32 0 543 500 1001 = true := by decide +kernel
theorem check_box23 : boxCheck 32 41 0 235 (-1000) 1001 = true := by decide +kernel
theorem check_box24 : boxCheck 32 41 235 470 (-1000) 0 = true := by decide +kernel
theorem check_box25 : boxCheck 32 41 235 470 0 500 = true := by decide +kernel
theorem check_box26 : boxCheck 32 41 235 470 500 750 = true := by decide +kernel
theorem check_box27 : boxCheck 32 41 235 470 750 1001 = true := by decide +kernel

/-! ### The area factor, and the mean over the sphere

Lists are polynomials in `τ = t²` whose coefficients are polynomials in `v` and `h`. -/

/-- A term in `v` and `h`, without denominators. -/
def mTerm (vn vd hn hd : PolyExpr3) (k : ℤ) (a a' b b' : ℕ) : PolyExpr3 :=
  mul (c k) (mul (mul (pow vn a) (pow vd a')) (mul (pow hn b) (pow hd b')))

/-- `10000 v_d³ · stretchPoly`, as a polynomial in `τ`. -/
def stretchList (vn vd : PolyExpr3) : List PolyExpr3 := [
  sum [
    mul (c (10000)) (mul (pow vn 0) (pow vd 3)), mul (c (3300)) (mul (pow vn 1) (pow vd 2)),
    mul (c (-2588)) (mul (pow vn 2) (pow vd 1)), mul (c (35)) (mul (pow vn 3) (pow vd 0))],
  sum [
    mul (c (-10700)) (mul (pow vn 1) (pow vd 2)), mul (c (9696)) (mul (pow vn 2) (pow vd 1)),
    mul (c (-5383)) (mul (pow vn 3) (pow vd 0))],
  sum [
    mul (c (-5729)) (mul (pow vn 2) (pow vd 1)), mul (c (10070)) (mul (pow vn 3) (pow vd 0))],
  sum [
    mul (c (-4708)) (mul (pow vn 3) (pow vd 0))]]

/-- `10000 v_d⁴ h_d³ · evenPoly` at `G = v h`, as a polynomial in `τ`. -/
def evenList (vn vd hn hd : PolyExpr3) : List PolyExpr3 := [
  sum [
    mTerm vn vd hn hd (20000) 0 4 0 3, mTerm vn vd hn hd (-1300) 1 3 0 3,
    mTerm vn vd hn hd (3634) 2 2 1 2, mTerm vn vd hn hd (-1411) 3 1 2 1,
    mTerm vn vd hn hd (-728) 4 0 3 0, mTerm vn vd hn hd (-317) 2 2 0 3,
    mTerm vn vd hn hd (-1195) 3 1 1 2, mTerm vn vd hn hd (-2744) 4 0 2 1,
    mTerm vn vd hn hd (61) 3 1 0 3, mTerm vn vd hn hd (-1630) 4 0 1 2,
    mTerm vn vd hn hd (218) 4 0 0 3],
  sum [
    mTerm vn vd hn hd (4300) 1 3 0 3, mTerm vn vd hn hd (-36808) 2 2 1 2,
    mTerm vn vd hn hd (46886) 3 1 2 1, mTerm vn vd hn hd (-3850) 4 0 3 0,
    mTerm vn vd hn hd (13392) 2 2 0 3, mTerm vn vd hn hd (27030) 3 1 1 2,
    mTerm vn vd hn hd (-18097) 4 0 2 1, mTerm vn vd hn hd (-3654) 3 1 0 3,
    mTerm vn vd hn hd (-14708) 4 0 1 2, mTerm vn vd hn hd (2236) 4 0 0 3],
  sum [
    mTerm vn vd hn hd (42883) 2 2 1 2, mTerm vn vd hn hd (-143368) 3 1 2 1,
    mTerm vn vd hn hd (8111) 4 0 3 0, mTerm vn vd hn hd (-18956) 2 2 0 3,
    mTerm vn vd hn hd (-51106) 3 1 1 2, mTerm vn vd hn hd (50906) 4 0 2 1,
    mTerm vn vd hn hd (7361) 3 1 0 3, mTerm vn vd hn hd (52236) 4 0 1 2,
    mTerm vn vd hn hd (-9021) 4 0 0 3],
  sum [
    mTerm vn vd hn hd (102273) 3 1 2 1, mTerm vn vd hn hd (33383) 4 0 3 0,
    mTerm vn vd hn hd (21390) 3 1 1 2, mTerm vn vd hn hd (32239) 4 0 2 1,
    mTerm vn vd hn hd (-2037) 3 1 0 3, mTerm vn vd hn hd (-79512) 4 0 1 2,
    mTerm vn vd hn hd (22925) 4 0 0 3],
  sum [
    mTerm vn vd hn hd (-38332) 4 0 3 0, mTerm vn vd hn hd (-65673) 4 0 2 1,
    mTerm vn vd hn hd (43662) 4 0 1 2, mTerm vn vd hn hd (-16652) 4 0 0 3]]

/-- `10000 v_d³ h_d² · oddPoly` at `G = v h`, as a polynomial in `τ`. -/
def oddList (vn vd hn hd : PolyExpr3) : List PolyExpr3 := [
  sum [
    mTerm vn vd hn hd (-15000) 1 2 0 2, mTerm vn vd hn hd (17617) 2 1 1 1,
    mTerm vn vd hn hd (-8488) 3 0 2 0, mTerm vn vd hn hd (-167) 2 1 0 2,
    mTerm vn vd hn hd (-15411) 3 0 1 1, mTerm vn vd hn hd (2293) 3 0 0 2],
  sum [
    mTerm vn vd hn hd (25000) 1 2 0 2, mTerm vn vd hn hd (-82739) 2 1 1 1,
    mTerm vn vd hn hd (69535) 3 0 2 0, mTerm vn vd hn hd (20158) 2 1 0 2,
    mTerm vn vd hn hd (94972) 3 0 1 1, mTerm vn vd hn hd (-45661) 3 0 0 2],
  sum [
    mTerm vn vd hn hd (73448) 2 1 1 1, mTerm vn vd hn hd (-133155) 3 0 2 0,
    mTerm vn vd hn hd (-27144) 2 1 0 2, mTerm vn vd hn hd (-145931) 3 0 1 1,
    mTerm vn vd hn hd (115851) 3 0 0 2],
  sum [
    mTerm vn vd hn hd (72515) 3 0 2 0, mTerm vn vd hn hd (63810) 3 0 1 1,
    mTerm vn vd hn hd (-74593) 3 0 0 2]]

def addL : List PolyExpr3 → List PolyExpr3 → List PolyExpr3
  | [], q => q
  | e :: p, [] => e :: p
  | e :: p, f :: q => add e f :: addL p q

def mulL : List PolyExpr3 → List PolyExpr3 → List PolyExpr3
  | [], _ => []
  | e :: p, q => addL (q.map (mul e)) (c 0 :: mulL p q)

/-- `L` times the mean over the sphere, if `τ ^ j` stands for `⟪e, ω⟫ ^ (2 (j + k))`. -/
def meanL (L : ℤ) : ℕ → List PolyExpr3 → PolyExpr3
  | _, [] => c 0
  | k, e :: p => add (mul (c (L / (2 * k + 1))) e) (meanL L (k + 1) p)

/-- The value at `τ`, for the two expressions `tn / td = τ`. -/
def horner (tn td : PolyExpr3) : List PolyExpr3 → PolyExpr3
  | [] => c 0
  | e :: p => add (mul (pow td p.length) e) (mul tn (horner tn td p))

/-- `v` runs through `[0, 149 / 400)`. -/
def vn : PolyExpr3 := num 0 149 x

def vd : PolyExpr3 := den 400 x

/-- `h` runs through `[0, 51 / 100)`. -/
def hn : PolyExpr3 := num 0 51 y

def hd : PolyExpr3 := den 100 y

/-- `1000 τ` runs through `[a, b)`. -/
def stretchE (a b : ℤ) : PolyExpr3 := horner (num a b w) (den 1000 w) (stretchList vn vd)

/-- `stretchPoly² - B² (A² (1 - τ) + B² τ)`, scaled. -/
def stretchCert (a b : ℤ) : PolyExpr3 :=
  add (mul (c (100 ^ 4)) (pow (stretchE a b) 2)) (mul (c (-(10000 ^ 2)))
    (mul (mul (pow vd 2) (pow (den 1000 w) 5))
      (mul (pow (add (mul (c 100) vd) (mul (c (-37)) vn)) 2)
        (add (mul (pow (add (mul (c 100) vd) (mul (c 70) vn)) 2)
            (add (den 1000 w) (mul (c (-1)) (num a b w))))
          (mul (pow (add (mul (c 100) vd) (mul (c (-37)) vn)) 2) (num a b w))))))

def stretchCheck (a b : ℤ) : Bool :=
  packed 640 2 8 9 (stretchE a b) && packed 640 2 8 9 (stretchCert a b)

theorem check_stretch0 : stretchCheck 0 250 = true := by decide +kernel
theorem check_stretch1 : stretchCheck 250 500 = true := by decide +kernel
theorem check_stretch2 : stretchCheck 500 750 = true := by decide +kernel
theorem check_stretch3 : stretchCheck 750 1001 = true := by decide +kernel

def evenSq : List PolyExpr3 := mulL (evenList vn vd hn hd) (evenList vn vd hn hd)

/-- The square of the odd part, on the scale of `evenSq`. -/
def oddSq : List PolyExpr3 :=
  c 0 :: (mulL (oddList vn vd hn hd) (oddList vn vd hn hd)).map
    (mul (mul (mul vn vd) (mul hn hd)))

/-- `stretchPoly (E⁴ + 6 E² o² + o⁴)`, where `E` and `o` are the even and the odd part. -/
def meanList : List PolyExpr3 :=
  mulL (stretchList vn vd) (addL (mulL evenSq evenSq)
    (addL ((mulL evenSq oddSq).map (mul (c 6))) (mulL oddSq oddSq)))

/-- A common multiple of `1, 3, …, 39`. -/
def oddLcm : ℤ := 166966608033225

/-- `16` minus the mean, scaled. -/
def meanCert : PolyExpr3 :=
  add (mul (c (16 * 10000 ^ 5 * oddLcm)) (mul (pow vd 19) (pow hd 12)))
    (mul (c (-1)) (meanL oddLcm 0 meanList))

theorem check_mean : packed 960 13 20 1 meanCert = true := by decide +kernel

end Penrose.Unequal

end
