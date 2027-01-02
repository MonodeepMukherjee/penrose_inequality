/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyCheck3

/-!
# The polynomial inequalities behind the theorem on two unequal holes

Units `S = 1`. The holes sit at `b` and `-b'` from their centre of mass, with `b = a (1 + δ)`,
`b' = a (1 - δ)`, `0 ≤ a ≤ 61 / 100` and `0 ≤ δ ≤ 2 / 5`; the nearer one is the heavier. With
`e = b b'`, the ellipsoid has half-axes `1 + 18 e / 25` along the axis and `1 - 9 e / 25`
across it.

Everything is scaled to the unit cube and to integer coefficients: `a = 61 u / 100`,
`δ = 2 v / 5`, `e = 3721 E / 250000` with `E = u² (25 - 4 v²)`. The axis coordinate on the unit
sphere is `t`.

* `lightTab`, `heavyTab`: polynomials in `(u t, u², v)` that bound `1 / r` for the two holes.
* `stretchTab`: a polynomial in `(E t², E)` that bounds the area factor.
* `meanCert`: `16` minus the mean over the sphere of the resulting bound for the area.

The kernel checks the inequalities with `PolyCheck3`. `UnequalHoles.lean` reads them. The
coefficients were found by linear programming and the trees by a search; the proof does not
depend on how they were found.
-/

@[expose] public section

namespace Penrose.UnequalHoles

open PolyCheck3 PolyCheck3.PolyExpr3

/-- Scale of `lightTab` and `heavyTab`. -/
def scale : ℤ := 6250000000

/-- Scale of `stretchTab`. -/
def stretchScale : ℤ := 3906250000

/-- Bound for `1 / r` at the lighter hole, by powers of `u t`, then `u²`, then `v`. -/
def lightTab : List (List (List ℤ)) :=
  [[[6250000000], [-325587500, -930250000, -320006000], [-28468750, 190706250, 545843750,
      -149493750], [11700000, -198981250, -326400000, 306700000], [43031250, 1675000,
      172262500, -164581250]],
    [[3812500000, 1525000000], [425589375, -1532121750, -1429980300, -299614920], [-262168750,
      -66618750, 1765018750, -31881250], [-125300000, 574737500, -1257100000, 301381250],
      [297925000, -719768750, 336212500, 187106250]],
    [[976762500, 2790750000, 960018000], [1432493750, -1597275000, -4471131250, 882906250],
      [-73050000, 1938068750, 1368581250, -824325000], [-860456250, -519712500, 72431250,
      306731250]],
    [[-1049787125, 2417347650, 2437775940, 521148376], [2109900000, -1785700000, -3221681250,
      -1351356250], [-435462500, 1819043750, 1257100000, -502837500], [-1251950000, 1169412500,
      -467768750, -6950000]],
    [[-1957087500, 1894212500, 4605881250, -782918750], [-535237500, -2580225000, -2060812500,
      -824325000], [3010962500, 1917075000, -766831250, -306731250]],
    [[-2019181250, 1795975000, 2193150000, 1018031250], [273287500, -3142743750, -1257100000,
      -502837500], [2923537500, 545187500, -467768750, -187106250]],
    [[810237500, 159218750, 2060812500, 824325000], [-3202293750, -1306587500, -261218750,
      306731250]],
    [[98031250, 1058912500, 1257100000, 502837500], [-2923537500, -1153175000, 467768750,
      187106250]],
    [[878387500, -490700000, 766831250, 306731250]],
    [[1227687500, -790156250, 467768750, 187106250]]]

/-- Bound for `1 / r` at the heavier hole. -/
def heavyTab : List (List (List ℤ)) :=
  [[[6250000000], [-325587500, 930250000, -320006000], [-24712500, -141037500, 246393750,
      -98600000], [4975000, 9750000, -55656250, 39687500]],
    [[3812500000, -1525000000], [425589375, 1532121750, -1429980300, 299614920], [-138787500,
      133743750, 266293750, -195243750]],
    [[976762500, -2790750000, 960018000], [1219325000, 477437500, -2264700000, 1021743750],
      [-159025000, 901775000, -336950000, -248325000]],
    [[-1049787125, -2417347650, 2437775940, -521148376], [984950000, -1491662500, -866718750,
      954968750]],
    [[-1734331250, -230681250, 2639043750, -1237237500], [274262500, -3109737500, 1824331250,
      347887500]],
    [[-964293750, 1783450000, 367206250, -728293750]],
    [[-49918750, 2561087500, -2060812500, 118968750]]]

/-- Bound for the area factor, by powers of `E t²`, then `E`. -/
def stretchTab : List (List ℤ) :=
  [[3906250000, 20930625, -223750, 25], [-62791875, 840625, -6675], [-503750, 12100], [-5325]]

/-- `6250000` times the half-axis along the axis. -/
def longAxis (E : PolyExpr3) : PolyExpr3 := add (c 6250000) (mul (c 66978) E)

/-- `6250000` times the half-axis across the axis. -/
def shortAxis (E : PolyExpr3) : PolyExpr3 := add (c 6250000) (mul (c (-33489)) E)

/-- `25 - 4 w²`. -/
def split (w : PolyExpr3) : PolyExpr3 := add (c 25) (mul (c (-4)) (sq w))

/-- `6250000² r²` in the variables `(u, v, t)`: `k = 1` for the lighter hole, `-1` for the heavier;
`j = ± 1` is the sign of the axis coordinate `j t`. -/
def distExpr (k j : ℤ) : PolyExpr3 :=
  add (mul (sq (shortAxis (mul (sq x) (split y)))) (add (c 1) (mul (c (-1)) (sq z))))
    (sq (add (mul (longAxis (mul (sq x) (split y))) (mul (c j) z))
      (mul (c (-762500)) (mul x (add (c 5) (mul (c (2 * k)) y))))))

/-- A table at `(j u t, u², v)`. -/
def boundExpr (T : List (List (List ℤ))) (j : ℤ) : PolyExpr3 :=
  subst3 (mul (c j) (mul x z)) (sq x) y T

/-- `bound² r² - 1`, scaled. -/
def distCert (T : List (List (List ℤ))) (k j : ℤ) : PolyExpr3 :=
  add (mul (sq (boundExpr T j)) (distExpr k j)) (c (-(scale ^ 2 * 6250000 ^ 2)))

/-- `stretchTab` at two expressions. -/
def stretchExpr (Z E : PolyExpr3) : PolyExpr3 := subst2 Z E stretchTab

/-- The square of `stretchTab` minus that of the area factor, scaled, in `(E / 25, t²)`. -/
def stretchCert : PolyExpr3 :=
  add (mul (c (6250000 ^ 4)) (sq (stretchExpr (mul (c 25) (mul x y)) (mul (c 25) x))))
    (mul (c (-stretchScale ^ 2)) (mul (sq (shortAxis (mul (c 25) x)))
      (add (mul (sq (longAxis (mul (c 25) x))) (add (c 1) (mul (c (-1)) y)))
        (mul (sq (shortAxis (mul (c 25) x))) y))))

/-- `10 · scale` times the bound for the conformal factor, with
`X = u t`, `Y = u²`, `Z = v`. -/
def factorExpr (X Y Z : PolyExpr3) : PolyExpr3 :=
  add (c (10 * scale)) (add (mul (add (c 5) (mul (c (-2)) Z)) (subst3 X Y Z lightTab))
    (mul (add (c 5) (mul (c 2) Z)) (subst3 (mul (c (-1)) X) Y Z heavyTab)))

/-- Bound for the area density, scaled, with `X = u t`, `Y = u²`, `Z = v`. -/
def densityExpr (X Y Z : PolyExpr3) : PolyExpr3 :=
  mul (mul (stretchExpr (mul (sq X) (split Z)) (mul Y (split Z))) (sq (factorExpr X Y Z)))
    (sq (factorExpr X Y Z))

/-- The density in the variables `(t, u, v)`. -/
def density : PolyExpr3 := densityExpr (mul x y) (sq y) z

/-- A common multiple of `1, 3, …, 49`. -/
def oddLcm : ℤ := 96845140757687397075

/-! ### The kernel runs the checks -/

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_light_pos : checkCube (distCert lightTab 1 1)
    (.c (.leaf 196 23 13 13) (.b (.b (.b (.a (.leaf 259 23 13 13) (.leaf 260 23 13 13))
    (.leaf 233 23 13 13)) (.leaf 222 23 13 13)) (.c (.a (.leaf 257 23 13 13) (.b
    (.leaf 271 23 13 13) (.leaf 271 23 13 13))) (.b (.leaf 244 23 13 13) (.b (.a
    (.leaf 281 23 13 13) (.leaf 285 23 13 13)) (.a (.leaf 281 23 13 13) (.a (.leaf 310 23 13 13)
    (.a (.leaf 338 23 13 13) (.a (.leaf 365 23 13 13) (.a (.leaf 392 23 13 13) (.a (.c
    (.leaf 440 23 13 13) (.leaf 441 23 13 13)) (.a (.c (.leaf 466 23 13 13)
    (.leaf 467 23 13 13)) (.b (.c (.leaf 478 23 13 13) (.leaf 479 23 13 13)) (.c
    (.leaf 478 23 13 13) (.leaf 479 23 13 13))))))))))))))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_light_neg : checkCube (distCert lightTab 1 (-1))
    (.c (.leaf 196 23 13 13) (.b (.c (.leaf 231 23 13 13) (.leaf 232 23 13 13)) (.b
    (.leaf 222 23 13 13) (.leaf 222 23 13 13)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_heavy_pos : checkCube (distCert heavyTab (-1) 1)
    (.c (.leaf 178 17 13 13) (.c (.leaf 195 17 13 13) (.b (.leaf 208 17 13 13)
    (.leaf 208 17 13 13)))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_heavy_neg : checkCube (distCert heavyTab (-1) (-1))
    (.c (.leaf 178 17 13 13) (.c (.leaf 195 17 13 13) (.leaf 196 17 13 13))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_light_bound_pos : checkCube (boundExpr lightTab 1)
    (.leaf 60 11 5 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_light_bound_neg : checkCube (boundExpr lightTab (-1))
    (.leaf 60 11 5 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_heavy_bound_pos : checkCube (boundExpr heavyTab 1)
    (.leaf 54 8 5 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_heavy_bound_neg : checkCube (boundExpr heavyTab (-1))
    (.leaf 54 8 5 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_stretch : checkCube (stretchExpr (mul (c 25) (mul x y)) (mul (c 25) x))
    (.leaf 43 1 5 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_stretchCert : checkCube stretchCert
    (.b (.leaf 182 1 9 7) (.leaf 183 1 9 7)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 100000000 in
theorem check_mean : checkMean density (16 * (stretchScale * (10 * scale) ^ 4)) oddLcm
    330 29 53 25 11 = true := by
  decide +kernel

end Penrose.UnequalHoles

end
