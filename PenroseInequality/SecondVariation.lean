/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Tactic

/-!
# Second variation near Schwarzschild

Perturb the conformal factor of Schwarzschild by a harmonic `ε Y / r^(l+1)`, with `Y` a
spherical harmonic of degree `l ≥ 1`, and move the throat to `r = S (1 + η Y)`. The mass does
not change. To second order, with `Y` of mean square `1`, the area changes by `4π S² q`, where
`q = 8 (l² + l + 1) η² - 16 (2l + 1) η ε + 24 ε²`.

The expansion itself is derived in `docs/WRITEUP.md` and checked in
`scripts/second_variation.py`; its calculus is in
`PenroseInequality.SecondVariationExpansion`. This file proves what follows from `q`.
-/

@[expose] public section

namespace Penrose

/-- Second-order area change of the displaced throat, in units of `4π S²`. -/
def throatVariation (l η ε : ℝ) : ℝ :=
  8 * (l ^ 2 + l + 1) * η ^ 2 - 16 * (2 * l + 1) * η * ε + 24 * ε ^ 2

/-- The displacement that minimizes the area. -/
noncomputable def optimalShift (l ε : ℝ) : ℝ := (2 * l + 1) * ε / (l ^ 2 + l + 1)

/-- Completing the square: the least second-order change is
`-8 ε² (l - 1) (l + 2) / (l² + l + 1)`. -/
theorem throatVariation_eq (l η ε : ℝ) :
    throatVariation l η ε = 8 * (l ^ 2 + l + 1) * (η - optimalShift l ε) ^ 2
      - 8 * ε ^ 2 * ((l - 1) * (l + 2)) / (l ^ 2 + l + 1) := by
  have h : l ^ 2 + l + 1 ≠ 0 := by nlinarith [sq_nonneg (l + 1 / 2)]
  have h' : l * (l + 1) + 1 ≠ 0 := by
    intro h0
    exact h (by linarith)
  rw [throatVariation, optimalShift]
  field_simp
  ring

/-- For `l ≥ 1` some displacement does not increase the area, to second order. -/
theorem throatVariation_optimal_nonpos {l : ℝ} (hl : 1 ≤ l) (ε : ℝ) :
    throatVariation l (optimalShift l ε) ε ≤ 0 := by
  rw [throatVariation_eq, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub, neg_nonpos]
  have h1 : 0 ≤ l - 1 := by linarith
  have h2 : 0 ≤ l + 2 := by linarith
  have h3 : 0 < l ^ 2 + l + 1 := by positivity
  positivity

/-- For `l ≥ 2` the decrease is strict: the inequality is strict to second order. -/
theorem throatVariation_optimal_neg {l ε : ℝ} (hl : 1 < l) (hε : ε ≠ 0) :
    throatVariation l (optimalShift l ε) ε < 0 := by
  rw [throatVariation_eq, sub_self, zero_pow two_ne_zero, mul_zero, zero_sub, neg_lt_zero]
  have h1 : 0 < l - 1 := by linarith
  have h2 : 0 < l + 2 := by linarith
  have h3 : 0 < l ^ 2 + l + 1 := by positivity
  positivity

/-- For `l = 1`, a translation, the least area does not change to second order. -/
theorem throatVariation_optimal_one (ε : ℝ) :
    throatVariation 1 (optimalShift 1 ε) ε = 0 := by
  rw [throatVariation_eq]
  norm_num

/-- Leaving the sphere in place (`η = 0`) increases the area, so the sphere itself is not
enough to prove the inequality. -/
theorem throatVariation_zero_pos (l : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 < throatVariation l 0 ε := by
  have h : throatVariation l 0 ε = 24 * ε ^ 2 := by
    rw [throatVariation]
    ring
  rw [h]
  positivity

end Penrose

end
