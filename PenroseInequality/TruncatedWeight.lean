/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A truncated weight that is superadditive

Let `d` satisfy `0 ≤ d` and `(1 + 2 d)⁴ = 2 (1 + d)⁴`; numerically `d ≈ 0.23336`.
Define `W d s = (1 + s)⁴` for `s ≥ d`, and `W d s = (1 + s + d)⁴ - (1 + d)⁴` for `s < d`.
Then `W d s ≤ (1 + s)⁴`, `W d 0 = 0`, and

  `W d s + W d t ≤ (1 + s + t)⁴`  for all `s, t ≥ 0`.

This is the pointwise lemma behind the superadditivity of the least enclosing area, with `ψ⁴`
replaced by `W (ψ - 1)`; see `docs/notes/superadditivity.md`, PROVED 1. Each case is a polynomial
inequality, checked in Lean from its expansion with nonnegative coefficients.
-/

@[expose] public section

namespace PenroseInequality.TruncatedWeight

/-- The truncated weight, with threshold `d`. -/
noncomputable def W (d s : ℝ) : ℝ :=
  if s < d then (1 + s + d) ^ 4 - (1 + d) ^ 4 else (1 + s) ^ 4

/-- Both arguments at least `d`. -/
lemma both_above (d a b : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    (1 + d + a) ^ 4 + (1 + d + b) ^ 4 ≤ (1 + (d + a) + (d + b)) ^ 4 := by
  linarith [mul_nonneg (mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 1)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 0)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 2)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 1)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg ha 2) (pow_nonneg hb 0)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 3)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 2)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 1)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 0)) (pow_nonneg hd 3),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 0)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg ha 1) (pow_nonneg hb 0)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 3)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 2)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 1)) (pow_nonneg hd 3),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 1)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 1)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 0)) (pow_nonneg hd 4),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 0)) (pow_nonneg hd 3),
    mul_nonneg (mul_nonneg (pow_nonneg ha 0) (pow_nonneg hb 0)) (pow_nonneg hd 2)]

/-- One argument below `d`, the other at least `d`; nonnegative coefficients. -/
lemma mixed (d s b : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    (1 + s + d) ^ 4 - (1 + d) ^ 4 + (1 + (d + b)) ^ 4 ≤ (1 + s + (d + b)) ^ 4 := by
  linarith [mul_nonneg (mul_nonneg (pow_nonneg hs 3) (pow_nonneg hb 1)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg hs 2) (pow_nonneg hb 2)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg hs 2) (pow_nonneg hb 1)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg hs 2) (pow_nonneg hb 1)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 3)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 2)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 2)) (pow_nonneg hd 0),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 1)) (pow_nonneg hd 2),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 1)) (pow_nonneg hd 1),
    mul_nonneg (mul_nonneg (pow_nonneg hs 1) (pow_nonneg hb 1)) (pow_nonneg hd 0)]

/-- Both arguments below `d`. Uses `h` for the constant term. -/
lemma both_below (d s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsd : s < d) (htd : t < d)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    (1 + s + d) ^ 4 - (1 + d) ^ 4 + ((1 + t + d) ^ 4 - (1 + d) ^ 4) ≤ (1 + s + t) ^ 4 := by
  have hu : 0 ≤ d - s := by linarith
  have hv : 0 ≤ d - t := by linarith
  have hw : 0 ≤ 1 + 2 * d - (d - s) - (d - t) := by linarith
  have huv : 0 ≤ (d - s) * (d - t) := mul_nonneg hu hv
  have h1 : 0 ≤ (d - s) * (d - t) * (1 + 2 * d) * (1 + 2 * d - (d - s) - (d - t)) :=
    mul_nonneg (mul_nonneg huv (by linarith)) hw
  have h2 : 0 ≤ ((d - s) * (d - t)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (d - s) * (d - t) * ((d - s) ^ 2 + (d - t) ^ 2) :=
    mul_nonneg huv (by positivity)
  have e : (1 + s + t) ^ 4 = (1 + (d - (d - s)) + (d - (d - t))) ^ 4 := by ring_nf
  rw [e]
  nlinarith [h1, h2, h3]

/-- The superadditivity of the truncated weight. -/
theorem W_add_le (d s t : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    W d s + W d t ≤ (1 + s + t) ^ 4 := by
  unfold W
  by_cases hsd : s < d <;> by_cases htd : t < d
  · simp only [hsd, htd, ite_true]
    exact both_below d s t hs ht hsd htd h
  · simp only [hsd, htd, ite_true, ite_false]
    have := mixed d s (t - d) hd hs (by linarith [not_lt.mp htd])
    rw [show d + (t - d) = t by ring] at this
    linarith
  · simp only [hsd, htd, ite_true, ite_false]
    have := mixed d t (s - d) hd ht (by linarith [not_lt.mp hsd])
    rw [show d + (s - d) = s by ring, show 1 + t + s = 1 + s + t by ring] at this
    linarith
  · simp only [hsd, htd, ite_false]
    have := both_above d (s - d) (t - d) hd (by linarith [not_lt.mp hsd])
      (by linarith [not_lt.mp htd]) h
    rw [show d + (s - d) = s by ring, show d + (t - d) = t by ring] at this
    have e : (1 + s) ^ 4 + (1 + t) ^ 4 ≤ (1 + s + t) ^ 4 := by
      have e2 : 1 + d + (s - d) = 1 + s := by ring
      have e3 : 1 + d + (t - d) = 1 + t := by ring
      rw [e2, e3] at this
      exact this
    linarith

/-- The threshold exists: `d = (r - 1) / (2 - r)` with `r = 2^(1/4)`, so `0 < d < 1`. -/
lemma root_exists :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4 := by
  set r : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) with hr
  have hr4 : r ^ 4 = 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hr1 : 1 < r := by
    rw [hr]; exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr2 : r < 2 := by nlinarith [hr4, sq_nonneg (r ^ 2 - 2), sq_nonneg r, hr1]
  have hr15 : r < 3 / 2 := by
    by_contra hc
    have hc' : 3 / 2 ≤ r := not_lt.mp hc
    nlinarith [hr4, hc', sq_nonneg r, mul_le_mul hc' hc' (by norm_num) (by linarith)]
  have h2r : (0 : ℝ) < 2 - r := by linarith
  refine ⟨(r - 1) / (2 - r), div_pos (by linarith) h2r, ?_, ?_⟩
  · rw [div_lt_one h2r]; linarith
  · have e1 : 1 + 2 * ((r - 1) / (2 - r)) = r / (2 - r) := by field_simp; ring
    have e2 : 1 + (r - 1) / (2 - r) = 1 / (2 - r) := by field_simp; ring
    rw [e1, e2, div_pow, div_pow]
    field_simp
    nlinarith [hr4]

/-- Below the threshold, `W d s ≤ (1 + s)⁴`, with equality at `s = d`. -/
lemma W_le_pow (d s : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (hsd : s ≤ d)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    (1 + s + d) ^ 4 - (1 + d) ^ 4 ≤ (1 + s) ^ 4 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ s = d - u := ⟨d - s, by linarith, by ring⟩
  have hud : u ≤ d := by linarith
  set A := (1 + 2 * d) ^ 2 + (1 + 2 * d) * (1 + d) + (1 + d) ^ 2 with hA
  have hK : 0 ≤ 4 * A - 6 * (2 + 3 * d) * u + 4 * u ^ 2 := by
    have : 6 * (2 + 3 * d) * u ≤ 6 * (2 + 3 * d) * d :=
      mul_le_mul_of_nonneg_left hud (by linarith)
    nlinarith [sq_nonneg u, hA, mul_nonneg hd.le hd.le]
  have key : (1 + (d - u) + d) ^ 4 - (1 + d) ^ 4 - (1 + (d - u)) ^ 4
      = -(d * u * (4 * A - 6 * (2 + 3 * d) * u + 4 * u ^ 2)) := by
    rw [hA]; linear_combination h
  have hprod : 0 ≤ d * u * (4 * A - 6 * (2 + 3 * d) * u + 4 * u ^ 2) :=
    mul_nonneg (mul_nonneg hd.le hu) hK
  linarith [key, hprod]

/-- `W d` is at most `(1 + s)⁴` everywhere on `s ≥ 0`. -/
lemma W_le (d s : ℝ) (hd : 0 < d) (hs : 0 ≤ s)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    W d s ≤ (1 + s) ^ 4 := by
  unfold W
  by_cases hsd : s < d
  · simp only [hsd, ite_true]
    exact W_le_pow d s hd hs hsd.le h
  · simp only [hsd, ite_false, le_refl]

/-- `W d` is nondecreasing on `s ≥ 0`. -/
lemma W_mono (d s t : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (hst : s ≤ t)
    (h : (1 + 2 * d) ^ 4 = 2 * (1 + d) ^ 4) :
    W d s ≤ W d t := by
  unfold W
  by_cases hsd : s < d <;> by_cases htd : t < d
  · simp only [hsd, htd, ite_true]
    have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + s + d ≤ 1 + t + d) 4
    linarith
  · simp only [hsd, htd, ite_true, ite_false]
    have h1 : (1 + s + d) ^ 4 ≤ (1 + 2 * d) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h2 : (1 + d) ^ 4 ≤ (1 + t) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  · exfalso; have := not_lt.mp hsd; linarith
  · simp only [hsd, htd, ite_false]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 4

end PenroseInequality.TruncatedWeight

end
