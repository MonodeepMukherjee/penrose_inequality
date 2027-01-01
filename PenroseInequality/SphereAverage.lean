/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averages of inverse powers of the distance to an outside charge

On a sphere of radius `r` the squared distance to a charge at distance `D > r` from the centre is
`D² + r² - 2Drt`, with `t` the cosine of the angle. We integrate its inverse powers over `[-1, 1]`
and bound the integral of `(a + b / distance)⁴`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set

/-- The distance as a function of the cosine. -/
noncomputable def chordDist (D r t : ℝ) : ℝ := √(D ^ 2 + r ^ 2 - 2 * D * r * t)

variable {D r : ℝ}

theorem chord_sq_pos (hr : 0 < r) (hD : r < D) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < D ^ 2 + r ^ 2 - 2 * D * r * t := by
  have h1 : 0 < (D - r) ^ 2 := by
    have : 0 < D - r := by linarith
    positivity
  nlinarith [mul_le_mul_of_nonneg_left ht.2 (by have := hr.trans hD; positivity : 0 ≤ 2 * D * r)]

theorem chordDist_pos (hr : 0 < r) (hD : r < D) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < chordDist D r t := sqrt_pos.2 (chord_sq_pos hr hD ht)

theorem chordDist_sq (hr : 0 < r) (hD : r < D) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    chordDist D r t ^ 2 = D ^ 2 + r ^ 2 - 2 * D * r * t := sq_sqrt (chord_sq_pos hr hD ht).le

theorem chordDist_one (hD : r < D) : chordDist D r 1 = D - r := by
  rw [chordDist, show D ^ 2 + r ^ 2 - 2 * D * r * 1 = (D - r) ^ 2 by ring,
    sqrt_sq (by linarith)]

theorem chordDist_neg_one (hr : 0 < r) (hD : r < D) : chordDist D r (-1) = D + r := by
  rw [chordDist, show D ^ 2 + r ^ 2 - 2 * D * r * -1 = (D + r) ^ 2 by ring,
    sqrt_sq (by linarith)]

theorem hasDerivAt_chordDist (hr : 0 < r) (hD : r < D) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (chordDist D r) (-(D * r) / chordDist D r t) t := by
  have h1 : HasDerivAt (fun t : ℝ => D ^ 2 + r ^ 2 - 2 * D * r * t) (-(2 * D * r)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * D * r)).const_sub (D ^ 2 + r ^ 2)
  refine (h1.sqrt (chord_sq_pos hr hD ht).ne').congr_deriv ?_
  rw [← chordDist]
  have := chordDist_pos hr hD ht
  field_simp

theorem continuousOn_inv_chordDist (hr : 0 < r) (hD : r < D) :
    ContinuousOn (fun t => (chordDist D r t)⁻¹) (Icc (-1) 1) := by
  refine ContinuousOn.inv₀ ?_ fun t ht => (chordDist_pos hr hD ht).ne'
  unfold chordDist
  fun_prop

theorem intervalIntegrable_inv_pow (hr : 0 < r) (hD : r < D) (n : ℕ) :
    IntervalIntegrable (fun t => (chordDist D r t)⁻¹ ^ n) volume (-1) 1 :=
  ((continuousOn_inv_chordDist hr hD).pow n).intervalIntegrable_of_Icc (by norm_num)

theorem integral_inv_one (hr : 0 < r) (hD : r < D) :
    ∫ t in (-1 : ℝ)..1, (chordDist D r t)⁻¹ ^ 1 = 2 / D := by
  have hD0 : 0 < D := hr.trans hD
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -chordDist D r t / (D * r)) (fun t ht => ?_)
    (intervalIntegrable_inv_pow hr hD 1), chordDist_one hD, chordDist_neg_one hr hD]
  · field_simp
    ring
  · rw [uIcc_of_le (by norm_num)] at ht
    refine ((hasDerivAt_chordDist hr hD ht).fun_neg.div_const _).congr_deriv ?_
    have := chordDist_pos hr hD ht
    field_simp

theorem integral_inv_three (hr : 0 < r) (hD : r < D) :
    ∫ t in (-1 : ℝ)..1, (chordDist D r t)⁻¹ ^ 3 = 2 / (D * (D ^ 2 - r ^ 2)) := by
  have hD0 : 0 < D := hr.trans hD
  have h1 : 0 < D - r := by linarith
  have h2 : D ^ 2 - r ^ 2 = (D - r) * (D + r) := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (chordDist D r t)⁻¹ / (D * r)) (fun t ht => ?_)
    (intervalIntegrable_inv_pow hr hD 3), chordDist_one hD, chordDist_neg_one hr hD, h2]
  · field_simp
    ring
  · rw [uIcc_of_le (by norm_num)] at ht
    have := chordDist_pos hr hD ht
    refine (((hasDerivAt_chordDist hr hD ht).fun_inv this.ne').div_const _).congr_deriv ?_
    field_simp

theorem integral_inv_four (hr : 0 < r) (hD : r < D) :
    ∫ t in (-1 : ℝ)..1, (chordDist D r t)⁻¹ ^ 4 = 2 / (D ^ 2 - r ^ 2) ^ 2 := by
  have hD0 : 0 < D := hr.trans hD
  have h1 : 0 < D - r := by linarith
  have h2 : D ^ 2 - r ^ 2 = (D - r) * (D + r) := by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (chordDist D r t ^ 2)⁻¹ / (2 * (D * r))) (fun t ht => ?_)
    (intervalIntegrable_inv_pow hr hD 4), chordDist_one hD, chordDist_neg_one hr hD, h2]
  · field_simp
    ring
  · rw [uIcc_of_le (by norm_num)] at ht
    have := chordDist_pos hr hD ht
    refine ((((hasDerivAt_chordDist hr hD ht).fun_pow 2).fun_inv
      (by positivity)).div_const _).congr_deriv ?_
    push_cast
    field_simp

/-- `log ((1 + z) / (1 - z)) ≤ 2 z (1 + z² / (3 (1 - z²)))`. -/
theorem log_ratio_le {z : ℝ} (hz : 0 < z) (hz1 : z < 1) :
    log (1 + z) - log (1 - z) ≤ 2 * z * (1 + z ^ 2 / (3 * (1 - z ^ 2))) := by
  have hw : 0 < 1 - z ^ 2 := by nlinarith
  have hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < 1 - z * t := fun t ht => by nlinarith [ht.2]
  have hc : ContinuousOn (fun t => z / (1 - z * t)) (Icc (-1) 1) :=
    continuousOn_const.div (by fun_prop) fun t ht => (hpos t ht).ne'
  have h1 : ∫ t in (-1 : ℝ)..1, z / (1 - z * t) = log (1 + z) - log (1 - z) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -log (1 - z * t))
      (fun t ht => ?_) (hc.intervalIntegrable_of_Icc (by norm_num))]
    · rw [mul_one, mul_neg_one, sub_neg_eq_add]
      ring_nf
    · rw [uIcc_of_le (by norm_num)] at ht
      have h2 : HasDerivAt (fun t : ℝ => 1 - z * t) (-z) t := by
        simpa using ((hasDerivAt_id' t).const_mul z).const_sub 1
      refine (h2.log (hpos t ht).ne').fun_neg.congr_deriv ?_
      ring
  have h2 : ∫ t in (-1 : ℝ)..1, z * ((1 + z * t) * (1 + z ^ 2 * t ^ 2 / (1 - z ^ 2)))
      = 2 * z * (1 + z ^ 2 / (3 * (1 - z ^ 2))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => z * (t + z / 2 * t ^ 2
      + z ^ 2 / (1 - z ^ 2) * (t ^ 3 / 3 + z * t ^ 4 / 4))) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · field_simp
      ring
    · refine (((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).const_mul (z / 2))).fun_add
        ((((hasDerivAt_pow 3 t).div_const 3).fun_add
          (((hasDerivAt_pow 4 t).const_mul z).div_const 4)).const_mul
            (z ^ 2 / (1 - z ^ 2)))).const_mul z |>.congr_deriv ?_
      push_cast
      ring
  rw [← h1, ← h2]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hc.intervalIntegrable_of_Icc (by norm_num))
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have h3 := hpos t ht
  have h4 : 0 < 1 + z * t := by nlinarith [ht.1]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ hz.le
  rw [div_le_iff₀ h3]
  have e : (1 + z * t) * (1 + z ^ 2 * t ^ 2 / (1 - z ^ 2)) * (1 - z * t) - 1
      = z ^ 4 * t ^ 2 * (1 - t ^ 2) / (1 - z ^ 2) := by
    field_simp
    ring
  have h5 : 0 ≤ z ^ 4 * t ^ 2 * (1 - t ^ 2) / (1 - z ^ 2) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) hw.le
  linarith

theorem integral_inv_two_le (hr : 0 < r) (hD : r < D) :
    ∫ t in (-1 : ℝ)..1, (chordDist D r t)⁻¹ ^ 2
      ≤ 2 / D ^ 2 * (1 + (r / D) ^ 2 / (3 * (1 - (r / D) ^ 2))) := by
  have hD0 : 0 < D := hr.trans hD
  have h1 : 0 < D - r := by linarith
  have hz : 0 < r / D := by positivity
  have hz1 : r / D < 1 := (div_lt_one hD0).2 hD
  have e1 : D + r = D * (1 + r / D) := by field_simp
  have e2 : D - r = D * (1 - r / D) := by field_simp
  have h3 := log_ratio_le hz hz1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -log (chordDist D r t) / (D * r)) (fun t ht => ?_)
    (intervalIntegrable_inv_pow hr hD 2), chordDist_one hD, chordDist_neg_one hr hD, e1, e2,
    log_mul hD0.ne' (by positivity), log_mul hD0.ne' (by linarith)]
  · calc _ = (log (1 + r / D) - log (1 - r / D)) / (D * r) := by ring
      _ ≤ 2 * (r / D) * (1 + (r / D) ^ 2 / (3 * (1 - (r / D) ^ 2))) / (D * r) := by gcongr
      _ = _ := by
        generalize 1 + (r / D) ^ 2 / (3 * (1 - (r / D) ^ 2)) = w
        field_simp
  · rw [uIcc_of_le (by norm_num)] at ht
    have := chordDist_pos hr hD ht
    refine (((hasDerivAt_chordDist hr hD ht).log this.ne').fun_neg.div_const _).congr_deriv ?_
    field_simp

/-- Bound for the average of `(a + b / distance)⁴`, with `β = b / D` and `z = r / D`. -/
noncomputable def quarticAvg (a β z : ℝ) : ℝ :=
  a ^ 4 + 4 * a ^ 3 * β + 6 * a ^ 2 * β ^ 2 * (1 + z ^ 2 / (3 * (1 - z ^ 2)))
    + 4 * a * β ^ 3 / (1 - z ^ 2) + β ^ 4 / (1 - z ^ 2) ^ 2

theorem integral_quartic_le {a b : ℝ} (hr : 0 < r) (hD : r < D) :
    ∫ t in (-1 : ℝ)..1, (a + b * (chordDist D r t)⁻¹) ^ 4
      ≤ 2 * quarticAvg a (b / D) (r / D) := by
  have hD0 : 0 < D := hr.trans hD
  have hw : 0 < D ^ 2 - r ^ 2 := by nlinarith
  have i := intervalIntegrable_inv_pow hr hD
  have e : ∀ t, (a + b * (chordDist D r t)⁻¹) ^ 4 = a ^ 4
      + 4 * a ^ 3 * b * (chordDist D r t)⁻¹ ^ 1 + 6 * a ^ 2 * b ^ 2 * (chordDist D r t)⁻¹ ^ 2
      + 4 * a * b ^ 3 * (chordDist D r t)⁻¹ ^ 3 + b ^ 4 * (chordDist D r t)⁻¹ ^ 4 :=
    fun t => by ring
  have i0 : IntervalIntegrable (fun _ : ℝ => a ^ 4) volume (-1) 1 := by simp
  have i1 := i0.add ((i 1).const_mul (4 * a ^ 3 * b))
  have i2 := i1.add ((i 2).const_mul (6 * a ^ 2 * b ^ 2))
  have i3 := i2.add ((i 3).const_mul (4 * a * b ^ 3))
  simp only [e]
  rw [intervalIntegral.integral_add i3 ((i 4).const_mul _),
    intervalIntegral.integral_add i2 ((i 3).const_mul _),
    intervalIntegral.integral_add i1 ((i 2).const_mul _),
    intervalIntegral.integral_add i0 ((i 1).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  rw [integral_inv_one hr hD, integral_inv_three hr hD, integral_inv_four hr hD]
  have h2 := mul_le_mul_of_nonneg_left (integral_inv_two_le hr hD)
    (by positivity : 0 ≤ 6 * a ^ 2 * b ^ 2)
  have e1 : 1 - (r / D) ^ 2 = (D ^ 2 - r ^ 2) / D ^ 2 := by field_simp
  have e2 : 2 * quarticAvg a (b / D) (r / D) = 2 * a ^ 4 + 4 * a ^ 3 * b * (2 / D)
      + 6 * a ^ 2 * b ^ 2 * (2 / D ^ 2 * (1 + (r / D) ^ 2 / (3 * (1 - (r / D) ^ 2))))
      + 4 * a * b ^ 3 * (2 / (D * (D ^ 2 - r ^ 2))) + b ^ 4 * (2 / (D ^ 2 - r ^ 2) ^ 2) := by
    rw [quarticAvg]
    generalize 1 + (r / D) ^ 2 / (3 * (1 - (r / D) ^ 2)) = w
    rw [e1]
    field_simp
  rw [e2]
  linarith

theorem quarticAvg_mono {a β β' z z' : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (hββ : β ≤ β') (hz : 0 ≤ z)
    (hzz : z ≤ z') (hz1 : z' < 1) : quarticAvg a β z ≤ quarticAvg a β' z' := by
  have h1 : z ^ 2 ≤ z' ^ 2 := by gcongr
  have h2 : 0 < 1 - z' ^ 2 := by nlinarith
  have h3 : 1 - z' ^ 2 ≤ 1 - z ^ 2 := by linarith
  have h4 : 0 < 1 - z ^ 2 := by linarith
  have h5 : 0 ≤ β' := hβ.trans hββ
  rw [quarticAvg, quarticAvg]
  gcongr

end Penrose

end
