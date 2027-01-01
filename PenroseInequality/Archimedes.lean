/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrillLindquist
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Archimedes' theorem on the sphere

For a unit vector `e` of `ℝ³` and `F` continuous on `[-1, 1]`, the integral of `F ⟪ω, e⟫` over the
unit sphere is `2π ∫ F` over `[-1, 1]`. The moments come from a Gaussian integral computed in
polar and in Cartesian coordinates, the general case from Weierstrass' theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace

/-- Polar coordinates for products. No integrability is needed. -/
theorem integral_polar_mul (F : E3 → ℝ) (G : ℝ → ℝ) :
    ∫ x : E3, F (‖x‖⁻¹ • x) * G ‖x‖
      = (∫ ω : sphere (0 : E3) 1, F ω ∂(volume : Measure E3).toSphere)
        * ∫ r in Ioi (0 : ℝ), r ^ 2 * G r := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E3 - 1 = 2 by simp] at hmp
  have h1 := hmp.integral_comp (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => F p.1 * G p.2)
  simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe] at h1
  rw [integral_subtype_comap (measurableSet_singleton _).compl
    (fun x : E3 => F (‖x‖⁻¹ • x) * G ‖x‖), restrict_compl_singleton] at h1
  rw [h1, integral_prod_mul (fun ω : sphere (0 : E3) 1 => F ω) fun r : Ioi (0 : ℝ) => G r]
  congr 1
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi fun a : ℝ => Real.toNNReal (a ^ 2) • G a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg x), smul_eq_mul]

/-- `∫₀^∞ tⁿ exp (-t²) dt`. -/
noncomputable def halfGauss (n : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ n * exp (-t ^ 2)

theorem halfGauss_eq (n : ℕ) : halfGauss n = 1 / 2 * Gamma (((n : ℝ) + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) two_pos
    (by linarith [n.cast_nonneg (α := ℝ)]), halfGauss]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [rpow_natCast, rpow_two]

theorem halfGauss_pos (n : ℕ) : 0 < halfGauss n := by
  rw [halfGauss_eq]
  have := Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / 2)
  positivity

theorem halfGauss_add_two (n : ℕ) : halfGauss (n + 2) = (n + 1) / 2 * halfGauss n := by
  rw [halfGauss_eq, halfGauss_eq]
  have h := Gamma_add_one (by positivity : ((n : ℝ) + 1) / 2 ≠ 0)
  rw [show (((n + 2 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 by push_cast; ring, h]
  ring

theorem integral_pow_mul_gauss (n : ℕ) :
    ∫ t : ℝ, t ^ n * exp (-t ^ 2) = (1 + (-1) ^ n) * halfGauss n := by
  rcases n.even_or_odd with hn | hn
  · have h := integral_comp_abs (f := fun t : ℝ => t ^ n * exp (-t ^ 2))
    simp only [hn.pow_abs, sq_abs] at h
    rw [h, hn.neg_one_pow, halfGauss]
    norm_num
  · have h := integral_neg_eq_self (fun t : ℝ => t ^ n * exp (-t ^ 2)) volume
    simp only [hn.neg_pow, neg_sq, neg_mul, integral_neg] at h
    rw [hn.neg_one_pow]
    linarith

/-- The Gaussian moment in Cartesian coordinates. -/
theorem integral_coord_gauss (n : ℕ) :
    ∫ x : E3, x 0 ^ n * exp (-‖x‖ ^ 2) = (1 + (-1) ^ n) * halfGauss n * π := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    fun x : E3 => x 0 ^ n * exp (-‖x‖ ^ 2)
  rw [← h1]
  have h2 : ∀ x : Fin 3 → ℝ, (WithLp.toLp 2 x : E3) 0 ^ n * exp (-‖(WithLp.toLp 2 x : E3)‖ ^ 2)
      = ∏ i, (fun (i : Fin 3) (t : ℝ) => (if i = 0 then t ^ n else 1) * exp (-t ^ 2)) i (x i) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three]
    rw [neg_add, neg_add, exp_add, exp_add]
    simp
    ring
  have h3 : ∫ t : ℝ, exp (-t ^ 2) = √π := by simpa using integral_gaussian 1
  simp only [h2]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin 3) (t : ℝ) =>
    (if i = 0 then t ^ n else 1) * exp (-t ^ 2)), Fin.prod_univ_three]
  simp only [ite_true, Fin.reduceEq, ite_false, one_mul, h3, integral_pow_mul_gauss]
  rw [mul_assoc, mul_self_sqrt pi_pos.le]

/-- Moments of a coordinate on the sphere. -/
theorem sphere_moment {e : E3} (he : ‖e‖ = 1) (n : ℕ) :
    ∫ ω : sphere (0 : E3) 1, ⟪(ω : E3), e⟫ ^ n ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, t ^ n := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := E3)
    (ι := Fin 3) (by simp) (v := fun _ => e) (s := {0}) (by
      refine ⟨fun i => he, fun i j hij => ?_⟩
      exact absurd (Subtype.ext (i.2.trans j.2.symm)) hij)
  have hb0 : b 0 = e := hb 0 rfl
  have h1 : ∫ x : E3, ⟪x, e⟫ ^ n * exp (-‖x‖ ^ 2) = (1 + (-1) ^ n) * halfGauss n * π := by
    rw [← integral_coord_gauss n, ← b.measurePreserving_repr.integral_comp
      b.repr.toHomeomorph.measurableEmbedding fun x : E3 => x 0 ^ n * exp (-‖x‖ ^ 2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [LinearIsometryEquiv.norm_map, b.repr_apply_apply, hb0, real_inner_comm]
  have h2 := integral_polar_mul (fun x => ⟪x, e⟫ ^ n) fun r => r ^ n * exp (-r ^ 2)
  have h3 : ∀ x : E3, ⟪‖x‖⁻¹ • x, e⟫ ^ n * (‖x‖ ^ n * exp (-‖x‖ ^ 2))
      = ⟪x, e⟫ ^ n * exp (-‖x‖ ^ 2) := by
    intro x
    rw [← mul_assoc, ← mul_pow, real_inner_smul_left]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := norm_ne_zero_iff.2 hx
      congr 2
      field_simp
  have h4 : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ n * exp (-r ^ 2)) = halfGauss (n + 2) := by
    rw [halfGauss]
    congr 1
    ext r
    ring
  simp only [h3] at h2
  rw [h1, h4, halfGauss_add_two] at h2
  have h5 := halfGauss_pos n
  have h6 : (0 : ℝ) < n + 1 := by positivity
  rw [integral_pow]
  refine mul_right_cancel₀ (by positivity : (n + 1 : ℝ) / 2 * halfGauss n ≠ 0) ?_
  rw [← h2, one_pow, pow_succ]
  field_simp
  ring

theorem integrable_sphere {f : sphere (0 : E3) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E3).toSphere :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem inner_mem_Icc {e : E3} (he : ‖e‖ = 1) (ω : sphere (0 : E3) 1) :
    ⟪(ω : E3), e⟫ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (ω : E3) e
  rw [he, norm_eq_of_mem_sphere, mul_one] at h
  exact abs_le.1 h

theorem continuous_comp_inner {e : E3} (he : ‖e‖ = 1) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) :
    Continuous fun ω : sphere (0 : E3) 1 => F ⟪(ω : E3), e⟫ :=
  hF.comp_continuous (by fun_prop) (inner_mem_Icc he)

theorem archimedes_poly {e : E3} (he : ‖e‖ = 1) (p : Polynomial ℝ) :
    ∫ ω : sphere (0 : E3) 1, p.eval ⟪(ω : E3), e⟫ ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _), hp, hq]
    ring
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, sphere_moment he]
    ring

/-- **Archimedes' theorem.** -/
theorem archimedes {e : E3} (he : ‖e‖ = 1) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    ∫ ω : sphere (0 : E3) 1, F ⟪(ω : E3), e⟫ ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, F t := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq]
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hF (ε / (8 * π))
    (by positivity)
  have hi := hF.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have h1 : |(∫ ω : sphere (0 : E3) 1, F ⟪(ω : E3), e⟫ ∂(volume : Measure E3).toSphere)
      - ∫ ω : sphere (0 : E3) 1, p.eval ⟪(ω : E3), e⟫ ∂(volume : Measure E3).toSphere|
        ≤ ε / (8 * π) * (4 * π) := by
    rw [← integral_sub (integrable_sphere (continuous_comp_inner he hF))
      (integrable_sphere (by fun_prop)), ← sphere_measure_univ, ← norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => ?_)
    rw [norm_eq_abs, abs_sub_comm]
    exact (hp _ (inner_mem_Icc he ω)).le
  have h2 : |(∫ t in (-1 : ℝ)..1, F t) - ∫ t in (-1 : ℝ)..1, p.eval t|
      ≤ ε / (8 * π) * |1 - (-1)| := by
    rw [← intervalIntegral.integral_sub hi (p.continuous.intervalIntegrable _ _), ← norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [norm_eq_abs, abs_sub_comm]
    exact (hp _ (Ioc_subset_Icc_self ht)).le
  rw [archimedes_poly he] at h1
  have e1 : ε / (8 * π) * (4 * π) = ε / 2 := by
    field_simp
    norm_num
  have e2 : 2 * π * (ε / (8 * π) * |1 - (-1)|) = ε / 2 := by
    rw [show |(1 : ℝ) - (-1)| = 2 by norm_num]
    field_simp
    norm_num
  rw [e1, abs_le] at h1
  have h3 := abs_le.1 h2
  have h4 := mul_le_mul_of_nonneg_left h3.1 (by positivity : 0 ≤ 2 * π)
  have h5 := mul_le_mul_of_nonneg_left h3.2 (by positivity : 0 ≤ 2 * π)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2]

end Penrose

end
