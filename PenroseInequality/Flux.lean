/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AnyDistance
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The flux of a smoothed potential

For a finite measure `μ` of mass `S` on `ℝ³` let `u = ∫ dμ(y) / √(|x - y|² + d²)`, a smooth
function. For a `C¹` function `f` with compact support and `0 ≤ f ≤ 1`, integration by parts
gives `∫ ∇f · ∇u ≤ 4π S`, because `-Δu ≥ 0` has total integral `4π S`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

/-- The smoothed kernel `1 / √(|z|² + d²)`. -/
noncomputable def plum (d : ℝ) (z : E3) : ℝ := (√(‖z‖ ^ 2 + d ^ 2))⁻¹

/-- Minus the gradient of `plum`. -/
noncomputable def plumField (d : ℝ) (z : E3) : E3 := plum d z ^ 3 • z

variable {d : ℝ}

theorem plum_pos (hd : 0 < d) (z : E3) : 0 < plum d z := by
  rw [plum]
  positivity

theorem plum_sq (hd : 0 < d) (z : E3) : plum d z ^ 2 * (‖z‖ ^ 2 + d ^ 2) = 1 := by
  have h : 0 < ‖z‖ ^ 2 + d ^ 2 := by positivity
  rw [plum, inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem plum_le (hd : 0 < d) (z : E3) : plum d z ≤ 1 / d := by
  rw [plum, one_div]
  refine inv_anti₀ hd (le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg ‖z‖]

theorem plum_le_inv_norm (d : ℝ) {z : E3} (hz : z ≠ 0) : plum d z ≤ 1 / ‖z‖ := by
  rw [plum, one_div]
  refine inv_anti₀ (norm_pos_iff.2 hz) (le_sqrt_of_sq_le ?_)
  nlinarith [sq_nonneg d]

theorem continuous_plum (hd : 0 < d) : Continuous (plum d) := by
  unfold plum
  exact Continuous.inv₀ (by fun_prop) fun z => by positivity

theorem continuous_plumField (hd : 0 < d) : Continuous (plumField d) :=
  ((continuous_plum hd).pow 3).smul continuous_id

theorem norm_mul_plum_le (hd : 0 < d) (z : E3) : ‖z‖ * plum d z ≤ 1 := by
  refine (sq_le_one_iff₀ (mul_nonneg (norm_nonneg _) (plum_pos hd z).le)).1 ?_
  nlinarith [plum_sq hd z, mul_nonneg (sq_nonneg (plum d z)) (sq_nonneg d)]

theorem norm_plumField_le (hd : 0 < d) (z : E3) : ‖plumField d z‖ ≤ (1 / d) ^ 2 := by
  have h0 := plum_pos hd z
  rw [plumField, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc plum d z ^ 3 * ‖z‖ = plum d z ^ 2 * (‖z‖ * plum d z) := by ring
    _ ≤ plum d z ^ 2 * 1 := by gcongr; exact norm_mul_plum_le hd z
    _ ≤ (1 / d) ^ 2 := by rw [mul_one]; gcongr; exact plum_le hd z

theorem hasFDerivAt_plum (hd : 0 < d) (z : E3) :
    HasFDerivAt (plum d) (-(innerSL ℝ (plumField d z))) z := by
  have hpos : 0 < ‖z‖ ^ 2 + d ^ 2 := by positivity
  have hs : √(‖z‖ ^ 2 + d ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have h1 : HasFDerivAt (fun z : E3 => ‖z‖ ^ 2 + d ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const _
  have h2 := (hasDerivAt_inv hs).comp_hasFDerivAt z (h1.sqrt hpos.ne')
  refine h2.congr_fderiv ?_
  ext v
  simp only [plumField, plum, smul_apply, neg_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-! ### The potential -/

/-- The smoothed potential of `μ`. -/
noncomputable def pot (μ : Measure E3) (d : ℝ) (x : E3) : ℝ := ∫ y, plum d (x - y) ∂μ

/-- Minus the gradient of the potential. -/
noncomputable def potField (μ : Measure E3) (d : ℝ) (x : E3) : E3 :=
  ∫ y, plumField d (x - y) ∂μ

section Potential

variable {μ : Measure E3} [IsFiniteMeasure μ]

theorem integrable_plum (hd : 0 < d) (x : E3) : Integrable (fun y => plum d (x - y)) μ :=
  Integrable.of_bound ((continuous_plum hd).comp (by fun_prop)).aestronglyMeasurable (1 / d)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (plum_pos hd _)]
      exact plum_le hd _)

theorem integrable_plumField (hd : 0 < d) (x : E3) :
    Integrable (fun y => plumField d (x - y)) μ :=
  Integrable.of_bound ((continuous_plumField hd).comp (by fun_prop)).aestronglyMeasurable
    ((1 / d) ^ 2) (Eventually.of_forall fun _ => norm_plumField_le hd _)

omit [IsFiniteMeasure μ] in
theorem pot_nonneg (hd : 0 < d) (x : E3) : 0 ≤ pot μ d x :=
  integral_nonneg fun _ => (plum_pos hd _).le

theorem hasFDerivAt_pot (hd : 0 < d) (x : E3) :
    HasFDerivAt (pot μ d) (-(innerSL ℝ (potField μ d x))) x := by
  have hc : Continuous fun y : E3 => -(innerSL ℝ (plumField d (x - y))) :=
    ((innerSL ℝ).continuous.comp
      ((continuous_plumField hd).comp (by fun_prop : Continuous fun y : E3 => x - y))).neg
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (𝕜 := ℝ) (s := univ)
    (F := fun x y => plum d (x - y)) (F' := fun x y => -(innerSL ℝ (plumField d (x - y))))
    (bound := fun _ => (1 / d) ^ 2) (x₀ := x) univ_mem
    (Eventually.of_forall fun z => (integrable_plum hd z).aestronglyMeasurable)
    (integrable_plum hd x) hc.aestronglyMeasurable
    (Eventually.of_forall fun y z _ => by
      rw [norm_neg, innerSL_apply_norm]
      exact norm_plumField_le hd _)
    (integrable_const _)
    (Eventually.of_forall fun y z _ => by
      have h := (hasFDerivAt_plum hd (z - y)).comp z ((hasFDerivAt_id z).sub_const y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h)
  refine h.congr_fderiv ?_
  have hi : Integrable (fun y => -(innerSL ℝ (plumField d (x - y)))) μ :=
    Integrable.of_bound hc.aestronglyMeasurable ((1 / d) ^ 2)
      (Eventually.of_forall fun y => by
        rw [norm_neg, innerSL_apply_norm]
        exact norm_plumField_le hd _)
  ext v
  have e : -(innerSL ℝ (potField μ d x)) v = -∫ y, innerSL ℝ v (plumField d (x - y)) ∂μ := by
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_plumField hd x),
      innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, potField]
  rw [ContinuousLinearMap.integral_apply hi, neg_apply, e, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [neg_apply, innerSL_apply_apply]
  rw [real_inner_comm]

theorem continuous_potField (hd : 0 < d) : Continuous (potField μ d) :=
  continuous_of_dominated (bound := fun _ => (1 / d) ^ 2)
    (fun x => (integrable_plumField hd x).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun _ => norm_plumField_le hd _) (integrable_const _)
    (Eventually.of_forall fun y => (continuous_plumField hd).comp (by fun_prop))

theorem norm_potField_le (hd : 0 < d) (x : E3) :
    ‖potField μ d x‖ ≤ (1 / d) ^ 2 * μ.real univ :=
  norm_integral_le_of_norm_le_const (Eventually.of_forall fun _ => norm_plumField_le hd _)

theorem continuous_pot (hd : 0 < d) : Continuous (pot μ d) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_pot hd x).continuousAt

theorem tendsto_pot_cobounded (hd : 0 < d) :
    Tendsto (pot μ d) (Bornology.cobounded E3) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := Bornology.cobounded E3) (F := fun x y => plum d (x - y)) (f := fun _ => 0)
    (fun _ => 1 / d)
    (Eventually.of_forall fun x => (integrable_plum hd x).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (plum_pos hd _)]
      exact plum_le hd _) (integrable_const _)
    (Eventually.of_forall fun y => by
      have h1 : Tendsto (fun x : E3 => ‖x - y‖) (Bornology.cobounded E3) atTop := by
        refine tendsto_atTop_mono (fun x => norm_sub_norm_le x y) ?_
        exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
      refine squeeze_zero' (Eventually.of_forall fun x => (plum_pos hd _).le) ?_
        (h1.const_div_atTop 1)
      filter_upwards [h1.eventually_gt_atTop 0] with x hx
      exact plum_le_inv_norm d (norm_pos_iff.1 hx))
  rw [integral_zero] at h
  exact h

end Potential

/-! ### Divergence of the kernel field -/

/-- The divergence of `plumField`, a positive density of total mass `4π`. -/
noncomputable def plumDiv (d : ℝ) (z : E3) : ℝ := 3 * d ^ 2 * plum d z ^ 5

theorem hasFDerivAt_plumField_coord (hd : 0 < d) (i : Fin 3) (z : E3) :
    HasFDerivAt (fun z : E3 => plum d z ^ 3 * z i)
      (plum d z ^ 3 • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)
        + z i • ((3 * plum d z ^ 2) • -(innerSL ℝ (plumField d z)))) z := by
  have h1 : HasFDerivAt (fun z : E3 => z i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hasDerivAt_pow 3 (plum d z)).comp_hasFDerivAt z (hasFDerivAt_plum hd z)
  exact (h2.mul h1).congr_fderiv (by simp)

theorem fderiv_coord_apply (hd : 0 < d) (i : Fin 3) (z : E3) :
    fderiv ℝ (fun z : E3 => plum d z ^ 3 * z i) z (EuclideanSpace.single i 1)
      = plum d z ^ 3 - 3 * plum d z ^ 5 * z i ^ 2 := by
  rw [(hasFDerivAt_plumField_coord hd i z).fderiv]
  simp [plumField, EuclideanSpace.inner_single_right]
  ring

theorem sum_fderiv_coord (hd : 0 < d) (z : E3) :
    ∑ i, fderiv ℝ (fun z : E3 => plum d z ^ 3 * z i) z (EuclideanSpace.single i 1)
      = plumDiv d z := by
  simp only [fderiv_coord_apply hd]
  rw [sum_sub_distrib, ← mul_sum, ← EuclideanSpace.real_norm_sq_eq, plumDiv]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (-3 * plum d z ^ 3) * plum_sq hd z

theorem hasDerivAt_flux (hd : 0 < d) (r : ℝ) :
    HasDerivAt (fun r : ℝ => (r * (√(r ^ 2 + d ^ 2))⁻¹) ^ 3)
      (r ^ 2 * (3 * d ^ 2 * (√(r ^ 2 + d ^ 2))⁻¹ ^ 5)) r := by
  have hpos : 0 < r ^ 2 + d ^ 2 := by positivity
  have hs : √(r ^ 2 + d ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + d ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (d ^ 2)
  have h2 := ((hasDerivAt_id' r).fun_mul ((h1.sqrt hpos.ne').fun_inv hs)).fun_pow 3
  refine h2.congr_deriv ?_
  have hq : √(r ^ 2 + d ^ 2) ^ 2 = r ^ 2 + d ^ 2 := sq_sqrt hpos.le
  have hd2 : d ^ 2 = √(r ^ 2 + d ^ 2) ^ 2 - r ^ 2 := by rw [hq]; ring
  generalize √(r ^ 2 + d ^ 2) = s at *
  rw [hd2]
  push_cast
  field_simp
  ring

theorem tendsto_flux (hd : 0 < d) :
    Tendsto (fun r : ℝ => (r * (√(r ^ 2 + d ^ 2))⁻¹) ^ 3) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => r * (√(r ^ 2 + d ^ 2))⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => r / (r + d)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun r : ℝ => 1 - d / (r + d)) atTop (𝓝 (1 - 0)) :=
        ((tendsto_atTop_add_const_right _ _ tendsto_id).const_div_atTop _).const_sub 1
      rw [sub_zero] at h2
      refine h2.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
      have : r + d ≠ 0 := by positivity
      field_simp
      ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun r hr => ?_) ((eventually_gt_atTop 0).mono fun r hr => ?_)
    · rw [div_eq_mul_inv]
      gcongr
      exact sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    · have hs : 0 < √(r ^ 2 + d ^ 2) := by positivity
      rw [← div_eq_mul_inv, div_le_one hs]
      exact le_sqrt_of_sq_le (by nlinarith)
  simpa using h.pow 3

theorem plumDiv_nonneg (hd : 0 < d) (z : E3) : 0 ≤ plumDiv d z := by
  have := plum_pos hd z
  rw [plumDiv]
  positivity

theorem integrable_plumDiv (hd : 0 < d) : Integrable (plumDiv d) := by
  have h := integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_flux hd 0).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_flux hd r) (fun r _ => by positivity) (tendsto_flux hd)
  have h2 := (integrable_fun_norm_addHaar (volume : Measure E3)
    (f := fun r => 3 * d ^ 2 * (√(r ^ 2 + d ^ 2))⁻¹ ^ 5)).2 (by simpa using h)
  exact h2

theorem integral_plumDiv (hd : 0 < d) : ∫ z, plumDiv d z = 4 * π := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_flux hd 0).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_flux hd r) (fun r _ => by positivity) (tendsto_flux hd)
  have h1 := sphere_measure_univ
  rw [Measure.toSphere_real_apply_univ] at h1
  have h2 := integral_fun_norm_addHaar (volume : Measure E3)
    (fun r => 3 * d ^ 2 * (√(r ^ 2 + d ^ 2))⁻¹ ^ 5)
  rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, h1] at h2
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Nat.add_one_sub_one] at h2
  rw [h] at h2
  calc ∫ z, plumDiv d z = _ := h2
    _ = 4 * π := by simp

/-! ### Flux -/

section Flux

variable {f : E3 → ℝ}

theorem integrable_fderiv_mul (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) {g : E3 → ℝ}
    (hg : Continuous g) (v : E3) : Integrable fun x => fderiv ℝ f x v * g x := by
  refine Continuous.integrable_of_hasCompactSupport
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hg) ?_
  exact (hs.fderiv_apply (𝕜 := ℝ) v).mul_right

/-- Integration by parts against the field of one source. -/
theorem flux_one_eq (hd : 0 < d) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (y : E3) :
    ∫ x, -(fderiv ℝ f x (plumField d (x - y))) = ∫ x, f x * plumDiv d (x - y) := by
  set g : Fin 3 → E3 → ℝ := fun i x => plum d (x - y) ^ 3 * (x - y) i with hg
  have hgc : ∀ i, Continuous (g i) := fun i =>
    (((continuous_plum hd).comp (by fun_prop)).pow 3).mul (by fun_prop)
  have hgd : ∀ i x, HasFDerivAt (g i)
      (fderiv ℝ (fun z : E3 => plum d z ^ 3 * z i) (x - y)) x := by
    intro i x
    have h := (hasFDerivAt_plumField_coord hd i (x - y)).differentiableAt.hasFDerivAt
    have h2 := h.comp x ((hasFDerivAt_id x).sub_const y)
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2
  have hg' : ∀ i x, fderiv ℝ (g i) x (EuclideanSpace.single i 1)
      = plum d (x - y) ^ 3 - 3 * plum d (x - y) ^ 5 * (x - y) i ^ 2 := fun i x => by
    rw [(hgd i x).fderiv, fderiv_coord_apply hd]
  have hi1 : ∀ i, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * g i x :=
    fun i => integrable_fderiv_mul hf hs (hgc i) _
  have hi2 : ∀ i, Integrable fun x =>
      f x * fderiv ℝ (g i) x (EuclideanSpace.single i 1) := by
    intro i
    simp only [hg']
    have hp : Continuous fun x : E3 => plum d (x - y) :=
      (continuous_plum hd).comp (by fun_prop)
    exact (hf.continuous.mul ((hp.pow 3).sub ((continuous_const.mul (hp.pow 5)).mul
      (by fun_prop)))).integrable_of_hasCompactSupport hs.mul_right
  have hibp : ∀ i, ∫ x, f x * fderiv ℝ (g i) x (EuclideanSpace.single i 1)
      = -∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * g i x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi1 i) (hi2 i)
      ((hf.continuous.mul (hgc i)).integrable_of_hasCompactSupport hs.mul_right)
      (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => (hgd i x).differentiableAt)
  have hexp : ∀ x, fderiv ℝ f x (plumField d (x - y))
      = ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) * g i x := by
    intro x
    have hb : plumField d (x - y) = ∑ i, g i x • (EuclideanSpace.single i 1 : E3) := by
      ext j
      simp [plumField, hg, Finset.sum_apply, Pi.single_apply]
    rw [hb, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hdiv : ∀ x, ∑ i, f x * fderiv ℝ (g i) x (EuclideanSpace.single i 1)
      = f x * plumDiv d (x - y) := by
    intro x
    rw [← mul_sum, ← sum_fderiv_coord hd]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [(hgd i x).fderiv])
  calc ∫ x, -(fderiv ℝ f x (plumField d (x - y)))
      = ∑ i, -∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * g i x := by
        simp only [hexp]
        rw [integral_neg, integral_finsetSum _ fun i _ => hi1 i, sum_neg_distrib]
    _ = ∫ x, f x * plumDiv d (x - y) := by
        simp only [← hibp]
        rw [← integral_finsetSum _ fun i _ => hi2 i]
        simp only [hdiv]

theorem continuous_plumDiv (hd : 0 < d) : Continuous (plumDiv d) :=
  continuous_const.mul ((continuous_plum hd).pow 5)

theorem flux_one_le (hd : 0 < d) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (h1 : ∀ x, f x ≤ 1) (y : E3) :
    ∫ x, -(fderiv ℝ f x (plumField d (x - y))) ≤ 4 * π := by
  rw [flux_one_eq hd hf hs y, ← integral_plumDiv hd, ← integral_sub_right_eq_self (plumDiv d) y]
  exact integral_mono ((hf.continuous.mul ((continuous_plumDiv hd).comp
      (by fun_prop))).integrable_of_hasCompactSupport hs.mul_right)
    ((integrable_plumDiv hd).comp_sub_right y) fun x =>
      mul_le_of_le_one_left (plumDiv_nonneg hd _) (h1 x)

/-- The flux against the potential of `μ`, as an integral over the sources. -/
theorem flux_eq {μ : Measure E3} [IsFiniteMeasure μ] (hd : 0 < d) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : ∫ x, -(fderiv ℝ f x (potField μ d x))
      = ∫ y, (∫ x, f x * plumDiv d (x - y)) ∂μ := by
  have hfc := hf.continuous_fderiv one_ne_zero
  have hint : Integrable
      (Function.uncurry fun x y : E3 => -(fderiv ℝ f x (plumField d (x - y))))
      ((volume : Measure E3).prod μ) := by
    have hb : Integrable (fun x : E3 => ‖fderiv ℝ f x‖ * (1 / d) ^ 2) :=
      (hfc.norm.mul continuous_const).integrable_of_hasCompactSupport
        ((hs.fderiv (𝕜 := ℝ)).norm.mul_right)
    refine (hb.comp_fst μ).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (((hfc.comp continuous_fst).clm_apply
        ((continuous_plumField hd).comp (continuous_fst.sub continuous_snd))).neg
          ).aestronglyMeasurable
    · simp only [Function.uncurry]
      rw [norm_neg]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (by gcongr; exact norm_plumField_le hd _)
  have h2 : ∀ x, -(fderiv ℝ f x (potField μ d x))
      = ∫ y, -(fderiv ℝ f x (plumField d (x - y))) ∂μ := fun x => by
    rw [integral_neg, potField,
      ContinuousLinearMap.integral_comp_comm _ (integrable_plumField hd x)]
  simp only [h2]
  rw [integral_integral_swap hint]
  exact integral_congr_ae (Eventually.of_forall fun y => flux_one_eq hd hf hs y)

theorem integral_mul_plumDiv_nonneg (hd : 0 < d) (h0 : ∀ x, 0 ≤ f x) (y : E3) :
    0 ≤ ∫ x, f x * plumDiv d (x - y) :=
  integral_nonneg fun x => mul_nonneg (h0 x) (plumDiv_nonneg hd _)

theorem integral_mul_plumDiv_le (hd : 0 < d) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (h1 : ∀ x, f x ≤ 1) (y : E3) : ∫ x, f x * plumDiv d (x - y) ≤ 4 * π := by
  rw [← flux_one_eq hd hf hs y]
  exact flux_one_le hd hf hs h1 y

theorem continuous_integral_mul_plumDiv (hd : 0 < d) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Continuous fun y => ∫ x, f x * plumDiv d (x - y) := by
  have e : ∀ y, ∫ x, f x * plumDiv d (x - y) = ∫ z, f (z + y) * plumDiv d z := fun y => by
    rw [← integral_add_right_eq_self _ y]
    simp
  simp only [e]
  refine continuous_of_dominated (bound := plumDiv d) (fun y => ?_)
    (fun y => Eventually.of_forall fun z => ?_) (integrable_plumDiv hd)
    (Eventually.of_forall fun z => by fun_prop)
  · exact ((hf.comp (by fun_prop)).mul (continuous_plumDiv hd)).aestronglyMeasurable
  · rw [norm_of_nonneg (mul_nonneg (h0 _) (plumDiv_nonneg hd _))]
    exact mul_le_of_le_one_left (plumDiv_nonneg hd _) (h1 _)

/-- **Flux bound.** `∫ ∇f · ∇u ≤ 4π S`, for `f ≤ 1`. -/
theorem flux_le {μ : Measure E3} [IsFiniteMeasure μ] (hd : 0 < d) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, -(fderiv ℝ f x (potField μ d x)) ≤ 4 * π * μ.real univ := by
  rw [flux_eq hd hf hs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => max (∫ x, f x * plumDiv d (x - y)) 0) (C := 4 * π)
    (Eventually.of_forall fun y => by
      rw [norm_of_nonneg (le_max_right _ _)]
      exact max_le (integral_mul_plumDiv_le hd hf hs h1 y) (by positivity))
  by_cases hi : Integrable (fun y => ∫ x, f x * plumDiv d (x - y)) μ
  · exact (integral_mono hi hi.pos_part fun y => le_max_left _ _).trans ((le_abs_self _).trans h)
  · rw [integral_undef hi]
    positivity

end Flux

end Penrose

end
