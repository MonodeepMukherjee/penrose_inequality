/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AreaDefinition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A lower bound for the least enclosing area, by calibration

For Brill–Lindquist data `ψ = 1 + ∑ αᵢ / |x - cᵢ|` every enclosing boundary has area at least
`64 π ∑ αᵢ² = 16 π ∑ mᵢ²`, where `mᵢ = 2 αᵢ`. The field `X = 16 ∑ αᵢ² (x - cᵢ) / |x - cᵢ|³` has
no divergence off the punctures, flux `64 π ∑ αᵢ²`, and length at most
`16 (∑ αᵢ / |x - cᵢ|)² ≤ ψ⁴`.

In the proof `X` is replaced by the smooth field `(x - cᵢ) / (|x - cᵢ|² + ε²)^{3/2}`, which is
shorter and has nonnegative divergence. Its flux out of a ball of radius `δ` is
`4 π δ³ / (δ² + ε²)^{3/2}`, which tends to `4 π` as `ε → 0`. The punctures may be at any
distance, and may even coincide.

* `sum_le_leastEnclosingArea`: the bound for any `ψ` with `∑ bᵢ / |x - cᵢ|² ≤ ψ⁴`.
* `sum_sq_le_leastEnclosingArea`: the Brill–Lindquist case.

This bounds the area from below; it is not the Penrose inequality, which bounds it from above.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

/-! ### The smoothed inverse square field -/

/-- The smoothed Newtonian field `(x - c) / (|x - c|² + ε²)^{3/2}`. -/
noncomputable def softField (c : E3) (ε : ℝ) (x : E3) : E3 :=
  (√(‖x - c‖ ^ 2 + ε ^ 2) ^ 3)⁻¹ • (x - c)

theorem softField_contDiff (c : E3) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (softField c ε) := by
  have h1 : ContDiff ℝ 1 fun x : E3 => x - c := contDiff_id.sub contDiff_const
  have h2 : ContDiff ℝ 1 fun x : E3 => √(‖x - c‖ ^ 2 + ε ^ 2) :=
    ((h1.norm_sq ℝ).add contDiff_const).sqrt fun x => by positivity
  exact ((h2.pow 3).inv fun x => by positivity).smul h1

/-- The smoothed field is no longer than the inverse square field. At `x = c` both sides are
`0`. -/
theorem norm_softField_le (c : E3) {ε : ℝ} (hε : 0 < ε) (x : E3) :
    ‖softField c ε x‖ ≤ 1 / ‖x - c‖ ^ 2 := by
  rw [softField, norm_smul, norm_inv, norm_of_nonneg (by positivity)]
  rcases (norm_nonneg (x - c)).eq_or_lt with h | h
  · simp [← h]
  have h1 : ‖x - c‖ ≤ √(‖x - c‖ ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  calc _ ≤ (‖x - c‖ ^ 3)⁻¹ * ‖x - c‖ := by gcongr
    _ = _ := by field_simp

/-- Divergence of a radial multiple of `x - c`. -/
theorem divergence_smul_sub {φ : E3 → ℝ} {c x : E3} {φ' : E3 →L[ℝ] ℝ} (h : HasFDerivAt φ φ' x) :
    divergence (fun y => φ y • (y - c)) x = 3 * φ x + φ' (x - c) := by
  have h1 : HasFDerivAt (fun y => φ y • (y - c)) _ x :=
    h.smul ((hasFDerivAt_id x).sub_const c)
  have h2 : x - c = ∑ k : Fin 3, (x - c) k • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [divergence, h1.fderiv]
  conv_rhs => rw [h2, map_sum]
  simp [Fin.sum_univ_three]
  ring

theorem divergence_softField (c : E3) {ε : ℝ} (hε : 0 < ε) (x : E3) :
    divergence (softField c ε) x = 3 * ε ^ 2 / √(‖x - c‖ ^ 2 + ε ^ 2) ^ 5 := by
  have hpos : 0 < ‖x - c‖ ^ 2 + ε ^ 2 := by positivity
  have hw : 0 < √(‖x - c‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun t : ℝ => (√(t + ε ^ 2) ^ 3)⁻¹)
      (-(3 / (2 * √(‖x - c‖ ^ 2 + ε ^ 2) ^ 5))) (‖x - c‖ ^ 2) := by
    have h := (((hasDerivAt_id (‖x - c‖ ^ 2)).add_const (ε ^ 2)).sqrt hpos.ne').pow 3
    refine (h.inv (pow_pos hw 3).ne').congr_deriv ?_
    simp only [Pi.pow_apply, id]
    field_simp
    push_cast
    ring
  have h2 := h1.comp_hasFDerivAt x ((hasFDerivAt_id x).sub_const c).norm_sq
  refine (divergence_smul_sub h2).trans ?_
  have hsq : √(‖x - c‖ ^ 2 + ε ^ 2) ^ 2 = ‖x - c‖ ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
  have hin : inner ℝ (x - c) (x - c) = ‖x - c‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [Function.comp, id, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, hin, smul_eq_mul, nsmul_eq_mul]
  generalize √(‖x - c‖ ^ 2 + ε ^ 2) = w at *
  have he : ε ^ 2 = w ^ 2 - ‖x - c‖ ^ 2 := by linarith
  rw [he]
  field_simp
  push_cast
  ring

theorem continuous_divergence_softField (c : E3) {ε : ℝ} (hε : 0 < ε) :
    Continuous (divergence (softField c ε)) := by
  rw [funext (divergence_softField c hε)]
  exact continuous_const.div (by fun_prop) fun x => by positivity

theorem divergence_softField_nonneg (c : E3) {ε : ℝ} (hε : 0 < ε) (x : E3) :
    0 ≤ divergence (softField c ε) x := by
  rw [divergence_softField c hε]
  positivity

/-! ### Flux through a ball -/

theorem integral_radial {ε δ : ℝ} (hε : 0 < ε) :
    ∫ r in (0 : ℝ)..δ, r ^ 2 * (3 * ε ^ 2 / √(r ^ 2 + ε ^ 2) ^ 5)
      = δ ^ 3 / √(δ ^ 2 + ε ^ 2) ^ 3 := by
  have h : ∀ r ∈ uIcc 0 δ, HasDerivAt (fun r : ℝ => r ^ 3 / √(r ^ 2 + ε ^ 2) ^ 3)
      (r ^ 2 * (3 * ε ^ 2 / √(r ^ 2 + ε ^ 2) ^ 5)) r := by
    intro r _
    have hpos : 0 < r ^ 2 + ε ^ 2 := by positivity
    have hw : 0 < √(r ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hpos
    have h1 := (hasDerivAt_pow 3 r).div
      ((((hasDerivAt_pow 2 r).add_const (ε ^ 2)).sqrt hpos.ne').pow 3) (pow_pos hw 3).ne'
    refine h1.congr_deriv ?_
    have hsq : √(r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
    simp only [Pi.pow_apply]
    generalize √(r ^ 2 + ε ^ 2) = w at *
    have he : ε ^ 2 = w ^ 2 - r ^ 2 := by linarith
    rw [he]
    field_simp
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_pow 2).mul (continuous_const.div (by fun_prop) fun x => by positivity)

theorem integral_ball_divergence_softField (c : E3) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ x in ball c δ, divergence (softField c ε) x
      = 4 * π * (δ ^ 3 / √(δ ^ 2 + ε ^ 2) ^ 3) := by
  set u : ℝ → ℝ := (Iio δ).indicator fun r => 3 * ε ^ 2 / √(r ^ 2 + ε ^ 2) ^ 5 with hu
  have h1 : ∀ x, (ball c δ).indicator (divergence (softField c ε)) x = u ‖x - c‖ := by
    intro x
    by_cases hx : x ∈ ball c δ
    · have hx' : ‖x - c‖ ∈ Iio δ := by rwa [Set.mem_Iio, ← dist_eq_norm]
      rw [indicator_of_mem hx, hu, indicator_of_mem hx', divergence_softField c hε]
    · have hx' : ‖x - c‖ ∉ Iio δ := by rwa [Set.mem_Iio, ← dist_eq_norm]
      rw [indicator_of_notMem hx, hu, indicator_of_notMem hx']
  have hvol : (volume : Measure E3).real (ball 0 1) = 4 / 3 * π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  have h3 : ∀ r : ℝ, r ^ 2 • u r
      = (Iio δ).indicator (fun r => r ^ 2 * (3 * ε ^ 2 / √(r ^ 2 + ε ^ 2) ^ 5)) r := by
    intro r
    by_cases hr : r ∈ Iio δ
    · rw [hu, indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    · rw [hu, indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]
  rw [← integral_indicator measurableSet_ball, integral_congr_ae (Eventually.of_forall h1),
    integral_sub_right_eq_self (fun x : E3 => u ‖x‖) c,
    integral_fun_norm_addHaar (volume : Measure E3) u, hvol, finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, h3]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hδ.le, integral_radial hε]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-! ### The calibration bound -/

variable {ι : Type*} [Fintype ι]

/-- For every smoothing parameter the perimeter is at least the flux through small balls. -/
theorem flux_le_weightedPerimeter {ψ : E3 → ℝ} {c : ι → E3} {b δ : ι → ℝ} {E : Set E3} {ε : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hψ : ∀ᵐ x, ∑ i, b i / ‖x - c i‖ ^ 2 ≤ ψ x ^ 4)
    (hm : MeasurableSet E) (hE : Bornology.IsBounded E)
    (hδ : ∀ i, 0 < δ i) (hball : ∀ i, ball (c i) (δ i) ⊆ E) (hε : 0 < ε) :
    ENNReal.ofReal (∑ i, b i * (4 * π * (δ i ^ 3 / √(δ i ^ 2 + ε ^ 2) ^ 3)))
      ≤ weightedPerimeter ψ E := by
  obtain ⟨R, hR, hER⟩ := hE.subset_ball_lt 0 0
  let χ : ContDiffBump (0 : E3) := ⟨R, R + 1, hR, by linarith⟩
  set Y : E3 → E3 := fun x => ∑ i, b i • softField (c i) ε x with hY
  have hYd : ContDiff ℝ 1 Y :=
    ContDiff.sum fun i _ => (softField_contDiff (c i) hε).const_smul (b i)
  have hcal : IsCalibrating ψ fun x => χ x • Y x := by
    refine ⟨χ.contDiff.smul hYd, χ.hasCompactSupport.smul_right, hψ.mono fun x hx => ?_⟩
    rw [norm_smul, norm_of_nonneg χ.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ?_
    refine ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)).trans hx
    rw [norm_smul, norm_of_nonneg (hb i), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (norm_softField_le (c i) hε x) (hb i)
  have hdiv : ∀ x ∈ E, divergence (fun x => χ x • Y x) x
      = ∑ i, b i * divergence (softField (c i) ε) x := by
    intro x hx
    have hloc : (fun x => χ x • Y x) =ᶠ[𝓝 x] Y := by
      filter_upwards [isOpen_ball.mem_nhds (hER hx)] with y hy
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
    have hd : ∀ i, HasFDerivAt (softField (c i) ε) (fderiv ℝ (softField (c i) ε) x) x := fun i =>
      ((softField_contDiff (c i) hε).differentiable one_ne_zero x).hasFDerivAt
    have hs : HasFDerivAt Y (∑ i, b i • fderiv ℝ (softField (c i) ε) x) x :=
      HasFDerivAt.fun_sum fun i _ => (hd i).const_smul (b i)
    simp only [divergence]
    rw [hloc.fderiv_eq, hs.fderiv]
    simp only [mul_sum]
    rw [sum_comm]
    simp
  have hint : ∀ i, IntegrableOn (divergence (softField (c i) ε)) E := fun i =>
    ((continuous_divergence_softField (c i) hε).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) R)).mono_set (hER.trans ball_subset_closedBall)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_iSup₂ (f := fun (X : E3 → E3) (_ : IsCalibrating ψ X) =>
      ENNReal.ofReal (∫ x in E, divergence X x)) _ hcal)
  rw [setIntegral_congr_fun hm hdiv, integral_finsetSum _ fun i _ => (hint i).const_mul (b i)]
  refine sum_le_sum fun i _ => ?_
  rw [integral_const_mul, ← integral_ball_divergence_softField (c i) hε (hδ i)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hint i)
    (Eventually.of_forall (divergence_softField_nonneg (c i) hε))
    (Eventually.of_forall (hball i))) (hb i)

/-- **Calibration bound.** If `∑ bᵢ / |x - cᵢ|² ≤ ψ⁴` with `bᵢ ≥ 0`, every boundary enclosing
the punctures has area at least `4 π ∑ bᵢ`. -/
theorem sum_le_leastEnclosingArea {ψ : E3 → ℝ} {c : ι → E3} {b : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hψ : ∀ᵐ x, ∑ i, b i / ‖x - c i‖ ^ 2 ≤ ψ x ^ 4) :
    ENNReal.ofReal (4 * π * ∑ i, b i) ≤ leastEnclosingArea ψ c := by
  refine le_iInf₂ fun E hE => ?_
  choose δ hδ hball using fun i => Metric.mem_nhds_iff.1 (hE.mem_nhds i)
  have hc : ContinuousAt (fun ε : ℝ =>
      ∑ i, b i * (4 * π * (δ i ^ 3 / √(δ i ^ 2 + ε ^ 2) ^ 3))) 0 := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h0 : √(δ i ^ 2 + 0 ^ 2) ^ 3 ≠ 0 := by
      have := hδ i
      positivity
    exact continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_const.div (by fun_prop) h0))
  have hval : ∑ i, b i * (4 * π * (δ i ^ 3 / √(δ i ^ 2 + 0 ^ 2) ^ 3)) = 4 * π * ∑ i, b i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := hδ i
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq h.le, div_self (by positivity)]
    ring
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
    (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  rw [hval] at hlim
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε =>
    flux_le_weightedPerimeter hb hψ hE.measurableSet hE.isBounded hδ hball hε)

/-! ### Brill–Lindquist data -/

/-- The pointwise bound that makes the field a calibration: `16 ∑ vᵢ² ≤ (1 + ∑ vᵢ)⁴`. -/
theorem sixteen_sum_sq_le {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    16 * ∑ i, v i ^ 2 ≤ (1 + ∑ i, v i) ^ 4 := by
  have h0 : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => hv i
  have h1 : ∑ i, v i ^ 2 ≤ (∑ i, v i) ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => hv i
  have h2 : 4 * ∑ i, v i ≤ (1 + ∑ i, v i) ^ 2 := by nlinarith [sq_nonneg (1 - ∑ i, v i)]
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

/-- **Every boundary enclosing the punctures has area at least `64 π ∑ αᵢ² = 16 π ∑ mᵢ²`.**
There is no condition on the positions of the punctures. -/
theorem sum_sq_le_leastEnclosingArea {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 ≤ α i) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2) ≤ leastEnclosingArea (brillLindquist α c) c := by
  have h := sum_le_leastEnclosingArea (ψ := brillLindquist α c) (c := c)
    (b := fun i => 16 * α i ^ 2) (fun i => by positivity) (Eventually.of_forall fun x => by
      refine le_trans (le_of_eq ?_)
        (sixteen_sum_sq_le (v := fun i => α i / ‖x - c i‖) fun i =>
          div_nonneg (hα i) (norm_nonneg _))
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [div_pow, mul_div_assoc])
  refine le_of_eq_of_le ?_ h
  rw [← mul_sum]
  ring_nf

/-- Each puncture alone gives a lower bound: `16 π mᵢ² ≤ A`. -/
theorem sq_le_leastEnclosingArea {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 ≤ α i) (i : ι) :
    ENNReal.ofReal (64 * π * α i ^ 2) ≤ leastEnclosingArea (brillLindquist α c) c := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sum_sq_le_leastEnclosingArea hα)
  have h := single_le_sum (f := fun i => α i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hp := pi_pos
  gcongr

/-- The largest puncture: `max 16 π mᵢ² ≤ A`. -/
theorem iSup_sq_le_leastEnclosingArea {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 ≤ α i) :
    ⨆ i, ENNReal.ofReal (64 * π * α i ^ 2) ≤ leastEnclosingArea (brillLindquist α c) c :=
  iSup_le (sq_le_leastEnclosingArea hα)

/-- One puncture: `64 π a² = 16 π m² ≤ A`, the area of the Schwarzschild horizon. -/
theorem schwarzschild_le_leastEnclosingArea {a : ℝ} (ha : 0 ≤ a) (c : E3) :
    ENNReal.ofReal (64 * π * a ^ 2)
      ≤ leastEnclosingArea (brillLindquist (fun _ : Unit => a) fun _ => c) fun _ : Unit => c :=
  sq_le_leastEnclosingArea (fun _ => ha) ()

/-- With `n` punctures the area is at least `64 π (∑ αᵢ)² / n = 16 π M² / n`. -/
theorem sq_sum_div_card_le_leastEnclosingArea {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 ≤ α i) :
    ENNReal.ofReal (64 * π * ((∑ i, α i) ^ 2 / Fintype.card ι))
      ≤ leastEnclosingArea (brillLindquist α c) c := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sum_sq_le_leastEnclosingArea hα)
  have h : (∑ i, α i) ^ 2 ≤ Fintype.card ι * ∑ i, α i ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := Finset.univ)
  have h2 : (∑ i, α i) ^ 2 / Fintype.card ι ≤ ∑ i, α i ^ 2 :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
  have hp := pi_pos
  gcongr

end Penrose.Area

end
