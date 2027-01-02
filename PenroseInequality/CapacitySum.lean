/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A lower bound for the capacity

`capacity_penrose_closer` bounds `enclosingCapacity` from above. Here is a bound from below, at
any distance between the punctures.

* `four_pi_le_lintegral_fderiv_div_sq`: if `f` is Lipschitz with compact support and `f p = 1`,
  then `4π ≤ ∫ |∇f| / |x - p|²`. On almost every ray from `p`, `f` falls from `1` to `0`.
* `sum_sq_le_enclosingCapacity`: `64π ∑ αᵢ² ≤ enclosingCapacity`, because `ψ⁴ ≥ 16 ∑ αᵢ²/rᵢ²`.
* `enclosingCapacity_single`: for one puncture the capacity is exactly `64π α² = 16π M²`.

These are statements about Brill–Lindquist data, and about the capacity rather than an area.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*}

/-! ### One ray -/

/-- A Lipschitz function falling from `1` at `0` to `0` at `R` has total variation at least
`1`. -/
theorem one_le_lintegral_deriv {g : ℝ → ℝ} {K : NNReal} (hg : LipschitzWith K g) {R : ℝ}
    (hR : 0 ≤ R) (h0 : g 0 = 1) (h1 : g R = 0) :
    1 ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ‖deriv g s‖ := by
  have h := (hg.lipschitzOnWith (s := uIcc 0 R)).absolutelyContinuousOnInterval
    |>.integral_deriv_eq_sub
  rw [h0, h1, intervalIntegral.integral_of_le hR] at h
  calc (1 : ℝ≥0∞) = ‖∫ s in Set.Ioc 0 R, deriv g s‖ₑ := by
        rw [h, ← ofReal_norm]; norm_num
    _ ≤ ∫⁻ s in Set.Ioc 0 R, ‖deriv g s‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ‖deriv g s‖ₑ := lintegral_mono_set Ioc_subset_Ioi_self
    _ = _ := by simp only [ofReal_norm]

/-- On almost every ray from `p`, a Lipschitz function is differentiable almost everywhere
(Rademacher's theorem in polar coordinates). -/
theorem ae_ray_differentiableAt {f : E3 → ℝ} {K : NNReal} (hf : LipschitzWith K f) (p : E3) :
    ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Set.Ioi 0),
        DifferentiableAt ℝ f (p + s • (ω : E3)) := by
  set N : Set E3 := {x | DifferentiableAt ℝ f x}ᶜ with hN
  have hNm : MeasurableSet N := (measurableSet_of_differentiableAt ℝ f).compl
  have hF : Measurable (N.indicator fun _ : E3 => (1 : ℝ≥0∞)) := measurable_const.indicator hNm
  have hN0 : volume N = 0 := ae_iff.1 hf.ae_differentiableAt
  have h := lintegral_polar p hF
  rw [lintegral_indicator hNm, setLIntegral_const, hN0, mul_zero] at h
  have hm : Measurable fun q : sphere (0 : E3) 1 × ℝ => ENNReal.ofReal (q.2 ^ 2) *
      N.indicator (fun _ => (1 : ℝ≥0∞)) (p + q.2 • (q.1 : E3)) :=
    (by fun_prop : Measurable fun q : sphere (0 : E3) 1 × ℝ => ENNReal.ofReal (q.2 ^ 2)).mul
      (hF.comp (by fun_prop))
  have h2 := (lintegral_eq_zero_iff hm.lintegral_prod_right').1 h.symm
  filter_upwards [h2] with ω hω
  have h3 := (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hω
  filter_upwards [h3, ae_restrict_mem measurableSet_Ioi] with s hs hs0
  by_contra hd
  have hmem : p + s • (ω : E3) ∈ N := hd
  have hs0 : 0 < s := hs0
  simp only [Function.comp_apply, indicator_of_mem hmem, mul_one, Pi.zero_apply,
    ENNReal.ofReal_eq_zero] at hs
  exact absurd hs (not_le.2 (by positivity))

/-! ### All rays -/

/-- **The flux bound.** If `f` is Lipschitz with compact support and `f p = 1`, then
`4π ≤ ∫ |∇f| / |x - p|²`. -/
theorem four_pi_le_lintegral_fderiv_div_sq {f : E3 → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hs : HasCompactSupport f) {p : E3} (hp : f p = 1) :
    ENNReal.ofReal (4 * π) ≤ ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - p‖ ^ 2) := by
  have hfm : Measurable fun x => ‖fderiv ℝ f x‖ := (measurable_fderiv ℝ f).norm
  have hm : Measurable fun x : E3 => ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - p‖ ^ 2) :=
    (hfm.div (by fun_prop)).ennreal_ofReal
  obtain ⟨R, hR⟩ := (hs.isCompact.isBounded).subset_closedBall p
  rw [lintegral_polar p hm]
  have huniv : ENNReal.ofReal (4 * π)
      = ∫⁻ _ω : sphere (0 : E3) 1, 1 ∂(volume : Measure E3).toSphere := by
    rw [lintegral_one, ← sphere_measure_univ, ofReal_measureReal]
  rw [huniv]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ray_differentiableAt hf p] with ω hω
  have hn : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω
  have hray : LipschitzWith 1 fun s : ℝ => p + s • (ω : E3) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, NNReal.coe_one,
        one_mul, dist_eq_norm]
  have hfar : f (p + (max R 0 + 1) • (ω : E3)) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h := hR hmem
    rw [mem_closedBall, dist_self_add_left, norm_smul, hn, mul_one,
      norm_of_nonneg (by positivity)] at h
    linarith [le_max_left R 0]
  refine (one_le_lintegral_deriv (hf.comp hray) (by positivity : (0 : ℝ) ≤ max R 0 + 1)
    (by simpa using hp) hfar).trans (lintegral_mono_ae ?_)
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioi] with s hd hs0
  have hs0 : 0 < s := hs0
  have hline : HasDerivAt (fun s : ℝ => p + s • (ω : E3)) (ω : E3) s := by
    simpa using ((hasDerivAt_id s).smul_const (ω : E3)).const_add p
  have hder : deriv (f ∘ fun s : ℝ => p + s • (ω : E3)) s
      = fderiv ℝ f (p + s • (ω : E3)) (ω : E3) :=
    (hd.hasFDerivAt.comp_hasDerivAt s hline).deriv
  rw [hder, ← ENNReal.ofReal_mul (sq_nonneg s), add_sub_cancel_left, norm_smul, hn, mul_one,
    norm_of_nonneg hs0.le, mul_div_cancel₀ _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
  rw [hn, mul_one]

/-! ### The capacity -/

variable [Fintype ι]

/-- `ψ⁴ ≥ 16 ∑ αᵢ² / rᵢ²`, since `(1 + u)² ≥ 4u`. -/
theorem sum_sq_div_le_brillLindquist_pow {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (c : ι → E3) (x : E3) :
    ∑ i, 16 * α i ^ 2 / ‖x - c i‖ ^ 2 ≤ brillLindquist α c x ^ 4 := by
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ α i / ‖x - c i‖ := fun i _ =>
    div_nonneg (hα i) (norm_nonneg _)
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg hnn
  have h2 : 0 ≤ ∑ i, α i / ‖x - c i‖ := sum_nonneg hnn
  have h3 : ∑ i, 16 * α i ^ 2 / ‖x - c i‖ ^ 2 = 16 * ∑ i, (α i / ‖x - c i‖) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [div_pow, mul_div_assoc]
  rw [h3, brillLindquist]
  set u := ∑ i, α i / ‖x - c i‖
  have h4 : 4 * u ≤ (1 + u) ^ 2 := by nlinarith [sq_nonneg (1 - u)]
  calc 16 * ∑ i, (α i / ‖x - c i‖) ^ 2 ≤ (4 * u) ^ 2 := by linarith
    _ ≤ ((1 + u) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = (1 + u) ^ 4 := by ring

/-- **Lower bound for the capacity, at any distance:** `64π ∑ αᵢ² ≤ enclosingCapacity`. In terms
of `mᵢ = 2 αᵢ` the left side is `16π ∑ mᵢ²`. -/
theorem sum_sq_le_enclosingCapacity {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (c : ι → E3) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2) ≤ enclosingCapacity (brillLindquist α c) c := by
  refine le_iInf fun f => le_iInf fun ⟨K, hf⟩ => le_iInf fun hs => le_iInf fun h1 => ?_
  have hfm : Measurable fun x => ‖fderiv ℝ f x‖ := (measurable_fderiv ℝ f).norm
  have hm : ∀ i, Measurable fun x : E3 =>
      ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := fun i =>
    (hfm.div (by fun_prop)).ennreal_ofReal
  calc ENNReal.ofReal (64 * π * ∑ i, α i ^ 2)
      = ∑ i, ENNReal.ofReal (16 * α i ^ 2) * ENNReal.ofReal (4 * π) := by
        rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        refine sum_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ∑ i, ENNReal.ofReal (16 * α i ^ 2) *
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := by
        gcongr with i
        exact four_pi_le_lintegral_fderiv_div_sq hf hs (h1 i).self_of_nhds
    _ = ∫⁻ x, ∑ i, ENNReal.ofReal (16 * α i ^ 2) *
          ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := by
        rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
        exact sum_congr rfl fun i _ => (lintegral_const_mul _ (hm i)).symm
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        simp only [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 16 * α _ ^ 2)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
          (sum_sq_div_le_brillLindquist_pow hα c x) (norm_nonneg _))
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring

/-- The lower bound as a mass: `√(∑ mᵢ²) ≤ penroseMass C` with `mᵢ = 2 αᵢ`. -/
theorem sqrt_sum_sq_le_penroseMass_capacity [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (c : ι → E3) :
    √(∑ i, (2 * α i) ^ 2) ≤ penroseMass (enclosingCapacity (brillLindquist α c) c).toReal := by
  have h := (ENNReal.ofReal_le_iff_le_toReal (enclosingCapacity_ne_top hα)).1
    (sum_sq_le_enclosingCapacity (fun i => (hα i).le) c)
  refine Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).2 (le_trans (le_of_eq ?_) h))
  simp only [mul_pow, ← mul_sum]
  ring

/-- **One puncture:** the capacity is exactly `64π α² = 16π M²` with `M = 2α`, the area of the
Schwarzschild horizon. -/
theorem enclosingCapacity_single [Unique ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    enclosingCapacity (brillLindquist α c) c = ENNReal.ofReal (64 * π * α default ^ 2) := by
  refine le_antisymm ?_ ?_
  · have h := capacity_penrose_closer (c := c) hα fun i j hij =>
      absurd (Subsingleton.elim i j) hij
    have h0 := hα default
    rw [Fintype.sum_unique, penroseMass_le_iff (by positivity)] at h
    rw [← ENNReal.ofReal_toReal (enclosingCapacity_ne_top (c := c) hα)]
    exact ENNReal.ofReal_le_ofReal (h.trans_eq (by ring))
  · simpa only [Fintype.sum_unique] using
      sum_sq_le_enclosingCapacity (fun i => (hα i).le) c

end Penrose.Area

end
