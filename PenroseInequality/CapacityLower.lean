/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# A lower bound for the capacity, sharp for one black hole

For every Brill–Lindquist datum and every puncture, `64 π αᵢ² ≤ enclosingCapacity`. So the
capacity is positive. For one black hole it is exactly `64 π α² = 16 π M²`: the area of the
Schwarzschild horizon, and equality in the Penrose inequality.

On the ray from `cᵢ` in direction `ω` we have `s² ψ⁴ ≥ ((s + αᵢ)² / s)² ≥ 16 αᵢ²`, and `f` falls
from `1` to `0`. By Rademacher's theorem `f` is differentiable almost everywhere on almost
every ray, so the fundamental theorem of calculus bounds `∫ |∇f| ds` below by `1`.

This is about the capacity. That it bounds the least enclosing area is on paper only.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal

/-- Almost every ray from `c` meets a null set in a null set. -/
theorem ae_ray_of_ae {p : E3 → Prop} (c : E3) (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ x : E3, p x) :
    ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
      ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0), p (c + s • (ω : E3)) := by
  have hF : Measurable ({x | p x}ᶜ.indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hp.compl
  have h0 : ∫⁻ x, {x | p x}ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := by
    rw [lintegral_indicator hp.compl, setLIntegral_const, one_mul]
    exact h
  have hm : Measurable fun q : sphere (0 : E3) 1 × ℝ => ENNReal.ofReal (q.2 ^ 2) *
      {x | p x}ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (c + q.2 • (q.1 : E3)) :=
    Measurable.mul (by fun_prop) (hF.comp (by fun_prop))
  rw [lintegral_polar c hF, lintegral_eq_zero_iff hm.lintegral_prod_right'] at h0
  filter_upwards [h0] with ω hω
  have hmω := hm.comp (measurable_prodMk_left (x := ω))
  have h1 := (lintegral_eq_zero_iff hmω).1 hω
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with s hs hs0
  by_contra hns
  have hs0 : 0 < s := hs0
  have h2 : ENNReal.ofReal (s ^ 2) * 1 = 0 := by
    simpa [indicator_of_mem (show c + s • (ω : E3) ∈ {x | p x}ᶜ from hns)] using hs
  rw [mul_one, ENNReal.ofReal_eq_zero] at h2
  have := sq_pos_of_pos hs0
  linarith

/-- On a ray where `f` is almost everywhere differentiable and falls from `1` to `0`, the
integral of `|∇f|` is at least `1`. -/
theorem one_le_lintegral_ray {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hsupp : HasCompactSupport f) {c : E3} (hc : f c = 1) (ω : sphere (0 : E3) 1)
    (hd : ∀ᵐ s : ℝ ∂volume.restrict (Set.Ioi 0), DifferentiableAt ℝ f (c + s • (ω : E3))) :
    1 ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ‖fderiv ℝ f (c + s • (ω : E3))‖ := by
  have hω := norm_eq_of_mem_sphere ω
  set g : ℝ → ℝ := fun s => f (c + s • (ω : E3)) with hg
  have hray : LipschitzWith 1 fun s : ℝ => c + s • (ω : E3) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hω, mul_one, NNReal.coe_one,
        one_mul, dist_eq_norm]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall c
  set b := max R 0 + 1
  have hb : 0 < b := by positivity
  have hgb : g b = 0 := by
    change f (c + b • (ω : E3)) = 0
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := hR h
    rw [mem_closedBall, dist_self_add_left, norm_smul, hω, mul_one, norm_of_nonneg hb.le] at h1
    linarith [le_max_left R 0]
  have hg0 : g 0 = 1 := by simp [hg, hc]
  have hftc := ((hf.comp hray).lipschitzOnWith (s := uIcc 0 b)).absolutelyContinuousOnInterval
    |>.integral_deriv_eq_sub
  have hftc : ∫ s in (0 : ℝ)..b, deriv g s = -1 := by
    rw [show deriv g = deriv (f ∘ fun s : ℝ => c + s • (ω : E3)) from rfl, hftc]
    change g b - g 0 = -1
    rw [hgb, hg0]
    norm_num
  rw [intervalIntegral.integral_of_le hb.le] at hftc
  calc (1 : ℝ≥0∞) = ‖∫ s in Set.Ioc 0 b, deriv g s‖ₑ := by rw [hftc]; simp
    _ ≤ ∫⁻ s in Set.Ioc 0 b, ‖deriv g s‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s in Set.Ioi 0, ‖deriv g s‖ₑ :=
        lintegral_mono_set Set.Ioc_subset_Ioi_self
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hd] with s hs
        have h1 : HasDerivAt (fun s : ℝ => c + s • (ω : E3)) (ω : E3) s := by
          simpa using ((hasDerivAt_id s).smul_const (ω : E3)).const_add c
        have h2 : deriv g s = fderiv ℝ f (c + s • (ω : E3)) (ω : E3) :=
          (hs.hasFDerivAt.comp_hasDerivAt s h1).deriv
        rw [h2, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa [hω] using (fderiv ℝ f (c + s • (ω : E3))).le_opNorm (ω : E3)

variable {ι : Type*} [Fintype ι]

/-- `16 αᵢ² ≤ s² ψ⁴` on the sphere of radius `s` about `cᵢ`, for every `s > 0`. -/
theorem sixteen_sq_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) (i : ι) {s : ℝ} (hs : 0 < s)
    (ω : sphere (0 : E3) 1) :
    16 * α i ^ 2 ≤ s ^ 2 * brillLindquist α c (c i + s • (ω : E3)) ^ 4 := by
  have hi := hα i
  have h1 : 1 + α i / s ≤ brillLindquist α c (c i + s • (ω : E3)) := by
    have h := single_le_sum (f := fun j => α j / ‖c i + s • (ω : E3) - c j‖)
      (fun j _ => div_nonneg (hα j).le (norm_nonneg _)) (Finset.mem_univ i)
    simp only [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      norm_of_nonneg hs.le] at h
    rw [brillLindquist]
    linarith
  have h2 : 4 * α i ≤ s * (1 + α i / s) ^ 2 := by
    have h3 : s * (1 + α i / s) ^ 2 = 4 * α i + (s - α i) ^ 2 / s := by
      field_simp
      ring
    rw [h3]
    have : 0 ≤ (s - α i) ^ 2 / s := by positivity
    linarith
  calc 16 * α i ^ 2 = (4 * α i) ^ 2 := by ring
    _ ≤ (s * (1 + α i / s) ^ 2) ^ 2 := by gcongr
    _ = s ^ 2 * (1 + α i / s) ^ 4 := by ring
    _ ≤ _ := by gcongr

/-- **Lower bound.** Every puncture contributes at least its Schwarzschild horizon area:
`64 π αᵢ² ≤ enclosingCapacity`. -/
theorem le_enclosingCapacity {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) (i : ι) :
    ENNReal.ofReal (64 * π * α i ^ 2) ≤ enclosingCapacity (brillLindquist α c) c := by
  refine le_iInf fun f => le_iInf fun hlip => le_iInf fun hsupp => le_iInf fun hone => ?_
  obtain ⟨K, hK⟩ := hlip
  have hF : Measurable fun x => ENNReal.ofReal (brillLindquist α c x ^ 4 * ‖fderiv ℝ f x‖) :=
    (((brillLindquist_measurable α c).pow_const 4).mul
      (measurable_fderiv ℝ f).norm).ennreal_ofReal
  have hsph : (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * π) := by
    rw [← sphere_measure_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_polar (c i) hF]
  calc ENNReal.ofReal (64 * π * α i ^ 2)
      = ∫⁻ _ω : sphere (0 : E3) 1, ENNReal.ofReal (16 * α i ^ 2)
          ∂(volume : Measure E3).toSphere := by
        rw [lintegral_const, hsph, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ray_of_ae (c i) (measurableSet_of_differentiableAt ℝ f)
          hK.ae_differentiableAt] with ω hω
        calc ENNReal.ofReal (16 * α i ^ 2)
            ≤ ENNReal.ofReal (16 * α i ^ 2) * ∫⁻ s in Set.Ioi (0 : ℝ),
                ENNReal.ofReal ‖fderiv ℝ f (c i + s • (ω : E3))‖ :=
              le_mul_of_one_le_right' (one_le_lintegral_ray hK hsupp (hone i).self_of_nhds ω hω)
          _ = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (16 * α i ^ 2) *
                ENNReal.ofReal ‖fderiv ℝ f (c i + s • (ω : E3))‖ :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ ≤ _ := by
              refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg s),
                ← mul_assoc]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (sixteen_sq_le hα i hs ω) (norm_nonneg _))

/-- The capacity is positive for every Brill–Lindquist datum. -/
theorem enclosingCapacity_pos [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    0 < enclosingCapacity (brillLindquist α c) c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := hα i
  exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le (le_enclosingCapacity hα i)

/-- **One black hole.** The capacity is exactly `64 π α² = 16 π M²`, with `M = 2 α`. -/
theorem enclosingCapacity_one [Unique ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    enclosingCapacity (brillLindquist α c) c = ENNReal.ofReal (16 * π * (2 * α default) ^ 2) := by
  have hlow := le_enclosingCapacity (c := c) hα default
  have hup := capacity_penrose_closer (c := c) hα fun i j hij => absurd (Subsingleton.elim i j) hij
  have hi := hα default
  rw [Fintype.sum_unique, penroseMass_le_iff (by positivity)] at hup
  refine le_antisymm (ENNReal.le_ofReal_iff_toReal_le (enclosingCapacity_ne_top hα)
    (by positivity) |>.2 hup) (le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hlow)
  ring

/-- Equality in the Penrose inequality for one black hole. -/
theorem capacity_penrose_eq_one [Unique ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal = 2 * α default := by
  have hi := hα default
  rw [enclosingCapacity_one hα, ENNReal.toReal_ofReal (by positivity), penroseMass,
    mul_div_cancel_left₀ _ (by positivity), sqrt_sq (by positivity)]

end Penrose

end
