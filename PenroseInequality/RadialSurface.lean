/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.TwoHoles

/-!
# Axially symmetric radial surfaces bound the coarea floor

Let `R` be a positive function of `t ∈ [-1, 1]`. The surface `m + R ⟪e, ω⟫ ω`, `ω` on the unit
sphere, has area element `R √(R² + (1 - t²) R'²)`. `IsCoareaFloor.le_radial` shows that a
coarea floor is at most its area in the metric `ψ⁴ δ`, if it encloses the punctures. No surface
integral is used: the right side is an integral over the unit sphere.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace Radial

/-- The axis coordinate of the direction of `y`. -/
noncomputable def axis (e y : E3) : ℝ := ⟪e, y⟫ / ‖y‖

variable {e : E3}

theorem axis_mem (he : ‖e‖ = 1) (y : E3) : axis e y ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm e y
  rw [he, one_mul] at h
  refine abs_le.1 ?_
  rw [axis, abs_div, abs_norm]
  exact div_le_one_of_le₀ h (norm_nonneg y)

theorem axis_sphere (ω : sphere (0 : E3) 1) : axis e ω = ⟪e, (ω : E3)⟫ := by
  rw [axis, norm_eq_of_mem_sphere ω, div_one]

theorem axis_smul {s : ℝ} (hs : 0 < s) (y : E3) : axis e (s • y) = axis e y := by
  rw [axis, axis, real_inner_smul_right, norm_smul, norm_of_nonneg hs.le,
    mul_div_mul_left _ _ hs.ne']

theorem measurable_axis (e : E3) : Measurable (axis e) := by
  unfold axis
  fun_prop

theorem axis_lipschitz (he : ‖e‖ = 1) (x y : E3) :
    ‖y‖ * |axis e x - axis e y| ≤ 2 * ‖x - y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h0 : ‖y‖ * |axis e x - axis e y| = |‖y‖ * (axis e x - axis e y)| := by
    rw [abs_mul, abs_norm]
  rw [h0]
  have h1 : ‖y‖ * (axis e x - axis e y) = (‖y‖ - ‖x‖) * axis e x + ⟪e, x - y⟫ := by
    have hx : ‖x‖ * axis e x = ⟪e, x⟫ := by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [axis, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx)]
    have hy2 : ‖y‖ * axis e y = ⟪e, y⟫ := by rw [axis, mul_div_cancel₀ _ hy']
    rw [inner_sub_right, ← hx, ← hy2]
    ring
  rw [h1]
  have h2 : |axis e x| ≤ 1 := abs_le.2 (axis_mem he x)
  have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
  have h4 : |⟪e, x - y⟫| ≤ ‖x - y‖ := by
    have := abs_real_inner_le_norm e (x - y)
    rwa [he, one_mul] at this
  calc _ ≤ |(‖y‖ - ‖x‖) * axis e x| + |⟪e, x - y⟫| := abs_add_le _ _
    _ ≤ ‖x - y‖ * 1 + ‖x - y‖ := by
        rw [abs_mul]
        gcongr
    _ = _ := by ring

/-- Scaling in the radial variable. -/
theorem lintegral_scale {f : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * f s
      = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal (a ^ 3) * f (a * s)) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  set g := (Ioi (0 : ℝ)).indicator fun s => ENNReal.ofReal (s ^ 2) * f s with hg
  have h1 : ∫⁻ s, g s = ENNReal.ofReal a * ∫⁻ s, g (a * s) := by
    have h2 := lintegral_map_equiv (μ := (volume : Measure ℝ)) g
      (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv
    have h3 : ∀ s, (Homeomorph.mulLeft₀ a ha.ne').toMeasurableEquiv s = a * s := fun s => rfl
    simp only [h3] at h2
    rw [← h2]
    have h4 := Real.smul_map_volume_mul_left ha.ne'
    rw [abs_of_pos ha] at h4
    conv_lhs => rw [← h4]
    rw [lintegral_smul_measure, smul_eq_mul]
    rfl
  rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  by_cases hs : 0 < s
  · have has : 0 < a * s := mul_pos ha hs
    rw [hg, indicator_of_mem (by exact has), indicator_of_mem (by exact hs), ← mul_assoc,
      ← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (sq_nonneg s)]
    congr 2
    ring
  · have has : ¬ 0 < a * s := fun h => hs ((mul_pos_iff_of_pos_left ha).1 h)
    rw [hg, indicator_of_notMem (by exact has), indicator_of_notMem (by exact hs), mul_zero]

/-- Change of variables `x = m + R(y) y`, with `R` depending on the direction only. -/
theorem lintegral_radial {R : ℝ → ℝ} (hR : Measurable R) (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t)
    (he : ‖e‖ = 1) (m : E3) {H : E3 → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x = ∫⁻ y, ENNReal.ofReal (R (axis e y) ^ 3) * H (m + R (axis e y) • y) := by
  have hm : Measurable fun y => R (axis e y) := hR.comp (measurable_axis e)
  have hG : Measurable fun y => ENNReal.ofReal (R (axis e y) ^ 3) * H (m + R (axis e y) • y) :=
    (hm.pow_const 3).ennreal_ofReal.mul (hH.comp (measurable_const.add (hm.smul measurable_id)))
  rw [lintegral_polar m hH, lintegral_polar 0 hG]
  refine lintegral_congr fun ω => ?_
  have ha := hR0 _ (axis_mem he ω)
  rw [lintegral_scale (f := fun s => H (m + s • (ω : E3))) ha]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [zero_add, axis_smul (show 0 < s from hs), smul_smul]

/-- The homogeneous function that is `1` on the surface. -/
noncomputable def gauge (R : ℝ → ℝ) (e y : E3) : ℝ := ‖y‖ / R (axis e y)

theorem gauge_smul {R : ℝ → ℝ} (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t) (he : ‖e‖ = 1) (y : E3) :
    gauge R e (R (axis e y) • y) = ‖y‖ := by
  have h := hR0 _ (axis_mem he y)
  rw [gauge, axis_smul h, norm_smul, norm_of_nonneg h.le, mul_div_cancel_left₀ _ h.ne']

theorem gauge_lipschitz {R : ℝ → ℝ} (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t) (he : ‖e‖ = 1)
    {K a : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hRa : ∀ t ∈ Icc (-1 : ℝ) 1, a ≤ R t)
    (hRK : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |R s - R t| ≤ K * |s - t|) (x y : E3) :
    |gauge R e x - gauge R e y| ≤ (1 / a + 2 * K / a ^ 2) * ‖x - y‖ := by
  have hx := axis_mem he x
  have hy := axis_mem he y
  have h1 := hR0 _ hx
  have h2 := hR0 _ hy
  have h3 : gauge R e x - gauge R e y = (‖x‖ - ‖y‖) / R (axis e x)
      + ‖y‖ * (R (axis e y) - R (axis e x)) / (R (axis e x) * R (axis e y)) := by
    rw [gauge, gauge]
    field_simp
    ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [abs_div, abs_of_pos h1, one_div_mul_eq_div]
    exact div_le_div₀ (norm_nonneg _) (abs_norm_sub_norm_le x y) ha (hRa _ hx)
  · rw [abs_div, abs_of_pos (mul_pos h1 h2), abs_mul, abs_norm, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · calc ‖y‖ * |R (axis e y) - R (axis e x)| ≤ ‖y‖ * (K * |axis e y - axis e x|) := by
            gcongr
            exact hRK _ hy _ hx
        _ = K * (‖y‖ * |axis e x - axis e y|) := by rw [abs_sub_comm]; ring
        _ ≤ K * (2 * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (axis_lipschitz he x y) hK
        _ = _ := by ring
    · rw [sq]
      exact mul_le_mul (hRa _ hx) (hRa _ hy) ha.le h1.le

theorem hasFDerivAt_quotient {f g : E3 → ℝ} {f' g' : E3 →L[ℝ] ℝ} {y : E3}
    (hf : HasFDerivAt f f' y) (hg : HasFDerivAt g g' y) (h0 : g y ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((1 / g y) • f' - (f y / g y ^ 2) • g') y := by
  have h := hf.mul ((hasDerivAt_inv h0).comp_hasFDerivAt y hg)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · ext v
    simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, Function.comp]
    field_simp
    ring
  · simp [div_eq_mul_inv]

/-- The gradient of the gauge, away from the origin. -/
theorem norm_fderiv_gauge_le {R R' : ℝ → ℝ} (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t)
    (hd : ∀ t, HasDerivAt R (R' t) t) (he : ‖e‖ = 1) (m : E3) {x : E3} (hx : x - m ≠ 0) :
    ‖fderiv ℝ (fun x => -gauge R e (x - m)) x‖
      ≤ √(R (axis e (x - m)) ^ 2 + (1 - axis e (x - m) ^ 2) * R' (axis e (x - m)) ^ 2)
        / R (axis e (x - m)) ^ 2 := by
  set y := x - m with hy
  set t := axis e y with ht
  have hR := hR0 _ (axis_mem he y)
  rw [← ht] at hR
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn0 : 0 < ‖y‖ := norm_pos_iff.2 hx
  have ht1 : t ^ 2 ≤ 1 := by
    have := axis_mem he y
    rw [← ht] at this
    nlinarith [this.1, this.2]
  set L := innerSL ℝ e
  set N := ‖y‖⁻¹ • innerSL ℝ y
  have hN : HasFDerivAt (fun y : E3 => ‖y‖) N y := by
    have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v
    simp only [N, smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    field_simp
    simp
  have hI : HasFDerivAt (fun y : E3 => ⟪e, y⟫) L y := L.hasFDerivAt
  have hax : HasFDerivAt (axis e) (‖y‖⁻¹ • L - (t / ‖y‖) • N) y := by
    refine (hasFDerivAt_quotient hI hN hn).congr_fderiv ?_
    rw [ht, axis]
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul]
    field_simp
  have hRa : HasFDerivAt (fun y => R (axis e y)) (R' t • (‖y‖⁻¹ • L - (t / ‖y‖) • N)) y :=
    (hd t).comp_hasFDerivAt y hax
  have hg : HasFDerivAt (gauge R e)
      ((1 / R t) • N - (1 / R t ^ 2) • (R' t • (L - t • N))) y := by
    refine (hasFDerivAt_quotient hN hRa hR.ne').congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, smul_eq_mul, ← ht]
    field_simp
  have hF : HasFDerivAt (fun x => -gauge R e (x - m))
      (-((1 / R t) • N - (1 / R t ^ 2) • (R' t • (L - t • N)))) x := by
    have h0 : HasFDerivAt (fun x : E3 => x - m) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const m
    exact (hg.comp x h0).neg
  rw [hF.fderiv, norm_neg]
  have hvec : (1 / R t) • N - (1 / R t ^ 2) • (R' t • (L - t • N))
      = innerSL ℝ ((1 / R t ^ 2) • ((R t + R' t * t) • (‖y‖⁻¹ • y) - R' t • e)) := by
    ext v
    simp only [N, L, sub_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, real_inner_smul_left, inner_sub_left]
    field_simp
    ring
  have huu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hue : ⟪‖y‖⁻¹ • y, e⟫ = t := by
    rw [real_inner_smul_left, real_inner_comm, ht, axis, inv_mul_eq_div]
  rw [hvec, innerSL_apply_norm, norm_smul, norm_of_nonneg (by positivity), one_div,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (le_of_eq ?_) (by positivity)
  rw [← sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real, norm_smul, huu,
    norm_smul, he,
    real_inner_smul_left, real_inner_smul_right, hue, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 1
  ring

/-- Area element of the surface, relative to the unit sphere. -/
noncomputable def element (R R' : ℝ → ℝ) (t : ℝ) : ℝ := R t * √(R t ^ 2 + (1 - t ^ 2) * R' t ^ 2)

end Radial

open Radial

/-- **A coarea floor is at most the area of an enclosing radial surface.** -/
theorem IsCoareaFloor.le_radial {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : Measurable ψ) {R R' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt R (R' t) t) (hR' : Continuous R')
    (hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t) {e : E3} (he : ‖e‖ = 1) (m : E3)
    (hc : ∀ i, Radial.gauge R e (c i - m) < 1)
    (hcont : ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (m + R ⟪e, (ω : E3)⟫ • (ω : E3))) :
    A ≤ ∫ ω : sphere (0 : E3) 1, element R R' ⟪e, (ω : E3)⟫
      * ψ (m + R ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4 ∂(volume : Measure E3).toSphere := by
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hqc : Continuous (element R R') := by unfold element; fun_prop
  have hq0 : ∀ y, 0 ≤ element R R' (axis e y) := fun y =>
    mul_nonneg (hR0 _ (axis_mem he y)).le (sqrt_nonneg _)
  set φ : E3 → ℝ := fun y => ψ (m + R (axis e y) • y) * √√(element R R' (axis e y)) with hφ
  have hφ4 : ∀ y, φ y ^ 4 = element R R' (axis e y) * ψ (m + R (axis e y) • y) ^ 4 := fun y => by
    have h1 : √√(element R R' (axis e y)) ^ 4 = element R R' (axis e y) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt (hq0 y)]
    rw [hφ, mul_pow, h1, mul_comm]
  have hmR : Measurable fun y => R (axis e y) := hRc.measurable.comp (measurable_axis e)
  have hmap : Measurable fun y : E3 => m + R (axis e y) • y :=
    measurable_const.add (hmR.smul measurable_id)
  have hφm : Measurable φ :=
    (hψ.comp hmap).mul (hqc.measurable.comp (measurable_axis e)).sqrt.sqrt
  have hφc : ∀ ω : sphere (0 : E3) 1, ContinuousAt φ (0 + (1 : ℝ) • (ω : E3)) := by
    intro ω
    rw [zero_add, one_smul]
    have h0 : ‖(ω : E3)‖ ≠ 0 := by rw [norm_eq_of_mem_sphere ω]; exact one_ne_zero
    have ha : ContinuousAt (axis e) (ω : E3) :=
      (Continuous.continuousAt (by fun_prop)).div continuous_norm.continuousAt h0
    have h1 : ContinuousAt (fun y : E3 => m + R (axis e y) • y) ω :=
      continuousAt_const.add ((hRc.continuousAt.comp ha).smul continuousAt_id)
    have h2 : ContinuousAt (fun y : E3 => ψ (m + R (axis e y) • y)) ω := by
      refine ContinuousAt.comp (f := fun y : E3 => m + R (axis e y) • y) ?_ h1
      rw [axis_sphere]
      exact hcont ω
    exact h2.mul (hqc.continuousAt.comp ha).sqrt.sqrt
  have hint : Integrable (fun ω : sphere (0 : E3) 1 => (1 : ℝ) ^ 2 *
      φ (0 + (1 : ℝ) • (ω : E3)) ^ 4) (volume : Measure E3).toSphere := by
    have h : Continuous fun ω : sphere (0 : E3) 1 => φ (0 + (1 : ℝ) • (ω : E3)) :=
      continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
        (f := fun ω : sphere (0 : E3) 1 => 0 + (1 : ℝ) • (ω : E3)) (hφc ω) (by fun_prop)
    exact (continuous_const.mul (h.pow 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have harea : conformalSphereArea φ 0 1 = ∫ ω : sphere (0 : E3) 1,
      element R R' ⟪e, (ω : E3)⟫ * ψ (m + R ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4
      ∂(volume : Measure E3).toSphere := by
    rw [conformalSphereArea]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [zero_add, one_smul, one_pow, one_mul, hφ4, axis_sphere]
  rw [← harea]
  suffices H : ∀ δ : ℝ, 0 < δ → A ≤ conformalSphereArea φ 0 1 + 4 * π * δ by
    have hlim : Tendsto (fun δ : ℝ => conformalSphereArea φ 0 1 + 4 * π * δ) (𝓝[>] 0)
        (𝓝 (conformalSphereArea φ 0 1)) := by
      have hc : Continuous fun δ : ℝ => conformalSphereArea φ 0 1 + 4 * π * δ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)
  intro δ hδ
  obtain ⟨η, hη, hclose⟩ := Metric.eventually_nhds_iff.1 (exists_shell_close hδ hφc)
  set ε := η / 2
  have hε : 0 < ε := by positivity
  have hcl : ∀ ω : sphere (0 : E3) 1, ∀ s ∈ Icc (1 : ℝ) (1 + ε),
      s ^ 2 * φ (0 + s • (ω : E3)) ^ 4 ≤ 1 ^ 2 * φ (0 + (1 : ℝ) • (ω : E3)) ^ 4 + δ :=
    fun ω s hs => by
      refine (hclose ?_ ω).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      have : ε < η := half_lt_self hη
      linarith [hs.2]
  have hshell := lintegral_shell_le hφm 0 one_pos hε.le hδ.le hint hcl
  obtain ⟨a, ha, hRa⟩ : ∃ a, 0 < a ∧ ∀ t ∈ Icc (-1 : ℝ) 1, a ≤ R t := by
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hRc.continuousOn
    exact ⟨R t, hR0 t ht, fun s hs => hmin hs⟩
  obtain ⟨b, hRb⟩ : ∃ b, ∀ t ∈ Icc (-1 : ℝ) 1, R t ≤ b := by
    obtain ⟨t, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hRc.continuousOn
    exact ⟨R t, fun s hs => hmax hs⟩
  obtain ⟨K, hRK⟩ : ∃ K, ∀ t ∈ Icc (-1 : ℝ) 1, |R' t| ≤ K := by
    obtain ⟨t, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hR'.abs.continuousOn
    exact ⟨|R' t|, fun s hs => hmax hs⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hRK 0 (by norm_num))
  have hRlip : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |R s - R t| ≤ K * |s - t| :=
    fun s hs t ht => by
      have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hRK x hx) ht hs
      simpa [Real.norm_eq_abs] using this
  set F : E3 → ℝ := fun x => -Radial.gauge R e (x - m) with hF
  have hFlip : LipschitzWith (Real.toNNReal (1 / a + 2 * K / a ^ 2)) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hF, neg_sub_neg, abs_sub_comm, Real.coe_toNNReal _ (by positivity),
      dist_eq_norm]
    refine (gauge_lipschitz hR0 he ha hK0 hRa hRlip _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
  have hFc := hFlip.continuous
  set f := bandCut F (-(1 + ε)) ε with hf
  have hlip : ∃ K, LipschitzWith K f := ⟨_, bandCut_lipschitz hFlip _ hε⟩
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall m ((1 + ε) * b)) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    have h1 := hR0 _ (axis_mem he (x - m))
    have h2 : 1 + ε < Radial.gauge R e (x - m) := by
      rw [Radial.gauge, lt_div_iff₀ h1]
      refine lt_of_le_of_lt ?_ hx
      gcongr
      exact hRb _ (axis_mem he (x - m))
    have h3 : (F x - -(1 + ε)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [hF]; linarith) hε.le
    exact max_eq_left ((min_le_right _ _).trans h3)
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := by
    intro i
    have h1 : -1 < F (c i) := by simp only [hF]; linarith [hc i]
    filter_upwards [hFc.continuousAt.eventually_const_lt h1] with x hx
    have h3 : 1 ≤ (F x - -(1 + ε)) / ε := (one_le_div hε).2 (by linarith)
    rw [hf, bandCut, min_eq_left h3, max_eq_right zero_le_one]
  set J : E3 → ℝ := fun y =>
    √(R (axis e y) ^ 2 + (1 - axis e y ^ 2) * R' (axis e y) ^ 2) / R (axis e y) ^ 2 with hJ
  have hJm : Measurable J := by
    have h1 : Measurable fun y => R' (axis e y) := hR'.measurable.comp (measurable_axis e)
    have h2 := measurable_axis e
    exact (((hmR.pow_const 2).add ((measurable_const.sub (h2.pow_const 2)).mul
      (h1.pow_const 2))).sqrt).div (hmR.pow_const 2)
  have hgm : Measurable fun y => Radial.gauge R e (y - m) := by
    have h1 : Measurable (Radial.gauge R e) := measurable_norm.div hmR
    exact h1.comp (by fun_prop)
  set T : Set E3 := {x | Radial.gauge R e (x - m) ∈ Icc 1 (1 + ε)} with hT
  have hTm : MeasurableSet T := measurableSet_Icc.preimage hgm
  set H : E3 → ℝ≥0∞ := T.indicator fun x => ENNReal.ofReal (ψ x ^ 4 * J (x - m) / ε) with hH
  have hHm : Measurable H := by
    have h1 : Measurable fun x : E3 => J (x - m) := hJm.comp (by fun_prop)
    exact (((hψ.pow_const 4).mul h1).div_const ε).ennreal_ofReal.indicator hTm
  have hpt : ∀ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≤ H x := by
    intro x
    have h4 : 0 ≤ ψ x ^ 4 := by positivity
    have h1 := norm_fderiv_bandCut_le hFc (-(1 + ε)) hε x
    by_cases hx : x ∈ {x | F x ∈ Ioc (-(1 + ε)) (-(1 + ε) + ε)}
    · have hx1 : 1 ≤ Radial.gauge R e (x - m) ∧ Radial.gauge R e (x - m) ≤ 1 + ε := by
        have h5 : -(1 + ε) < F x := hx.1
        have h6 : F x ≤ -(1 + ε) + ε := hx.2
        simp only [hF] at h5 h6
        constructor <;> linarith
      have hmem : x ∈ T := hx1
      have hne : x - m ≠ 0 := fun h => by
        have := hx1.1
        rw [h, Radial.gauge, norm_zero, zero_div] at this
        linarith
      rw [indicator_of_mem hx] at h1
      rw [hH, indicator_of_mem hmem]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) h4
      gcongr
      exact norm_fderiv_gauge_le hR0 hd he m hne
    · rw [indicator_of_notMem hx] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hJH : ∫⁻ x, H x
      = ENNReal.ofReal (1 / ε) * ∫⁻ y in shell 0 1 ε, ENNReal.ofReal (φ y ^ 4) := by
    rw [lintegral_radial hRc.measurable hR0 he m hHm,
      ← lintegral_indicator (measurableSet_shell _ _ _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have h1 := hR0 _ (axis_mem he y)
    have h2 : m + R (axis e y) • y ∈ T ↔ y ∈ shell 0 1 ε := by
      have h3 : Radial.gauge R e (m + R (axis e y) • y - m) = ‖y - 0‖ := by
        rw [add_sub_cancel_left, gauge_smul hR0 he, sub_zero]
      change Radial.gauge R e _ ∈ Icc 1 (1 + ε) ↔ ‖y - 0‖ ∈ Icc 1 (1 + ε)
      rw [h3]
    by_cases hy : y ∈ shell 0 1 ε
    · rw [hH, indicator_of_mem (h2.2 hy), indicator_of_mem hy, add_sub_cancel_left,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hφ4]
      congr 1
      simp only [hJ, axis_smul h1, element]
      field_simp
    · rw [hH, indicator_of_notMem (fun h => hy (h2.1 h)), indicator_of_notMem hy, mul_zero,
        mul_zero]
  have h := (hA f hlip hsupp hone).trans ((lintegral_mono hpt).trans
    (hJH.le.trans (mul_le_mul_right hshell _)))
  have hpos : 0 ≤ conformalSphereArea φ 0 1 + 4 * π * δ := by
    have := conformalSphereArea_nonneg φ 0 1
    positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, one_div_mul_cancel hε.ne', one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 h

end Penrose

end
