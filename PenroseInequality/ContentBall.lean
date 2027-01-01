/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Polar
public import PenroseInequality.EnclosingArea

/-!
# The outer content of a ball is the area of its sphere

For a continuous conformal factor `ψ`, the outer content of a closed ball with weight `ψ⁴` is the
area `∫ r² ψ⁴ dω` of the coordinate sphere in the metric `ψ⁴ δ`, and the `liminf` in the
definition is a limit. For `ψ = 1` the value is `4π r²`.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-- The integral of `ψ⁴` over a spherical shell. -/
theorem lintegral_shell {ψ : E3 → ℝ} (hψ : Measurable ψ) (c : E3) {R h : ℝ} (hR : 0 < R)
    (hh : 0 < h) : ∫⁻ x in cthickening h (closedBall c R) \ closedBall c R, areaWeight ψ x
      = ∫⁻ ω : sphere (0 : E3) 1, (∫⁻ r in Ioc R (R + h),
        ENNReal.ofReal (r ^ 2 * ψ (c + r • (ω : E3)) ^ 4)) ∂(volume : Measure E3).toSphere := by
  have hA : MeasurableSet (cthickening h (closedBall c R) \ closedBall c R) :=
    isClosed_cthickening.measurableSet.diff isClosed_closedBall.measurableSet
  have hw : Measurable (areaWeight ψ) := (hψ.pow_const 4).ennreal_ofReal
  rw [← lintegral_indicator hA, lintegral_polar (hw.indicator hA) c]
  refine lintegral_congr fun ω => ?_
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
      * (cthickening h (closedBall c R) \ closedBall c R).indicator (areaWeight ψ)
        (c + r • (ω : E3))
      = (Ioc R (R + h)).indicator
        (fun r => ENNReal.ofReal (r ^ 2 * ψ (c + r • (ω : E3)) ^ 4)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    have h2 : c + r • (ω : E3) ∈ cthickening h (closedBall c R) \ closedBall c R
        ↔ r ∈ Ioc R (R + h) := by
      rw [cthickening_closedBall hh.le hR.le, Set.mem_sdiff, mem_closedBall, mem_closedBall,
        dist_eq_norm, add_sub_cancel_left, norm_ray hr0.le, mem_Ioc, not_le, add_comm h, and_comm]
    by_cases h3 : r ∈ Ioc R (R + h)
    · rw [indicator_of_mem h3, indicator_of_mem (h2.2 h3), areaWeight,
        ENNReal.ofReal_mul (by positivity)]
    · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 (h2.1 h4), mul_zero]
  have h3 : Ioc R (R + h) ⊆ Ioi 0 := fun r hr => hR.trans hr.1
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 h3]

/-- Uniform continuity of the area density near the sphere. -/
theorem exists_density_close {ψ : E3 → ℝ} {c : E3} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hc : ContinuousOn ψ (closedBall c (R + δ) \ ball c R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ r, R < r → r < R + η → ∀ ω : sphere (0 : E3) 1,
      |r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 - R ^ 2 * ψ (c + R • (ω : E3)) ^ 4| < ε := by
  have hK : IsCompact (closedBall c (R + δ) \ ball c R) :=
    (isCompact_closedBall _ _).diff isOpen_ball
  have h1 : ContinuousOn (fun x => ‖x - c‖ ^ 2 * ψ x ^ 4) (closedBall c (R + δ) \ ball c R) :=
    ContinuousOn.mul (by fun_prop) (hc.pow 4)
  obtain ⟨η, hη, h2⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous h1) ε hε
  refine ⟨min η δ, lt_min hη hδ, fun r hr1 hr2 ω => ?_⟩
  have h3 : ∀ s, R ≤ s → s ≤ R + δ → c + s • (ω : E3) ∈ closedBall c (R + δ) \ ball c R := by
    intro s hs1 hs2
    have h4 : dist (c + s • (ω : E3)) c = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_ray (hR.le.trans hs1)]
    exact ⟨by rwa [mem_closedBall, h4], by rwa [mem_ball, h4, not_lt]⟩
  have h5 := h2 _ (h3 r hr1.le (by linarith [min_le_right η δ])) _
    (h3 R le_rfl (by linarith)) (by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_ray (by linarith)]
      linarith [min_le_left η δ])
  rwa [Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left, norm_ray (hR.trans hr1).le,
    norm_ray hR.le] at h5

theorem ofReal_conformalSphereArea {ψ : E3 → ℝ} {c : E3} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hc : ContinuousOn ψ (closedBall c (R + δ) \ ball c R)) :
    Measurable (fun ω : sphere (0 : E3) 1 =>
        ENNReal.ofReal (R ^ 2 * ψ (c + R • (ω : E3)) ^ 4)) ∧
      ENNReal.ofReal (conformalSphereArea ψ c R) = ∫⁻ ω : sphere (0 : E3) 1,
        ENNReal.ofReal (R ^ 2 * ψ (c + R • (ω : E3)) ^ 4) ∂(volume : Measure E3).toSphere := by
  have h1 : Continuous fun ω : sphere (0 : E3) 1 => ψ (c + R • (ω : E3)) := by
    refine hc.comp_continuous (by fun_prop) fun ω => ?_
    have h4 : dist (c + R • (ω : E3)) c = R := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_ray hR.le]
    exact ⟨by rw [mem_closedBall, h4]; linarith, by rw [mem_ball, h4]; exact lt_irrefl R⟩
  have h2 : Continuous fun ω : sphere (0 : E3) 1 => R ^ 2 * ψ (c + R • (ω : E3)) ^ 4 :=
    continuous_const.mul (h1.pow 4)
  refine ⟨h2.measurable.ennreal_ofReal, ?_⟩
  exact ofReal_integral_eq_lintegral_ofReal
    (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun ω => by positivity)

/-- **The content of a ball is the area of its boundary sphere**, as a limit. -/
theorem tendsto_shell {ψ : E3 → ℝ} (hψ : Measurable ψ) {c : E3} {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) (hc : ContinuousOn ψ (closedBall c (R + δ) \ ball c R)) :
    Tendsto (fun h : ℝ => (∫⁻ x in cthickening h (closedBall c R) \ closedBall c R,
      areaWeight ψ x) / ENNReal.ofReal h) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (conformalSphereArea ψ c R))) := by
  obtain ⟨hm, harea⟩ := ofReal_conformalSphereArea hR hδ hc
  rw [ENNReal.tendsto_nhds ENNReal.ofReal_ne_top]
  intro e he
  obtain ⟨q, hq0, hqe⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  have hq : (0 : ℝ) < q := by exact_mod_cast hq0
  have hp := Real.pi_pos
  set ε : ℝ := q / (4 * Real.pi) with hεdef
  have hε : 0 < ε := by positivity
  have hqε : ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.pi) ≤ e := by
    rw [← ENNReal.ofReal_mul hε.le, hεdef, div_mul_cancel₀ _ (by positivity),
      ENNReal.ofReal_coe_nnreal]
    exact hqe.le
  obtain ⟨η, hη, hclose⟩ := exists_density_close hR hδ hc hε
  filter_upwards [Ioo_mem_nhdsGT hη] with h hh
  have hh0 : 0 < h := hh.1
  have hne : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hh0).ne'
  have hconst : ∀ a : ℝ≥0∞, ∫⁻ _r in Ioc R (R + h), a = a * ENNReal.ofReal h := fun a => by
    rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]
  rw [lintegral_shell hψ c hR hh0]
  have hadd : ∫⁻ ω : sphere (0 : E3) 1, (ENNReal.ofReal (R ^ 2 * ψ (c + R • (ω : E3)) ^ 4)
      + ENNReal.ofReal ε) * ENNReal.ofReal h ∂(volume : Measure E3).toSphere
      = (ENNReal.ofReal (conformalSphereArea ψ c R)
        + ENNReal.ofReal ε * ENNReal.ofReal (4 * Real.pi)) * ENNReal.ofReal h := by
    rw [lintegral_mul_const _ (hm.add_const _), lintegral_add_right _ measurable_const,
      ← harea, lintegral_const, toSphere_univ]
  constructor
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.sub_mul fun _ _ => ENNReal.ofReal_ne_top, tsub_le_iff_right, harea,
      ← lintegral_mul_const _ hm]
    have h1 : ∀ ω : sphere (0 : E3) 1,
        ENNReal.ofReal (R ^ 2 * ψ (c + R • (ω : E3)) ^ 4) * ENNReal.ofReal h
        ≤ (∫⁻ r in Ioc R (R + h), ENNReal.ofReal (r ^ 2 * ψ (c + r • (ω : E3)) ^ 4))
          + ENNReal.ofReal ε * ENNReal.ofReal h := by
      intro ω
      rw [← hconst, ← hconst, ← lintegral_add_right _ measurable_const]
      refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
      have h2 := abs_lt.1 (hclose r hr.1 (by linarith [hr.2, hh.2]) ω)
      rw [← ENNReal.ofReal_add (by positivity) hε.le]
      exact ENNReal.ofReal_le_ofReal (by linarith [h2.1])
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, toSphere_univ, mul_right_comm]
    gcongr
  · refine ENNReal.div_le_of_le_mul ?_
    calc _ ≤ ∫⁻ ω : sphere (0 : E3) 1, (ENNReal.ofReal (R ^ 2 * ψ (c + R • (ω : E3)) ^ 4)
          + ENNReal.ofReal ε) * ENNReal.ofReal h ∂(volume : Measure E3).toSphere := by
          refine lintegral_mono fun ω => ?_
          rw [← hconst]
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have h2 := abs_lt.1 (hclose r hr.1 (by linarith [hr.2, hh.2]) ω)
          rw [← ENNReal.ofReal_add (by positivity) hε.le]
          exact ENNReal.ofReal_le_ofReal (by linarith [h2.2])
      _ ≤ _ := by
          rw [hadd]
          gcongr

/-- The content of a closed ball with weight `ψ⁴` is the area of the coordinate sphere. -/
theorem outerContent_closedBall {ψ : E3 → ℝ} (hψ : Measurable ψ) {c : E3} {R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hc : ContinuousOn ψ (closedBall c (R + δ) \ ball c R)) :
    outerContent (areaWeight ψ) (closedBall c R)
      = ENNReal.ofReal (conformalSphereArea ψ c R) :=
  (tendsto_shell hψ hR hδ hc).liminf_eq

/-- With weight `1`, the content of a ball of radius `R` is `4π R²`. -/
theorem outerContent_one_closedBall (c : E3) {R : ℝ} (hR : 0 < R) :
    outerContent (fun _ => 1) (closedBall c R) = ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have h := outerContent_closedBall (ψ := fun _ => 1) measurable_const (c := c) hR one_pos
    continuousOn_const
  have h1 : areaWeight (fun _ => 1) = fun _ => 1 := by
    ext x
    simp [areaWeight]
  rw [h1] at h
  rw [h, conformalSphereArea, integral_const, sphere_measure_univ]
  simp

end Penrose

end
