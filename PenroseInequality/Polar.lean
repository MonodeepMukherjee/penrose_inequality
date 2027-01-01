/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.OuterContent

/-!
# Polar coordinates and a lower bound for the outer content

If `w ≥ m / |x - c|²` outside a compact set `K` that contains `c`, then the outer content of `K`
is at least `4π m`: on every ray from `c`, the segment of length `h` after the last point of `K`
lies in the `h`-neighbourhood of `K`.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

theorem toSphere_univ : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [← sphere_measure_univ, ofReal_measureReal]

/-- Integration in polar coordinates about the origin. -/
theorem lintegral_polar_zero {G : E3 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ ω : sphere (0 : E3) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * G (r • (ω : E3))) ∂(volume : Measure E3).toSphere := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E3 - 1 = 2 by simp] at hmp
  have hm : Measurable fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) =>
      G ((p.2 : ℝ) • (p.1 : E3)) := hG.comp (by fun_prop)
  have h1 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : E3)))
  have h2 : ∀ x : ({0}ᶜ : Set E3), G (((homeomorphUnitSphereProd E3 x).2 : ℝ)
      • ((homeomorphUnitSphereProd E3 x).1 : E3)) = G x := by
    intro x
    have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
      smul_smul, mul_inv_cancel₀ hx, one_smul]
  simp only [h2] at h1
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton,
    lintegral_prod _ hm.aemeasurable] at h1
  rw [h1]
  refine lintegral_congr fun ω => ?_
  have h3 : Measurable fun r : Ioi (0 : ℝ) => G ((r : ℝ) • (ω : E3)) := hG.comp (by fun_prop)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h3]
  exact lintegral_subtype_comap measurableSet_Ioi
    fun r : ℝ => ENNReal.ofReal (r ^ 2) * G (r • (ω : E3))

/-- Integration in polar coordinates about `c`. -/
theorem lintegral_polar {G : E3 → ℝ≥0∞} (hG : Measurable G) (c : E3) :
    ∫⁻ x, G x = ∫⁻ ω : sphere (0 : E3) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * G (c + r • (ω : E3))) ∂(volume : Measure E3).toSphere := by
  rw [← lintegral_add_left_eq_self G c]
  exact lintegral_polar_zero (G := fun x => G (c + x)) (hG.comp (by fun_prop))

theorem norm_ray {r : ℝ} (hr : 0 ≤ r) (ω : sphere (0 : E3) 1) : ‖r • (ω : E3)‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere, mul_one]

/-- The last point of a compact set on a ray. -/
theorem exists_last {K : Set E3} (hK : IsCompact K) {c : E3} (hc : c ∈ K)
    (ω : sphere (0 : E3) 1) : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ c + r₀ • (ω : E3) ∈ K ∧
      ∀ r, r₀ < r → c + r • (ω : E3) ∉ K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall c
  have hS : IsCompact {r : ℝ | 0 ≤ r ∧ c + r • (ω : E3) ∈ K} := by
    refine isCompact_Icc.of_isClosed_subset (isClosed_Ici.inter
      (hK.isClosed.preimage (f := fun r : ℝ => c + r • (ω : E3)) (by fun_prop)))
      (s := Icc 0 R) fun r hr => ⟨hr.1, ?_⟩
    have h1 := hR hr.2
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_ray hr.1] at h1
  obtain ⟨r₀, h1, h2⟩ := hS.exists_isGreatest ⟨0, le_rfl, by simpa using hc⟩
  exact ⟨r₀, h1.1, h1.2, fun r hr hrK => absurd (h2 ⟨h1.1.trans hr.le, hrK⟩) (not_le.2 hr)⟩

/-- **Lower bound for the content** of any compact set around `c`. -/
theorem outerContent_ge {w : E3 → ℝ≥0∞} (hw : Measurable w) {K : Set E3} (hK : IsCompact K)
    {c : E3} (hc : c ∈ K) {m : ℝ}
    (hwm : ∀ x ∉ K, ENNReal.ofReal (m / ‖x - c‖ ^ 2) ≤ w x) :
    ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal m ≤ outerContent w K := by
  refine le_liminf_of_le (by isBoundedDefault) (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  have hh0 : 0 < h := hh
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hh0).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  have hA : MeasurableSet (cthickening h K \ K) :=
    isClosed_cthickening.measurableSet.diff hK.measurableSet
  rw [← lintegral_indicator hA, lintegral_polar (hw.indicator hA) c]
  calc ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal m * ENNReal.ofReal h
      = ∫⁻ _ω : sphere (0 : E3) 1, ENNReal.ofReal m * ENNReal.ofReal h
          ∂(volume : Measure E3).toSphere := by
        rw [lintegral_const, toSphere_univ]
        ring
    _ ≤ _ := by
        refine lintegral_mono fun ω => ?_
        obtain ⟨r₀, h0, h1, h2⟩ := exists_last hK hc ω
        calc ENNReal.ofReal m * ENNReal.ofReal h
            = ∫⁻ _r in Ioc r₀ (r₀ + h), ENNReal.ofReal m := by
              rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]
          _ ≤ ∫⁻ r in Ioc r₀ (r₀ + h), ENNReal.ofReal (r ^ 2)
              * (cthickening h K \ K).indicator w (c + r • (ω : E3)) := by
              refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
              have hr0 : 0 < r := h0.trans_lt hr.1
              have h3 := h2 r hr.1
              have h4 : c + r • (ω : E3) ∈ cthickening h K := by
                refine mem_cthickening_of_dist_le _ _ _ _ h1 ?_
                rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul,
                  norm_ray (by linarith [hr.1])]
                linarith [hr.2]
              have h6 : c + r • (ω : E3) ∈ cthickening h K \ K := ⟨h4, h3⟩
              rw [indicator_of_mem h6]
              have h5 := hwm _ h3
              rw [add_sub_cancel_left, norm_ray hr0.le] at h5
              calc ENNReal.ofReal m
                  = ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (m / r ^ 2) := by
                    rw [← ENNReal.ofReal_mul (by positivity)]
                    congr 1
                    field_simp
                _ ≤ _ := by gcongr
          _ ≤ _ := lintegral_mono_set fun r hr => h0.trans_lt hr.1

end Penrose

end
