/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.VolumeBound

/-!
# The constant `49 / 48`: area bound for a general potential

Let `ψ` be a conformal factor that is approximated from below by `1 + u`, `u` the smoothed
potential of a positive measure of mass `S`. If `A ≤ ∫ ψ⁴ |∇f|` for every admissible `f`, then
`A ≤ (49 / 48)² · 64π S²`. The test function has profile density proportional to `(1 + z)⁻⁸` on
`z ≥ 3 / 4`; the volume bound for `{u ≥ 3 / 4}` and the flux bound give the constant.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric

/-- The profile density before the cut-off. -/
noncomputable def octic (z : ℝ) : ℝ := ((1 + |z|)⁻¹) ^ 8

theorem continuous_octic : Continuous octic := by
  unfold octic
  exact Continuous.pow (Continuous.inv₀ (by fun_prop) fun z => by positivity) 8

theorem octic_nonneg (z : ℝ) : 0 ≤ octic z := by
  unfold octic
  positivity

theorem integral_octic {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ t in p..q, octic t = ((1 + p)⁻¹ ^ 7 - (1 + q)⁻¹ ^ 7) / 7 := by
  have hd : ∀ z ∈ uIcc p q, HasDerivAt (fun z : ℝ => -((1 + z)⁻¹ ^ 7) / 7) (octic z) z := by
    intro z hz
    rw [uIcc_of_le hpq] at hz
    have hz0 : 0 ≤ z := hp.trans hz.1
    have hz1 : 1 + z ≠ 0 := by positivity
    have h := ((hasDerivAt_id' z).const_add 1).fun_inv hz1
    refine ((h.fun_pow 7).fun_neg.div_const 7).congr_deriv ?_
    rw [octic, abs_of_nonneg hz0]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_octic.intervalIntegrable _ _)]
  ring

/-- Mass of the cut-off profile on `[3/4, 1/η]`, from below. -/
noncomputable def cutMass (η : ℝ) : ℝ :=
  ((1 + (3 / 4 + η))⁻¹ ^ 7 - (1 + (1 / η - η))⁻¹ ^ 7) / 7

theorem tendsto_cutMass : Tendsto cutMass (𝓝[>] 0) (𝓝 ((4 / 7) ^ 7 / 7)) := by
  have h1 : Tendsto (fun η : ℝ => (1 + (3 / 4 + η))⁻¹) (𝓝[>] 0) (𝓝 (1 + (3 / 4 + 0))⁻¹) := by
    refine Tendsto.inv₀ ?_ (by norm_num)
    exact (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun η : ℝ => (1 + (1 / η - η))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have h3 : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with η hη
    rw [one_div]
    linarith [hη.2]
  have h := ((h1.pow 7).sub (h2.pow 7)).div_const 7
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  norm_num

variable {μ : Measure E3} [IsFiniteMeasure μ] {d S : ℝ}

/-- For every cut-off there is a test function of `u` with small weighted gradient integral. -/
theorem exists_layer_le (hS : 0 < S) (hμ : μ.real univ = S) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1 / 4) :
    0 < cutMass η ∧ ∃ g, IsDensity g (3 / 4) (1 / η) ∧ ∀ d, 0 < d →
      cutMass η * (∫ x, (1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g (3 / 4)) x‖) ^ 2
        ≤ 4 * π * S * (4 * π / 3 * (S / (3 / 4)) ^ 3) := by
  have hb : 4 < 1 / η := by
    rw [lt_div_iff₀ hη]
    linarith
  have hJ : 0 < cutMass η := by
    have h1 : (1 + (1 / η - η))⁻¹ < (1 + (3 / 4 + η))⁻¹ := inv_strictAnti₀ (by linarith)
      (by linarith)
    have h0 : 0 ≤ (1 + (1 / η - η))⁻¹ := inv_nonneg.2 (by linarith)
    have := pow_lt_pow_left₀ h1 h0 (by norm_num : 7 ≠ 0)
    rw [cutMass]
    linarith
  obtain ⟨g, hg, hgq⟩ := exists_density continuous_octic octic_nonneg
    (by norm_num : (0 : ℝ) < 3 / 4) hη (b := 1 / η) (by linarith) hJ
    (integral_octic (by linarith) (by linarith)).ge
  refine ⟨hJ, g, hg, fun d hd => ?_⟩
  have h := sq_integral_layer_le (μ := μ) hd hg (W := fun z => (1 + z) ^ 4) (by fun_prop)
    (C := (cutMass η)⁻¹) fun z hz => by
      rw [← one_div, le_div_iff₀' hJ]
      have h1 := mul_le_mul_of_nonneg_left (hgq z) (by positivity : 0 ≤ (1 + z) ^ 8)
      have h2 : (1 + z) ^ 8 * octic z = 1 := by
        rw [octic, abs_of_nonneg hz]
        field_simp
      linarith
  have hV := volume_superlevel_le (μ := μ) hd (by norm_num : (0 : ℝ) < 3 / 4) hS hμ
  have hV0 : 0 ≤ volume.real {x | 1 / η ≤ pot μ d x} := measureReal_nonneg
  rw [hμ] at h
  calc _ ≤ cutMass η * _ := mul_le_mul_of_nonneg_left h hJ.le
    _ = 4 * π * S * (volume.real {x | 3 / 4 ≤ pot μ d x}
        - volume.real {x | 1 / η ≤ pot μ d x}) := by field_simp
    _ ≤ _ := by
        gcongr
        linarith

/-- The floor property, tested on a layer of the smoothed potential. -/
theorem floor_le_layer {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A a b d ε : ℝ} {g : ℝ → ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : ∀ x, 0 ≤ ψ x) (hd : 0 < d) (hg : IsDensity g a b)
    (hε : 0 < ε) (hnear : ∀ i, b < pot μ d (c i))
    (hle : ∀ x, pot μ d x < b → ψ x ≤ (1 + ε) * (1 + pot μ d x)) :
    A ≤ (1 + ε) ^ 4 * ∫ x, (1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g a) x‖ := by
  have hv := continuous_pot (μ := μ) hd
  have hcd := contDiff_layer (μ := μ) hd hg
  have hcs := hasCompactSupport_layer (μ := μ) hd hg
  have hf := hA (layer μ d g a)
    (ContDiff.lipschitzWith_of_hasCompactSupport hcs hcd one_ne_zero) hcs
    fun i => by
      filter_upwards [hv.continuousAt.eventually_const_lt (hnear i)] with x hx
      exact hg.eq_one hx.le
  have hi : Integrable fun x =>
      (1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g a) x‖ :=
    (((continuous_const.add hv).pow 4).mul
      (hcd.continuous_fderiv one_ne_zero).norm).integrable_of_hasCompactSupport
      ((hcs.fderiv (𝕜 := ℝ)).norm.mul_left)
  have hp : ∀ x, 0 ≤ (1 + ε) ^ 4
      * ((1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g a) x‖) := fun x => by
    have := pot_nonneg (μ := μ) hd x
    positivity
  have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal ((1 + ε) ^ 4
      * ∫ x, (1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g a) x‖) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Eventually.of_forall hp)]
    refine hf.trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
    rcases lt_or_ge (pot μ d x) b with hx | hx
    · rw [← mul_assoc, ← mul_pow]
      have := hψ x
      gcongr
      exact hle x hx
    · rw [norm_fderiv_layer hd hg, hg.high _ hx]
      simp
  have hI : 0 ≤ ∫ x, (1 + pot μ d x) ^ 4 * ‖fderiv ℝ (layer μ d g a) x‖ :=
    integral_nonneg fun x => by positivity
  rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3

/-- **Area bound with constant `49 / 48`** for a conformal factor approximated by smoothed
potentials of a positive measure of mass `S`. -/
theorem area_le_of_approx {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : ∀ x, 0 ≤ ψ x) (hS : 0 < S) (hμ : μ.real univ = S)
    (happ : ∀ b ε : ℝ, 0 < b → 0 < ε → ∃ d, 0 < d ∧ (∀ i, b < pot μ d (c i)) ∧
      ∀ x, pot μ d x < b → ψ x ≤ (1 + ε) * (1 + pot μ d x)) :
    A ≤ (49 / 48) ^ 2 * (64 * π * S ^ 2) := by
  rcases le_or_gt A 0 with h0 | h0
  · exact h0.trans (by positivity)
  set R := 4 * π * S * (4 * π / 3 * (S / (3 / 4)) ^ 3) with hR
  have hR0 : 0 ≤ R := by positivity
  have h1 : ∀ η, 0 < η → η < 1 / 4 → cutMass η * A ^ 2 ≤ R := by
    intro η hη hη1
    obtain ⟨hJ, g, hg, hgle⟩ := exists_layer_le (μ := μ) hS hμ hη hη1
    have h2 : ∀ ε, 0 < ε → cutMass η * A ^ 2 ≤ ((1 + ε) ^ 4) ^ 2 * R := by
      intro ε hε
      obtain ⟨d, hd, hnear, hle⟩ := happ (1 / η) ε (by positivity) hε
      have h3 := floor_le_layer hA hψ hd hg hε hnear hle
      have h4 := pow_le_pow_left₀ h0.le h3 2
      calc cutMass η * A ^ 2 ≤ cutMass η * _ := mul_le_mul_of_nonneg_left h4 hJ.le
        _ = ((1 + ε) ^ 4) ^ 2 * (cutMass η * (∫ x, (1 + pot μ d x) ^ 4
            * ‖fderiv ℝ (layer μ d g (3 / 4)) x‖) ^ 2) := by ring
        _ ≤ _ := by
            gcongr
            exact hgle d hd
    have hl : Tendsto (fun ε : ℝ => ((1 + ε) ^ 4) ^ 2 * R) (𝓝[>] 0)
        (𝓝 (((1 + 0) ^ 4) ^ 2 * R)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h5 := ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => h2 ε hε)
    simpa using h5
  have h2 : (4 / 7 : ℝ) ^ 7 / 7 * A ^ 2 ≤ R := by
    refine le_of_tendsto (tendsto_cutMass.mul_const (A ^ 2)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη
    exact h1 η hη.1 hη.2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h3 : ((49 / 48) ^ 2 * (64 * π * S ^ 2)) ^ 2 = 7 * (7 / 4) ^ 7 * R := by
    rw [hR]
    ring
  rw [h3]
  linarith

end Penrose

end
