/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Momentum

/-!
# An area bound that uses the momentum

For maximal conformally flat puncture data with total momentum `P` and ADM energy `M`, the least
area `A` enclosing the punctures satisfies

`√(A / 16π) ^ 8 ≤ (49 / 48) ^ 8 · M ^ 6 · (M² - θ |P|²)`,  `θ = 1 - (4 / 7) ^ 6 > 0.965`.

For `P = 0` this is the bound with constant `49 / 48`. For `|P| > 0.4 M` it is stronger than
`√(A / 16π) ≤ M`. It is weaker than the bound by the ADM mass `√(M² - |P|²)`.
The proof is that of `puncture_penrose_near_sharp`, with the flux at level `3 / 4` bounded by the
mass above that level, which the momentum reduces.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B : ℝ}

/-- The constant `1 - (4 / 7) ^ 6`. -/
noncomputable def boostShare : ℝ := 1 - (4 / 7) ^ 6

/-- The area bound in terms of the mass above level `3 / 4`. -/
theorem sq_area_le_bandMass [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : IsCoareaFloor (punctureFactor α c ρ) c A) :
    A ^ 2 ≤ ((49 / 48) ^ 2 * (64 * π)) ^ 2
      * ((∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y) ^ 3 * bandMass α c ρ (3 / 4)) := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg h0
  have hμ := source_mass (c := c) hα h0 hi
  set S := ∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y with hS
  have hm : 0 < ∑ i, α i := sum_pos (fun i _ => hα i) univ_nonempty
  have hS0 : 0 < S := add_pos_of_pos_of_nonneg hm (by positivity)
  set N := bandMass α c ρ (3 / 4) with hN
  have hN0 : 0 ≤ N := hm.le.trans (sum_le_bandMass h0 _)
  set V := 4 * π / 3 * (S / (3 / 4)) ^ 3 with hV
  have hV0 : 0 ≤ V := by positivity
  have key : ∀ η, 0 < η → η < 1 / 4 →
      cutMass η * A ^ 2 ≤ ((1 + η) ^ 4) ^ 2 * (4 * π * (N + η) * V) := by
    intro η hη hη1
    have hb : 4 < 1 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    obtain ⟨hJ, -⟩ := exists_layer_le (μ := sourceMeasure α c ρ) hS0 hμ hη hη1
    obtain ⟨g, hg, hgq⟩ := exists_density continuous_octic octic_nonneg
      (by norm_num : (0 : ℝ) < 3 / 4) hη (b := 1 / η) (by linarith) hJ
      (integral_octic (by linarith) (by linarith)).ge
    obtain ⟨δ, hδ, hflux⟩ := exists_flux_band_le (c := c) hα h0 hB hi hη
    obtain ⟨d, hd, hdδ, hnear, hle⟩ := source_approx_small (c := c) hα h0 hB hi
      (b := 1 / η) (by positivity) hη hδ
    have h1 := floor_le_layer hA (punctureFactor_nonneg hα h0) hd hg hη hnear hle
    have h2 := sq_integral_layer_le_of_flux hd hg (W := fun z => (1 + z) ^ 4) (by fun_prop)
      (C := (cutMass η)⁻¹) (fun z hz => by
        rw [← one_div, le_div_iff₀' hJ]
        have h3 := mul_le_mul_of_nonneg_left (hgq z) (by positivity : 0 ≤ (1 + z) ^ 8)
        have h4 : (1 + z) ^ 8 * octic z = 1 := by
          rw [octic, abs_of_nonneg hz]
          field_simp
        linarith) (hflux d hd hdδ g _ _ hg)
    have h5 := volume_superlevel_le (μ := sourceMeasure α c ρ) hd
      (by norm_num : (0 : ℝ) < 3 / 4) hS0 hμ
    have h6 : 0 ≤ volume.real {x | 1 / η ≤ pot (sourceMeasure α c ρ) d x} := measureReal_nonneg
    set I := ∫ x, (1 + pot (sourceMeasure α c ρ) d x) ^ 4
      * ‖fderiv ℝ (layer (sourceMeasure α c ρ) d g (3 / 4)) x‖ with hI
    set v := volume.real {x | 3 / 4 ≤ pot (sourceMeasure α c ρ) d x}
      - volume.real {x | 1 / η ≤ pot (sourceMeasure α c ρ) d x} with hv
    have h7 : cutMass η * I ^ 2 ≤ 4 * π * (N + η) * V := by
      calc cutMass η * I ^ 2 ≤ cutMass η * (4 * π * (N + η) * ((cutMass η)⁻¹ * v)) :=
            mul_le_mul_of_nonneg_left h2 hJ.le
        _ = 4 * π * (N + η) * v := by field_simp
        _ ≤ _ := by
            gcongr
            linarith
    calc cutMass η * A ^ 2 ≤ cutMass η * ((1 + η) ^ 4 * I) ^ 2 := by gcongr
      _ = ((1 + η) ^ 4) ^ 2 * (cutMass η * I ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hl : Tendsto (fun η : ℝ => ((1 + η) ^ 4) ^ 2 * (4 * π * (N + η) * V)) (𝓝[>] 0)
      (𝓝 (((1 + 0) ^ 4) ^ 2 * (4 * π * (N + 0) * V))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h1 : (4 / 7 : ℝ) ^ 7 / 7 * A ^ 2 ≤ ((1 + 0) ^ 4) ^ 2 * (4 * π * (N + 0) * V) := by
    refine le_of_tendsto_of_tendsto (tendsto_cutMass.mul_const (A ^ 2)) hl ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη
    exact key η hη.1 hη.2
  have h2 : ((49 / 48) ^ 2 * (64 * π)) ^ 2 * (S ^ 3 * N)
      = 7 * (7 / 4) ^ 7 * (((1 + 0) ^ 4) ^ 2 * (4 * π * (N + 0) * V)) := by
    rw [hV]
    ring
  rw [h2]
  linarith

/-- **Area, energy and momentum.** Maximal conformally flat puncture data with any number of
punctures, at any distance, with any momenta and spins. -/
theorem puncture_penrose_momentum [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) {A M : ℝ} (hA0 : 0 ≤ A)
    (hA : IsCoareaFloor (punctureFactor α c ρ) c A)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass A ^ 8 ≤ (49 / 48) ^ 8 * (M ^ 6 * (M ^ 2 - boostShare * ‖P‖ ^ 2)) := by
  have hm : 0 < ∑ i, α i := sum_pos (fun i _ => hα i) univ_nonempty
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg h0
  have hmass := two_mul_mass_le hα h0 hB hi hM
  have h1 := sq_area_le_bandMass hα h0 hB hi hA0 hA
  have h2 := bandMass_sq_le hα h0 hB hi hsym htr hH hP (by norm_num : (0 : ℝ) < 3 / 4)
  set S := ∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y with hS
  have hS0 : 0 < S := add_pos_of_pos_of_nonneg hm (by positivity)
  set N := bandMass α c ρ (3 / 4) with hN
  have hN0 : 0 ≤ N := hm.le.trans (sum_le_bandMass h0 _)
  have h3 : 4 * N ^ 2 ≤ M ^ 2 - boostShare * ‖P‖ ^ 2 := by
    have h4 := pow_le_pow_left₀ (by positivity) hmass 2
    have h5 : (1 + 3 / 4 : ℝ)⁻¹ ^ 6 = (4 / 7) ^ 6 := by norm_num
    rw [h5] at h2
    rw [boostShare]
    nlinarith
  have h4 : 64 * S ^ 6 ≤ M ^ 6 := by
    have := pow_le_pow_left₀ (by positivity) hmass 6
    linarith [show (2 * S) ^ 6 = 64 * S ^ 6 by ring]
  have h5 : A ^ 4 ≤ ((49 / 48) ^ 2 * (64 * π)) ^ 4 * (S ^ 6 * N ^ 2) := by
    calc A ^ 4 = (A ^ 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have h6 : S ^ 6 * N ^ 2 * 256 ≤ M ^ 6 * (M ^ 2 - boostShare * ‖P‖ ^ 2) := by
    calc S ^ 6 * N ^ 2 * 256 = 64 * S ^ 6 * (4 * N ^ 2) := by ring
      _ ≤ _ := mul_le_mul h4 h3 (by positivity) (by positivity)
  have h7 : penroseMass A ^ 8 = A ^ 4 / (16 * π) ^ 4 := by
    rw [show penroseMass A ^ 8 = (penroseMass A ^ 2) ^ 4 by ring, penroseMass_sq hA0, div_pow]
  rw [h7, div_le_iff₀ (by positivity)]
  calc A ^ 4 ≤ _ := h5
    _ = (49 / 48) ^ 8 * (S ^ 6 * N ^ 2 * 256) * (16 * π) ^ 4 := by ring
    _ ≤ _ := by gcongr

end Penrose

end
