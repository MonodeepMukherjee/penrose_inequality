/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Punctures
public import PenroseInequality.Smear
public import PenroseInequality.MomentumScalar

/-!
# Energy, momentum and bare mass of puncture data

Maximal conformally flat puncture data `(ψ⁴ δ, ψ⁻² Ā)` with any number of punctures, at any
distance, with any momenta and spins. Let `ρ = -Δψ` away from the punctures and `P` the total
momentum. We prove

`(2 ∑ αᵢ)² + |P|² ≤ M²`,

so the ADM energy satisfies `M > |P|`, with the total bare mass `2 ∑ αᵢ` as quantitative gap.

What is assumed, and why it holds for such data (on paper):
* `|Ā|² ≤ 8 ρ ψ⁷`: the Hamiltonian constraint with energy density `≥ 0`;
* `HasMomentum`: the momentum constraint `div Ā = 0` away from the punctures (no matter current),
  in weak form, with `P` the flux of `Ā` at infinity divided by `8π`.

Method: between two level sets of `ψ`, Cauchy–Schwarz compares the flux of `Ā` with the mass
`bandMass` above the level. The estimates on thin bands add up to the theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B : ℝ}

theorem measurable_punctureFactor (hi : Integrable ρ) : Measurable (punctureFactor α c ρ) := by
  have h1 : ∀ x, ∫ y, ρ y / ‖x - y‖ = ∫ y, hi.aestronglyMeasurable.mk ρ y / ‖x - y‖ := by
    intro x
    refine integral_congr_ae ?_
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with y hy
    rw [hy]
  have h2 : Measurable fun p : E3 × E3 =>
      hi.aestronglyMeasurable.mk ρ p.2 / ‖p.1 - p.2‖ :=
    (hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).div
      (by fun_prop)
  have h3 : Measurable fun x => ∫ y, ρ y / ‖x - y‖ := by
    simp only [h1]
    exact (h2.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  unfold punctureFactor
  refine Measurable.add ?_ (h3.const_mul _)
  refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact measurable_const.div (by fun_prop)

theorem punctureFactor_nonneg (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (x : E3) :
    0 ≤ punctureFactor α c ρ x := by
  have h1 : 0 ≤ ∑ i, α i / ‖x - c i‖ :=
    Finset.sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _)
  have h2 : 0 ≤ ∫ y, ρ y / ‖x - y‖ :=
    integral_nonneg fun y => div_nonneg (h0 y) (norm_nonneg _)
  rw [punctureFactor]
  positivity

/-- Weak form of `div Ā = 0` away from the punctures, with total momentum `P`:
`∫ Ā(∇f, e) = -8π ⟨P, e⟩` for every `C¹` function `f` with compact support that is `1` near
the punctures, and every vector `e`. -/
def HasMomentum (Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ) (c : ι → E3) (P : E3) : Prop :=
  ∀ f : E3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
    ∀ e : E3, ∫ x, ∑ i, ∑ j, Ab x i j * fderiv ℝ f x (EuclideanSpace.single i 1) * e j
      = -(8 * π * ∑ j, P j * e j)

/-- The part of the source `ρ` where `ψ > 1 + t`. -/
noncomputable def bandSource (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (t : ℝ) : E3 → ℝ :=
  {x | 1 + t < punctureFactor α c ρ x}.indicator ρ

/-- Half the mass above level `t`: the punctures and the source where `ψ > 1 + t`. -/
noncomputable def bandMass (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, α i + (4 * π)⁻¹ * ∫ x, bandSource α c ρ t x

theorem integrable_bandSource (hi : Integrable ρ) (t : ℝ) :
    Integrable (bandSource α c ρ t) :=
  hi.indicator (measurableSet_lt measurable_const (measurable_punctureFactor hi))

theorem bandSource_nonneg (h0 : ∀ y, 0 ≤ ρ y) (t : ℝ) (x : E3) :
    0 ≤ bandSource α c ρ t x := indicator_nonneg (fun y _ => h0 y) x

theorem bandSource_le (h0 : ∀ y, 0 ≤ ρ y) (t : ℝ) (x : E3) : bandSource α c ρ t x ≤ ρ x :=
  indicator_le_self' (fun y _ => h0 y) x

theorem sum_le_bandMass (h0 : ∀ y, 0 ≤ ρ y) (t : ℝ) : ∑ i, α i ≤ bandMass α c ρ t := by
  have h : 0 ≤ ∫ x, bandSource α c ρ t x := integral_nonneg (bandSource_nonneg h0 t)
  rw [bandMass]
  have : 0 ≤ (4 * π)⁻¹ * ∫ x, bandSource α c ρ t x := by positivity
  linarith

theorem bandMass_le (h0 : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ) (t : ℝ) :
    bandMass α c ρ t ≤ ∑ i, α i + (4 * π)⁻¹ * ∫ x, ρ x := by
  rw [bandMass]
  have h := integral_mono (integrable_bandSource (α := α) (c := c) hi t) hi (bandSource_le h0 t)
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4 * π)⁻¹)
  linarith

/-- The smoothed potential is at most `ψ - 1` away from the punctures. -/
theorem one_add_pot_le (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B)
    (hi : Integrable ρ) {d : ℝ} (hd : 0 < d) {x : E3} (hx : ∀ i, x ≠ c i) :
    1 + pot (sourceMeasure α c ρ) d x ≤ punctureFactor α c ρ x := by
  rw [pot_source hα h0 hi hd, punctureFactor]
  have h2 := mul_le_mul_of_nonneg_left (density_error h0 hB hi hd x).2.1
    (by positivity : 0 ≤ (4 * π)⁻¹)
  have h3 : ∑ i, α i * plum d (x - c i) ≤ ∑ i, α i / ‖x - c i‖ := sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_left
      (plum_le_inv_norm d (sub_ne_zero.2 (hx i))) (hα i).le
    rwa [mul_one_div] at this
  linarith

omit [Fintype ι] in
theorem ae_ne_puncture [Countable ι] (c : ι → E3) : ∀ᵐ x : E3, ∀ i, x ≠ c i :=
  ae_all_iff.2 fun i => by simp [ae_iff]

/-- `source_approx` with `d` as small as we like. -/
theorem source_approx_small [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {b ε δ : ℝ} (hb : 0 < b) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ d, 0 < d ∧ d < δ ∧ (∀ i, b < pot (sourceMeasure α c ρ) d (c i)) ∧
      ∀ x, pot (sourceMeasure α c ρ) d x < b →
        punctureFactor α c ρ x ≤ (1 + ε) * (1 + pot (sourceMeasure α c ρ) d x) := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  set S := (sourceMeasure α c ρ).real univ
  obtain ⟨d, hd, h1, h2⟩ := source_approx (c := c) hα h0 hB hi (max b (S / δ)) ε
    (lt_max_of_lt_left hb) hε
  refine ⟨d, hd, ?_, fun i => (le_max_left _ _).trans_lt (h1 i), fun x hx =>
    h2 x (hx.trans_le (le_max_left _ _))⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h3 := (le_max_right _ _).trans_lt (h1 i)
  have h4 : pot (sourceMeasure α c ρ) d (c i) ≤ 1 / d * S := by
    have h := norm_integral_le_of_norm_le_const (μ := sourceMeasure α c ρ)
      (f := fun y => plum d (c i - y)) (C := 1 / d) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (plum_pos hd _)]
        exact plum_le hd _)
    exact (le_abs_self _).trans h
  have h5 : S / δ < S / d := by
    calc S / δ < 1 / d * S := h3.trans_le h4
      _ = S / d := by ring
  by_contra hcon
  have h6 : S / d ≤ S / δ :=
    div_le_div_of_nonneg_left measureReal_nonneg hδ (not_lt.1 hcon)
  linarith

/-- **Refined flux bound**: only the mass above the level `a` counts. -/
theorem exists_flux_band_le (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ d, 0 < d → d < δ → ∀ (g : ℝ → ℝ) (a b : ℝ), IsDensity g a b →
      ∫ x, g (pot (sourceMeasure α c ρ) d x) * ‖potField (sourceMeasure α c ρ) d x‖ ^ 2
        ≤ 4 * π * (bandMass α c ρ a + ε) := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  obtain ⟨δ, hδ, h⟩ := exists_smear_le h0 hi (by positivity : 0 < 4 * π * ε)
  refine ⟨δ, hδ, fun d hd hdδ g a b hg => ?_⟩
  set μ := sourceMeasure α c ρ with hμ
  have hf := contDiff_layer (μ := μ) hd hg
  have hs := hasCompactSupport_layer (μ := μ) hd hg
  have hf0 : ∀ x, 0 ≤ layer μ d g a x := fun x => hg.prim_nonneg _
  have hf1 : ∀ x, layer μ d g a x ≤ 1 := fun x => hg.prim_le_one _
  have e1 : ∫ x, g (pot μ d x) * ‖potField μ d x‖ ^ 2
      = ∫ x, -(fderiv ℝ (layer μ d g a) x (potField μ d x)) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [(hasFDerivAt_layer hd hg x).fderiv]
      simp)
  have hle := integral_mul_plumDiv_le hd hf hs hf1
  rw [e1, flux_eq hd hf hs, hμ, integral_source_measure hα h0 hi
    (continuous_integral_mul_plumDiv hd hf.continuous hf0 hf1) (C := 4 * π) fun y => by
      rw [norm_of_nonneg (integral_mul_plumDiv_nonneg hd hf0 y)]
      exact hle y]
  have h1 : ∑ i, α i * ∫ x, layer μ d g a x * plumDiv d (x - c i) ≤ ∑ i, α i * (4 * π) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle _) (hα i).le
  rw [← sum_mul] at h1
  have h2 := h d hd hdδ _ hf.continuous hf0 hf1
  have h3 : ∫ x, ρ x * layer μ d g a x ≤ ∫ x, bandSource α c ρ a x := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (h0 x) (hf0 x))
      (integrable_bandSource hi a) ?_
    filter_upwards [ae_ne_puncture c] with x hx
    by_cases hxa : x ∈ {x | 1 + a < punctureFactor α c ρ x}
    · rw [bandSource, indicator_of_mem hxa]
      exact mul_le_of_le_one_right (h0 x) (hf1 x)
    · have h4 := one_add_pot_le hα h0 hB hi hd hx
      have h5 : layer μ d g a x = 0 := hg.eq_zero (by
        rw [mem_ofPred_eq, not_lt] at hxa
        linarith)
      simp only [h5, mul_zero]
      exact bandSource_nonneg h0 a x
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (4 * π)⁻¹)
  have h5 : (4 * π)⁻¹ * (4 * π * ((∫ x, ρ x * layer μ d g a x) + 4 * π * ε))
      = (∫ x, ρ x * layer μ d g a x) + 4 * π * ε := by field_simp
  have h6 : 4 * π * (bandMass α c ρ a + ε)
      = ∑ i, α i * (4 * π) + ((∫ x, bandSource α c ρ a x) + 4 * π * ε) := by
    rw [bandMass, ← sum_mul]
    field_simp
    ring
  rw [h6, ← sum_mul]
  linarith

/-! ### One band -/

/-- The profile `(1 + z)⁻⁷`. -/
noncomputable def septic (z : ℝ) : ℝ := (1 + |z|)⁻¹ ^ 7

theorem continuous_septic : Continuous septic := by
  unfold septic
  exact Continuous.pow (Continuous.inv₀ (by fun_prop) fun z => by positivity) 7

theorem septic_nonneg (z : ℝ) : 0 ≤ septic z := by
  unfold septic
  positivity

theorem integral_septic {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ t in p..q, septic t = ((1 + p)⁻¹ ^ 6 - (1 + q)⁻¹ ^ 6) / 6 := by
  have hd : ∀ z ∈ uIcc p q, HasDerivAt (fun z : ℝ => -((1 + z)⁻¹ ^ 6) / 6) (septic z) z := by
    intro z hz
    rw [uIcc_of_le hpq] at hz
    have hz0 : 0 ≤ z := hp.trans hz.1
    have hz1 : 1 + z ≠ 0 := by positivity
    have h := ((hasDerivAt_id' z).const_add 1).fun_inv hz1
    refine ((h.fun_pow 6).fun_neg.div_const 6).congr_deriv ?_
    rw [septic, abs_of_nonneg hz0]
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_septic.intervalIntegrable _ _)]
  ring

/-- Pointwise estimate behind the band inequality. -/
theorem pointwise_le {a : Matrix (Fin 3) (Fin 3) ℝ} (hs : a.IsSymm) (ht : a.trace = 0)
    {e v : Fin 3 → ℝ} (he : ∑ i, e i ^ 2 = 1) {r p u k l n : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hk : 0 < k) (hl : 0 < l) (ha : frobSq a ≤ 8 * r * p ^ 7) (hpu : p ≤ k * u)
    (hn : ∑ i, v i ^ 2 = n ^ 2) :
    |∑ i, ∑ j, a i j * v i * e j| ≤ l * r + 4 / 3 * k ^ 7 / l * (u ^ 7 * n ^ 2) := by
  have h1 := sq_sum_traceFree_le hs ht (v := v) he
  rw [hn] at h1
  have h2 : p ^ 7 ≤ k ^ 7 * u ^ 7 := by
    rw [← mul_pow]
    gcongr
  have h3 : 2 / 3 * frobSq a * n ^ 2 ≤ 2 / 3 * (8 * r * (k ^ 7 * u ^ 7)) * n ^ 2 := by
    have := ha.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * r))
    gcongr
  set Y := 4 / 3 * k ^ 7 / l * (u ^ 7 * n ^ 2) with hY
  have hY0 : 0 ≤ Y := by positivity
  have h4 : 2 / 3 * (8 * r * (k ^ 7 * u ^ 7)) * n ^ 2 = 4 * (l * r) * Y := by
    rw [hY]
    field_simp
    ring
  have hlr : 0 ≤ l * r := by positivity
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (l * r - Y)]

/-- One band, for a fixed cut-off `η`, smoothing error `ε` and weight `l`. -/
theorem band_aux [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) {a b η ε l : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hab : a + 3 * η < b) (hε : 0 < ε) (hεb : (1 + ε) * (1 + (b - η)) ≤ 1 + b) (hl : 0 < l) :
    2 * ‖P‖ ≤ l * (bandMass α c ρ a - bandMass α c ρ b) + 4 / 3 * (1 + ε) ^ 7
      * ((bandMass α c ρ a + ε) / (((1 + (a + η))⁻¹ ^ 6 - (1 + (b - 2 * η))⁻¹ ^ 6) / 6)) / l := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  have hN : ∀ t, 0 ≤ bandMass α c ρ t := fun t =>
    (sum_nonneg fun i _ => (hα i).le).trans (sum_le_bandMass h0 t)
  have hmono : bandMass α c ρ b ≤ bandMass α c ρ a := by
    rw [bandMass, bandMass]
    have h := integral_mono (integrable_bandSource (α := α) (c := c) hi b)
      (integrable_bandSource (α := α) (c := c) hi a) fun x =>
        indicator_le_indicator_of_subset (fun x hx => by
          rw [mem_ofPred_eq] at hx ⊢
          linarith) (fun x => h0 x) x
    have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4 * π)⁻¹)
    linarith
  set J := ((1 + (a + η))⁻¹ ^ 6 - (1 + (b - 2 * η))⁻¹ ^ 6) / 6 with hJdef
  have hJ : 0 < J := by
    have h1 : (1 + (b - 2 * η))⁻¹ < (1 + (a + η))⁻¹ :=
      inv_strictAnti₀ (by linarith) (by linarith)
    have h2 : 0 ≤ (1 + (b - 2 * η))⁻¹ := inv_nonneg.2 (by linarith)
    have := pow_lt_pow_left₀ h1 h2 (by norm_num : 6 ≠ 0)
    rw [hJdef]
    linarith
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [norm_zero, mul_zero]
    have h1 := sub_nonneg.2 hmono
    have h2 := hN a
    positivity
  have hPn : 0 < ‖P‖ := norm_pos_iff.2 hP0
  obtain ⟨g, hg, hgq⟩ := exists_density continuous_septic septic_nonneg ha hη (b := b - η)
    (by linarith) hJ (by
      rw [show b - η - η = b - 2 * η by ring]
      exact (integral_septic (by linarith) (by linarith)).ge)
  obtain ⟨δ, hδ, hflux⟩ := exists_flux_band_le (c := c) hα h0 hB hi hε
  obtain ⟨d, hd, hdδ, hnear, hle⟩ := source_approx_small (c := c) hα h0 hB hi
    (b := b - η) (by linarith) hε hδ
  have hfl := hflux d hd hdδ g a (b - η) hg
  set μ := sourceMeasure α c ρ with hμ
  have hv := continuous_pot (μ := μ) hd
  have hF := continuous_potField (μ := μ) hd
  have hcd := contDiff_layer (μ := μ) hd hg
  have hcs := hasCompactSupport_layer (μ := μ) hd hg
  have hsd := hasCompactSupport_density (μ := μ) hd hg
  set e : E3 := ‖P‖⁻¹ • P with he
  have he1 : ∑ i, e i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, he, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hPn.ne', one_pow]
  have hPe : ∑ j, P j * e j = ‖P‖ := by
    have h1 : ∑ j, P j * e j = ‖P‖⁻¹ * ‖P‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [he, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [h1]
    field_simp
  have hmom := hP (layer μ d g a) hcd hcs (fun i => by
    filter_upwards [hv.continuousAt.eventually_const_lt (hnear i)] with x hx
    exact hg.eq_one hx.le) e
  rw [hPe] at hmom
  -- the two dominating functions
  have i1 : Integrable fun x => l * (bandSource α c ρ a x - bandSource α c ρ b x) :=
    ((integrable_bandSource hi a).sub (integrable_bandSource hi b)).const_mul l
  have i2 : Integrable fun x => g (pot μ d x) * ‖potField μ d x‖ ^ 2 :=
    ((hg.cont.comp hv).mul (hF.norm.pow 2)).integrable_of_hasCompactSupport hsd.mul_right
  set K := 4 / 3 * (1 + ε) ^ 7 / l with hK
  have hK0 : 0 < K := by positivity
  have i3 : Integrable fun x => K / J * (g (pot μ d x) * ‖potField μ d x‖ ^ 2) :=
    i2.const_mul _
  have hpt : ∀ᵐ x, ‖∑ i, ∑ j, Ab x i j * fderiv ℝ (layer μ d g a) x
      (EuclideanSpace.single i 1) * e j‖ ≤ l * (bandSource α c ρ a x - bandSource α c ρ b x)
        + K / J * (g (pot μ d x) * ‖potField μ d x‖ ^ 2) := by
    filter_upwards [ae_ne_puncture c] with x hx
    have hu := pot_nonneg (μ := μ) hd x
    have hup := one_add_pot_le hα h0 hB hi hd hx
    have hder : ∀ i, fderiv ℝ (layer μ d g a) x (EuclideanSpace.single i 1)
        = -(g (pot μ d x) * potField μ d x i) := fun i => by
      rw [(hasFDerivAt_layer hd hg x).fderiv]
      simp [EuclideanSpace.inner_single_right]
    have hdiff : 0 ≤ bandSource α c ρ a x - bandSource α c ρ b x := by
      refine sub_nonneg.2 (indicator_le_indicator_of_subset (fun x hx => ?_) (fun x => h0 x) x)
      rw [mem_ofPred_eq] at hx ⊢
      linarith
    have hg0 := hg.nonneg (pot μ d x)
    rcases eq_or_ne (g (pot μ d x)) 0 with hz | hz
    · simp only [hder, hz]
      simpa using mul_nonneg hl.le hdiff
    have hua : a < pot μ d x := by
      by_contra h
      exact hz (hg.low _ (not_lt.1 h))
    have hub : pot μ d x < b - η := by
      by_contra h
      exact hz (hg.high _ (not_lt.1 h))
    have hψb := hle x hub
    have hmem : x ∈ {x | 1 + a < punctureFactor α c ρ x} := by
      rw [mem_ofPred_eq]
      linarith
    have hnot : x ∉ {x | 1 + b < punctureFactor α c ρ x} := by
      rw [mem_ofPred_eq, not_lt]
      refine hψb.trans (le_trans ?_ hεb)
      gcongr
    have hband : bandSource α c ρ a x - bandSource α c ρ b x = ρ x := by
      rw [bandSource, bandSource, indicator_of_mem hmem, indicator_of_notMem hnot, sub_zero]
    have hn : ∑ i, (fderiv ℝ (layer μ d g a) x (EuclideanSpace.single i 1)) ^ 2
        = (g (pot μ d x) * ‖potField μ d x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [hder]
        ring
    have h1 := pointwise_le (hsym x) (htr x) he1 (h0 x) (by linarith : 0 ≤ 1 + pot μ d x)
      (by linarith) (by linarith : 0 < 1 + ε) hl (hH x hx) hψb hn
    rw [Real.norm_eq_abs, hband]
    refine h1.trans ?_
    have h2 : (1 + pot μ d x) ^ 7 * g (pot μ d x) ≤ 1 / J := by
      rw [le_div_iff₀' hJ]
      have h3 := mul_le_mul_of_nonneg_left (hgq (pot μ d x))
        (by positivity : 0 ≤ (1 + pot μ d x) ^ 7)
      have h4 : (1 + pot μ d x) ^ 7 * septic (pot μ d x) = 1 := by
        rw [septic, abs_of_nonneg hu]
        field_simp
      linarith
    have h5 : (1 + pot μ d x) ^ 7 * (g (pot μ d x) * ‖potField μ d x‖) ^ 2
        ≤ 1 / J * (g (pot μ d x) * ‖potField μ d x‖ ^ 2) := by
      calc _ = (1 + pot μ d x) ^ 7 * g (pot μ d x) * (g (pot μ d x) * ‖potField μ d x‖ ^ 2) := by
            ring
        _ ≤ _ := by gcongr
    have h6 := mul_le_mul_of_nonneg_left h5 hK0.le
    have h7 : K * (1 / J * (g (pot μ d x) * ‖potField μ d x‖ ^ 2))
        = K / J * (g (pot μ d x) * ‖potField μ d x‖ ^ 2) := by ring
    linarith
  have h1 := norm_integral_le_of_norm_le (i1.add i3) hpt
  rw [hmom, norm_neg, Real.norm_of_nonneg (by positivity)] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_add i1 i3, integral_const_mul, integral_const_mul,
    integral_sub (integrable_bandSource hi a) (integrable_bandSource hi b)] at h1
  have h2 := mul_le_mul_of_nonneg_left hfl (by positivity : 0 ≤ K / J)
  have h3 : (∫ x, bandSource α c ρ a x) - ∫ x, bandSource α c ρ b x
      = 4 * π * (bandMass α c ρ a - bandMass α c ρ b) := by
    rw [bandMass, bandMass]
    field_simp
    ring
  rw [h3] at h1
  have h4 : 4 * π * (2 * ‖P‖) ≤ 4 * π * (l * (bandMass α c ρ a - bandMass α c ρ b)
      + 4 / 3 * (1 + ε) ^ 7 * ((bandMass α c ρ a + ε) / J) / l) := by
    have h5 : K / J * (4 * π * (bandMass α c ρ a + ε))
        = 4 * π * (4 / 3 * (1 + ε) ^ 7 * ((bandMass α c ρ a + ε) / J) / l) := by
      rw [hK]
      ring
    linarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Band inequality.** -/
theorem band_inequality [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ‖P‖ ^ 2 * ((1 + a)⁻¹ ^ 6 - (1 + b)⁻¹ ^ 6)
      ≤ 8 * (bandMass α c ρ a * (bandMass α c ρ a - bandMass α c ρ b)) := by
  set N := bandMass α c ρ with hNdef
  have hN : 0 ≤ N a := (sum_nonneg fun i _ => (hα i).le).trans (sum_le_bandMass h0 a)
  set D := ((1 + a)⁻¹ ^ 6 - (1 + b)⁻¹ ^ 6) / 6 with hD
  have hD0 : 0 < D := by
    have h1 : (1 + b)⁻¹ < (1 + a)⁻¹ := inv_strictAnti₀ (by linarith) (by linarith)
    have := pow_lt_pow_left₀ h1 (inv_nonneg.2 (by linarith)) (by norm_num : 6 ≠ 0)
    rw [hD]
    linarith
  have key : ∀ l, 0 < l → 2 * ‖P‖ ≤ l * (N a - N b) + 4 / 3 * (N a / D) / l := by
    intro l hl
    have hcont : ∀ u : ℝ, 0 ≤ u → ContinuousAt (fun η : ℝ => (1 + (u + η))⁻¹ ^ 6) 0 :=
      fun u hu => by
        refine ContinuousAt.pow (ContinuousAt.inv₀ (by fun_prop) ?_) 6
        rw [add_zero]
        positivity
    have hlim : Tendsto (fun η : ℝ => l * (N a - N b) + 4 / 3 * (1 + η / (1 + b)) ^ 7
        * ((N a + η / (1 + b)) / (((1 + (a + η))⁻¹ ^ 6 - (1 + (b - 2 * η))⁻¹ ^ 6) / 6)) / l)
        (𝓝[>] 0) (𝓝 (l * (N a - N b) + 4 / 3 * (N a / D) / l)) := by
      have hc1 := hcont a ha.le
      have hc2 : ContinuousAt (fun η : ℝ => (1 + (b - 2 * η))⁻¹ ^ 6) 0 := by
        refine ContinuousAt.pow (ContinuousAt.inv₀ (by fun_prop) ?_) 6
        rw [mul_zero, sub_zero]
        linarith
      have hc3 : ContinuousAt (fun η : ℝ => l * (N a - N b) + 4 / 3 * (1 + η / (1 + b)) ^ 7
          * ((N a + η / (1 + b)) / (((1 + (a + η))⁻¹ ^ 6 - (1 + (b - 2 * η))⁻¹ ^ 6) / 6))
            / l) 0 := by
        refine continuousAt_const.add (ContinuousAt.div_const (ContinuousAt.mul (by fun_prop)
          (ContinuousAt.div (by fun_prop) ((hc1.sub hc2).div_const 6) ?_)) l)
        have h6 := hD0.ne'
        rw [hD] at h6
        simpa using h6
      have h := hc3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [hD]
      simpa using h
    refine ge_of_tendsto hlim ?_
    have hsmall : (0 : ℝ) < (b - a) / 4 := by linarith
    filter_upwards [Ioo_mem_nhdsGT hsmall] with η hη
    have hb1 : 0 < 1 + b := by linarith
    refine band_aux hα h0 hB hi hsym htr hH hP ha hη.1 (by linarith [hη.2])
      (div_pos hη.1 hb1) ?_ hl
    have h1 : (1 + η / (1 + b)) * (1 + (b - η)) = 1 + b - η ^ 2 / (1 + b) := by
      field_simp
      ring
    have h2 : 0 ≤ η ^ 2 / (1 + b) := by positivity
    linarith
  have hΔ : 0 ≤ N a - N b := by
    by_contra h
    push Not at h
    have h2 : 0 ≤ N a / D := by positivity
    set X := N b - N a with hX
    have hX0 : 0 < X := by linarith
    have h3 := key ((4 / 3 * (N a / D) + 1) / X + 1) (by positivity)
    set l := (4 / 3 * (N a / D) + 1) / X + 1 with hl
    have hl1 : 1 ≤ l := by
      have : 0 ≤ (4 / 3 * (N a / D) + 1) / X := by positivity
      linarith
    have h4 : 4 / 3 * (N a / D) / l ≤ 4 / 3 * (N a / D) := div_le_self (by positivity) hl1
    have h5 : l * X = 4 / 3 * (N a / D) + 1 + X := by
      rw [hl]
      field_simp
    have h6 := norm_nonneg P
    have h7 : l * (N a - N b) = -(l * X) := by rw [hX]; ring
    linarith
  have h := sq_le_of_forall_le (norm_nonneg P) hΔ (by positivity) key
  have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 6 * D)
  have h2 : (N a - N b) * (4 / 3 * (N a / D)) * (6 * D) = 8 * (N a * (N a - N b)) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 : 6 * D = (1 + a)⁻¹ ^ 6 - (1 + b)⁻¹ ^ 6 := by
    rw [hD]
    ring
  rwa [h3] at h1

/-! ### All bands together -/

theorem weight_lipschitz {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (1 + t)⁻¹ ^ 6 ≤ (1 + s)⁻¹ ^ 6 ∧ (1 + s)⁻¹ ^ 6 - (1 + t)⁻¹ ^ 6 ≤ 6 * (t - s) := by
  have h0 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : (1 + t)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  refine ⟨pow_le_pow_left₀ h0 h1 6, ?_⟩
  have h2 := integral_septic hs hst
  have h3 : ∫ z in s..t, septic z ≤ ∫ _z in s..t, (1 : ℝ) :=
    intervalIntegral.integral_mono hst (continuous_septic.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun z => by
        rw [septic]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [abs_nonneg z]))
  rw [h2, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h3
  linarith

/-- Mass above level `t`, energy and momentum:
`N(t)² + (|P|² / 4) (1 - (1 + t)⁻⁶) ≤ S²`. -/
theorem bandMass_sq_le [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) {t : ℝ} (ht : 0 < t) :
    bandMass α c ρ t ^ 2 + ‖P‖ ^ 2 / 4 * (1 - (1 + t)⁻¹ ^ 6)
      ≤ (∑ i, α i + (4 * π)⁻¹ * ∫ x, ρ x) ^ 2 := by
  have hm : 0 < ∑ i, α i := sum_pos (fun i _ => hα i) univ_nonempty
  have h1 : ∀ a, 0 < a → a ≤ t → bandMass α c ρ t ^ 2
      + ‖P‖ ^ 2 / 4 * ((1 + a)⁻¹ ^ 6 - (1 + t)⁻¹ ^ 6)
        ≤ (∑ i, α i + (4 * π)⁻¹ * ∫ x, ρ x) ^ 2 := by
    intro a ha hat
    refine (sq_add_le_of_bands (N := bandMass α c ρ) (w := fun z => (1 + z)⁻¹ ^ 6) (L := 6)
      hat hm (sq_nonneg ‖P‖) (sum_le_bandMass h0)
      (fun s u hs hsu => weight_lipschitz (ha.le.trans hs) hsu) fun s u hs hsu =>
        band_inequality hα h0 hB hi hsym htr hH hP (ha.trans_le hs) hsu).trans ?_
    exact pow_le_pow_left₀ (hm.le.trans (sum_le_bandMass h0 a)) (bandMass_le h0 hi a) 2
  have hlim : Tendsto (fun a : ℝ => bandMass α c ρ t ^ 2
      + ‖P‖ ^ 2 / 4 * ((1 + a)⁻¹ ^ 6 - (1 + t)⁻¹ ^ 6)) (𝓝[>] 0)
      (𝓝 (bandMass α c ρ t ^ 2 + ‖P‖ ^ 2 / 4 * (1 - (1 + t)⁻¹ ^ 6))) := by
    have hc : ContinuousAt (fun a : ℝ => (1 + a)⁻¹ ^ 6) 0 :=
      ContinuousAt.pow (ContinuousAt.inv₀ (by fun_prop) (by norm_num)) 6
    have h := (((hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).sub_const
      ((1 + t)⁻¹ ^ 6)).const_mul (‖P‖ ^ 2 / 4)).const_add (bandMass α c ρ t ^ 2)
    simpa using h
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with a ha
  exact h1 a ha.1 ha.2.le

/-- **Energy, momentum and bare mass.** For maximal conformally flat puncture data with any number
of punctures, at any distance, with any momenta and spins: `(2 ∑ αᵢ)² + |P|² ≤ M²`. -/
theorem bareMass_momentum_le [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) {M : ℝ} (hM : HasConformalMass (punctureFactor α c ρ) M) :
    (2 * ∑ i, α i) ^ 2 + ‖P‖ ^ 2 ≤ M ^ 2 := by
  have hm : 0 < ∑ i, α i := sum_pos (fun i _ => hα i) univ_nonempty
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg h0
  have hmass := two_mul_mass_le hα h0 hB hi hM
  set S := ∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y with hS
  have hS0 : 0 ≤ S := by positivity
  have h1 : (∑ i, α i) ^ 2 + ‖P‖ ^ 2 / 4 * (1 - 0) ≤ S ^ 2 := by
    have hlim : Tendsto (fun t : ℝ => (∑ i, α i) ^ 2 + ‖P‖ ^ 2 / 4 * (1 - (1 + t)⁻¹ ^ 6)) atTop
        (𝓝 ((∑ i, α i) ^ 2 + ‖P‖ ^ 2 / 4 * (1 - 0))) := by
      have h2 : Tendsto (fun t : ℝ => (1 + t)⁻¹ ^ 6) atTop (𝓝 0) := by
        have h3 := (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).pow 6
        simpa using h3
      exact ((h2.const_sub 1).const_mul _).const_add _
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h3 := bandMass_sq_le hα h0 hB hi hsym htr hH hP ht
    have h4 := pow_le_pow_left₀ hm.le (sum_le_bandMass (c := c) h0 t) 2
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) hmass 2
  nlinarith

end Penrose

end
