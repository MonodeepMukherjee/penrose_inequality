/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.NearSharp
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Puncture data with `K ≠ 0`: the constant `49 / 48`

Maximal conformally flat data `(ψ⁴ δ, ψ⁻² Ā)` with punctures `cᵢ` have

`ψ(x) = 1 + ∑ αᵢ / |x - cᵢ| + (1 / 4π) ∫ ρ(y) / |x - y| dy`,

where `ρ = -Δψ = |Ā|² ψ⁻⁷ / 8 + 2π E ψ⁵ ≥ 0` by the Hamiltonian constraint (`E ≥ 0` is the
energy density). That equation is on paper; here `ρ` is any bounded integrable function `≥ 0`.
We prove `√(A / 16π) ≤ (49 / 48) M` for the area `A` needed to enclose the punctures and the
ADM energy `M`, with any number of punctures at any distance. `ρ = 0` is Brill–Lindquist data.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι]

/-- Conformal factor of puncture data with source `ρ`. -/
noncomputable def punctureFactor (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (x : E3) : ℝ :=
  1 + ∑ i, α i / ‖x - c i‖ + (4 * π)⁻¹ * ∫ y, ρ y / ‖x - y‖

theorem punctureFactor_zero (α : ι → ℝ) (c : ι → E3) :
    punctureFactor α c (fun _ => 0) = brillLindquist α c := by
  ext x
  simp [punctureFactor, brillLindquist]

/-- The measure `∑ αᵢ δ_{cᵢ} + ρ dx / 4π`. -/
noncomputable def sourceMeasure (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) : Measure E3 :=
  (∑ i, ENNReal.ofReal (α i) • Measure.dirac (c i))
    + volume.withDensity fun y => ENNReal.ofReal ((4 * π)⁻¹ * ρ y)

section

variable {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B : ℝ}

theorem isFiniteMeasure_source (hi : Integrable ρ) :
    IsFiniteMeasure (sourceMeasure α c ρ) := by
  have h1 : IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal ((4 * π)⁻¹ * ρ y)) :=
    isFiniteMeasure_withDensity_ofReal (hi.const_mul _).2
  have h2 : IsFiniteMeasure (∑ i, ENNReal.ofReal (α i) • Measure.dirac (c i)) := by
    refine ⟨?_⟩
    simp [ENNReal.sum_lt_top]
  unfold sourceMeasure
  infer_instance

/-- Integration against the source measure. -/
theorem integral_source_measure (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ)
    {f : E3 → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ y, ‖f y‖ ≤ C) :
    ∫ y, f y ∂(sourceMeasure α c ρ) = ∑ i, α i * f (c i) + (4 * π)⁻¹ * ∫ y, ρ y * f y := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  have hint : Integrable f (sourceMeasure α c ρ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [sourceMeasure] at hint ⊢
  have i1 := hint.left_of_add_measure
  have i2 := hint.right_of_add_measure
  rw [integral_add_measure i1 i2, integral_finsetSum_measure fun i _ =>
    (integrable_finsetSum_measure.1 i1) i (mem_univ i)]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hα i).le, smul_eq_mul]
  · rw [integral_withDensity_eq_integral_toReal_smul₀
      (hi.const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have := h0 y
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]

theorem source_mass (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ) :
    (sourceMeasure α c ρ).real univ = ∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y := by
  have h := integral_source_measure (c := c) hα h0 hi (f := fun _ => 1) continuous_const
    (C := 1) (by simp)
  simpa using h

theorem pot_source (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ) {d : ℝ}
    (hd : 0 < d) (x : E3) : pot (sourceMeasure α c ρ) d x
      = ∑ i, α i * plum d (x - c i) + (4 * π)⁻¹ * ∫ y, ρ y * plum d (x - y) :=
  integral_source_measure hα h0 hi ((continuous_plum hd).comp (by fun_prop)) (C := 1 / d)
    fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (plum_pos hd _)]
      exact plum_le hd _

/-! ### Error of the smoothing -/

/-- `1 / |x|²` is integrable on the unit ball. -/
theorem integrable_invSq :
    Integrable fun x : E3 => (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖ := by
  rw [integrable_fun_norm_addHaar (volume : Measure E3)
    (f := (Iio (1 : ℝ)).indicator fun r : ℝ => (r ^ 2)⁻¹)]
  have h : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) •
      (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) y)
      ((Iio (1 : ℝ)).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
    intro y hy
    have hy' : y ≠ 0 := (mem_Ioi.1 hy).ne'
    by_cases hR : y ∈ Iio (1 : ℝ)
    · simp [indicator_of_mem hR, hy']
    · simp [indicator_of_notMem hR]
  rw [integrableOn_congr_fun h measurableSet_Ioi, IntegrableOn,
    integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio]
  exact integrableOn_const (by simp)

/-- `∫_{|x| < 1} |x|⁻² dx`. Its value, `4π`, is not needed. -/
noncomputable def invSqMass : ℝ :=
  ∫ x : E3, (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖

theorem inv_norm_le {d : ℝ} (hd : 0 < d) {z : E3} (hz : z ≠ 0) :
    1 / ‖z‖ ≤ plum d z + d * (‖z‖ ^ 2)⁻¹ := by
  have hz0 := norm_pos_iff.2 hz
  have h1 : 1 / (‖z‖ + d) ≤ plum d z := by
    rw [plum, one_div]
    refine inv_anti₀ (by positivity) (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [mul_pos hz0 hd]
  have h2 : 1 / ‖z‖ ≤ 1 / (‖z‖ + d) + d * (‖z‖ ^ 2)⁻¹ := by
    have h3 : 1 / (‖z‖ + d) + d * (‖z‖ ^ 2)⁻¹ - 1 / ‖z‖ = d ^ 2 / (‖z‖ ^ 2 * (‖z‖ + d)) := by
      field_simp
      ring
    have h4 : 0 ≤ d ^ 2 / (‖z‖ ^ 2 * (‖z‖ + d)) := by positivity
    linarith
  linarith

theorem invSq_le (z : E3) :
    (‖z‖ ^ 2)⁻¹ ≤ (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖z‖ + 1 := by
  by_cases h : ‖z‖ ∈ Iio (1 : ℝ)
  · rw [indicator_of_mem h]
    linarith
  · rw [indicator_of_notMem h, zero_add]
    have : 1 ≤ ‖z‖ := not_lt.1 h
    exact inv_le_one_of_one_le₀ (one_le_pow₀ this)

theorem ae_ne (x : E3) : ∀ᵐ y : E3, x - y ≠ 0 := by
  have h : ∀ᵐ y : E3, y ≠ x := by simp [ae_iff]
  exact h.mono fun y hy => sub_ne_zero.2 hy.symm

/-- The continuous part of the source: integrability and smoothing error. -/
theorem density_error (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {d : ℝ}
    (hd : 0 < d) (x : E3) : Integrable (fun y => ρ y / ‖x - y‖) ∧
      (∫ y, ρ y * plum d (x - y)) ≤ ∫ y, ρ y / ‖x - y‖ ∧
      ∫ y, ρ y / ‖x - y‖ ≤ (∫ y, ρ y * plum d (x - y)) + d * (B * invSqMass + ∫ y, ρ y) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have i1 : Integrable fun y => ρ y * plum d (x - y) :=
    hi.mul_bdd (c := 1 / d) ((continuous_plum hd).comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (plum_pos hd _)]
        exact plum_le hd _)
  set k : E3 → ℝ := fun x => (Iio (1 : ℝ)).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖ with hk
  have i2 : Integrable fun y => k (x - y) := integrable_invSq.comp_sub_left x
  have i3 : Integrable fun y => B * k (x - y) + ρ y := (i2.const_mul B).add hi
  have i4 : Integrable fun y => ρ y * plum d (x - y) + d * (B * k (x - y) + ρ y) :=
    i1.add (i3.const_mul d)
  have hk0 : ∀ z, 0 ≤ k z := fun z => by
    simp only [hk]
    exact indicator_nonneg (fun r _ => by positivity) _
  have hle : ∀ᵐ y : E3, ρ y / ‖x - y‖ ≤ ρ y * plum d (x - y) + d * (B * k (x - y) + ρ y) := by
    filter_upwards [ae_ne x] with y hy
    have h1 := mul_le_mul_of_nonneg_left (inv_norm_le hd hy) (h0 y)
    have h2 : ρ y * (‖x - y‖ ^ 2)⁻¹ ≤ B * k (x - y) + ρ y := by
      calc ρ y * (‖x - y‖ ^ 2)⁻¹ ≤ ρ y * (k (x - y) + 1) :=
            mul_le_mul_of_nonneg_left (invSq_le _) (h0 y)
        _ ≤ B * k (x - y) + ρ y := by nlinarith [mul_le_mul_of_nonneg_right (hB y) (hk0 (x - y))]
    have h3 := mul_le_mul_of_nonneg_left h2 hd.le
    rw [mul_one_div] at h1
    linarith
  have i5 : Integrable fun y => ρ y / ‖x - y‖ := by
    refine i4.mono' (hi.aestronglyMeasurable.aemeasurable.div
      (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [hle] with y hy
    rwa [Real.norm_of_nonneg (div_nonneg (h0 y) (norm_nonneg _))]
  refine ⟨i5, integral_mono_ae i1 i5 ?_, (integral_mono_ae i5 i4 hle).trans_eq ?_⟩
  · filter_upwards [ae_ne x] with y hy
    have h1 := mul_le_mul_of_nonneg_left (plum_le_inv_norm d hy) (h0 y)
    rwa [mul_one_div] at h1
  · rw [integral_add i1 (i3.const_mul d), integral_const_mul, integral_add (i2.const_mul B) hi,
      integral_const_mul, integral_sub_left_eq_self k volume x, invSqMass]

/-- One puncture: smoothing error where the smoothed potential is below `b`. -/
theorem puncture_error {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ a / (2 * b))
    {z : E3} (hz : a * plum d z < b) : a / ‖z‖ ≤ a * plum d z + d * (4 * b ^ 2 / a) := by
  have hp := plum_pos hd z
  have hsq := plum_sq hd z
  have h1 : a ^ 2 < b ^ 2 * (‖z‖ ^ 2 + d ^ 2) := by
    have h2 := pow_lt_pow_left₀ hz (by positivity) two_ne_zero
    have h3 : 0 < ‖z‖ ^ 2 + d ^ 2 := by positivity
    have h4 := mul_lt_mul_of_pos_right h2 h3
    calc a ^ 2 = (a * plum d z) ^ 2 * (‖z‖ ^ 2 + d ^ 2) := by
          linear_combination (-a ^ 2) * hsq
      _ < _ := h4
  have h5 : b ^ 2 * d ^ 2 ≤ a ^ 2 / 4 := by
    calc b ^ 2 * d ^ 2 ≤ b ^ 2 * (a / (2 * b)) ^ 2 := by gcongr
      _ = a ^ 2 / 4 := by
          field_simp
          ring
  have h6 : a ^ 2 / (4 * b ^ 2) ≤ ‖z‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos ha]
  have h7 : 0 < ‖z‖ ^ 2 := lt_of_lt_of_le (by positivity) h6
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at h7
  have h8 := mul_le_mul_of_nonneg_left (inv_norm_le hd hz0) ha.le
  have h9 : (‖z‖ ^ 2)⁻¹ ≤ 4 * b ^ 2 / a ^ 2 := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) h6
  have h10 : a * (d * (‖z‖ ^ 2)⁻¹) ≤ d * (4 * b ^ 2 / a) := by
    calc a * (d * (‖z‖ ^ 2)⁻¹) ≤ a * (d * (4 * b ^ 2 / a ^ 2)) := by gcongr
      _ = _ := by field_simp
  rw [mul_one_div] at h8
  linarith

/-- The smoothed potential approximates `ψ - 1` uniformly where it is bounded. -/
theorem source_approx (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B)
    (hi : Integrable ρ) (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ d, 0 < d ∧ (∀ i, b < pot (sourceMeasure α c ρ) d (c i)) ∧
      ∀ x, pot (sourceMeasure α c ρ) d x < b →
        punctureFactor α c ρ x ≤ (1 + ε) * (1 + pot (sourceMeasure α c ρ) d x) := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg h0
  have hm0 : 0 ≤ invSqMass := integral_nonneg fun x =>
    indicator_nonneg (fun r _ => by positivity) _
  set E := ∑ i, 4 * b ^ 2 / α i + (4 * π)⁻¹ * (B * invSqMass + ∫ y, ρ y) with hE
  have hE0 : 0 ≤ E := add_nonneg (sum_nonneg fun i _ => by have := hα i; positivity)
    (by positivity)
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ (∀ i, d < α i / (2 * b)) ∧ d * E < ε := by
    refine eventually_mem_nhdsWithin.and (Eventually.and (eventually_all.2 fun i => ?_) ?_)
    · have : 0 < α i / (2 * b) := div_pos (hα i) (by positivity)
      exact mem_of_superset (Ioo_mem_nhdsGT this) fun d hd => hd.2
    · have h : Tendsto (fun d : ℝ => d * E) (𝓝[>] 0) (𝓝 (0 * E)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h
      exact h.eventually_lt_const hε
  obtain ⟨d, hd, hdα, hdE⟩ := hev.exists
  have hterm : ∀ x i, 0 ≤ α i * plum d (x - c i) := fun x i =>
    mul_nonneg (hα i).le (plum_pos hd _).le
  have hcont : ∀ x, 0 ≤ (4 * π)⁻¹ * ∫ y, ρ y * plum d (x - y) := fun x =>
    mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (h0 y) (plum_pos hd _).le)
  have hsingle : ∀ x i, α i * plum d (x - c i) ≤ pot (sourceMeasure α c ρ) d x := fun x i => by
    rw [pot_source hα h0 hi hd]
    have := single_le_sum (fun j _ => hterm x j) (mem_univ i)
    linarith [hcont x]
  refine ⟨d, hd, fun i => lt_of_lt_of_le ?_ (hsingle (c i) i), fun x hx => ?_⟩
  · have h1 := hdα i
    have h2 : plum d (c i - c i) = d⁻¹ := by
      rw [sub_self, plum, norm_zero]
      simp [sqrt_sq hd.le]
    rw [h2, ← div_eq_mul_inv, lt_div_iff₀ hd]
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [mul_pos hd hb]
  · have hu := pot_nonneg (μ := sourceMeasure α c ρ) hd x
    have h1 : ∑ i, α i / ‖x - c i‖
        ≤ ∑ i, α i * plum d (x - c i) + d * ∑ i, 4 * b ^ 2 / α i := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ =>
        puncture_error (hα i) hb hd (hdα i).le ((hsingle x i).trans_lt hx)
    have h2 := mul_le_mul_of_nonneg_left (density_error h0 hB hi hd x).2.2
      (by positivity : 0 ≤ (4 * π)⁻¹)
    have h3 : punctureFactor α c ρ x ≤ 1 + pot (sourceMeasure α c ρ) d x + d * E := by
      rw [punctureFactor, pot_source hα h0 hi hd, hE]
      linarith
    nlinarith [mul_nonneg hε.le hu]

/-! ### Mass -/

/-- The ADM energy read off from the expansion at infinity is at least `2S`. -/
theorem two_mul_mass_le [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) {M : ℝ}
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    2 * (∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y) ≤ M := by
  have : (Bornology.cobounded E3).NeBot := inferInstance
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  set μ := sourceMeasure α c ρ with hμ
  have hball : ∀ R : ℕ, 2 * μ.real (closedBall 0 R) ≤ M := by
    intro R
    have hlow : ∀ x : E3, μ.real (closedBall 0 R) * (‖x‖ + R + 1)⁻¹ ≤ pot μ 1 x := by
      intro x
      have hin := integrable_plum (μ := μ) one_pos x
      calc μ.real (closedBall 0 R) * (‖x‖ + R + 1)⁻¹
          = ∫ _y in closedBall (0 : E3) R, (‖x‖ + R + 1)⁻¹ ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in closedBall (0 : E3) R, plum 1 (x - y) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (measure_lt_top _ _).ne)
              hin.integrableOn measurableSet_closedBall fun y hy => ?_
            rw [mem_closedBall, dist_zero_right] at hy
            rw [plum]
            have h1 := norm_sub_le x y
            have h2 := norm_nonneg (x - y)
            refine inv_anti₀ (by positivity) (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
            nlinarith
        _ ≤ pot μ 1 x :=
            setIntegral_le_integral hin (Eventually.of_forall fun y => (plum_pos one_pos _).le)
    have hlim : Tendsto (fun x : E3 => 2 * (μ.real (closedBall 0 R) * (1 - (R + 1)
        / (‖x‖ + (R + 1))))) (Bornology.cobounded E3)
        (𝓝 (2 * (μ.real (closedBall 0 R) * (1 - 0)))) := by
      refine ((Tendsto.const_sub 1 ?_).const_mul _).const_mul _
      exact (tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop).const_div_atTop _
    rw [sub_zero, mul_one] at hlim
    refine le_of_tendsto_of_tendsto hlim hM ?_
    have hfar : ∀ᶠ x in Bornology.cobounded E3, ∀ i, x - c i ≠ 0 := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [(tendsto_norm_cobounded_atTop (E := E3)).eventually_gt_atTop ‖c i‖]
        with x hx h
      rw [sub_eq_zero.1 h] at hx
      exact lt_irrefl _ hx
    filter_upwards [hfar] with x hx
    have h1 : pot μ 1 x ≤ punctureFactor α c ρ x - 1 := by
      rw [hμ, pot_source hα h0 hi one_pos, punctureFactor]
      have h2 := mul_le_mul_of_nonneg_left (density_error h0 hB hi one_pos x).2.1
        (by positivity : 0 ≤ (4 * π)⁻¹)
      have h3 : ∑ i, α i * plum 1 (x - c i) ≤ ∑ i, α i / ‖x - c i‖ :=
        sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_left (plum_le_inv_norm 1 (hx i)) (hα i).le
          rwa [mul_one_div] at this
      linarith
    have h4 := mul_le_mul_of_nonneg_left ((hlow x).trans h1)
      (by positivity : 0 ≤ 2 * ‖x‖)
    refine le_trans (le_of_eq ?_) h4
    have : ‖x‖ + R + 1 ≠ 0 := by positivity
    have : ‖x‖ + (R + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hU : ⋃ R : ℕ, closedBall (0 : E3) R = univ := iUnion_closedBall_nat 0
  have hmono : Monotone fun R : ℕ => closedBall (0 : E3) R := fun p q h =>
    closedBall_subset_closedBall (by exact_mod_cast h)
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at ht
  have ht' : Tendsto (fun R : ℕ => 2 * μ.real (closedBall 0 R)) atTop
      (𝓝 (2 * μ.real univ)) :=
    ((ENNReal.tendsto_toReal (measure_lt_top _ _).ne).comp ht).const_mul 2
  rw [← source_mass (c := c) hα h0 hi]
  exact le_of_tendsto ht' (Eventually.of_forall hball)

end

/-! ### The theorems -/

/-- **Puncture data with `K ≠ 0`.** Any number of punctures at any distance, any positive
masses, any bounded integrable source `ρ ≥ 0`: `√(A / 16π) ≤ (49 / 48) M`, where `A` is the least
area enclosing the punctures and `M` the ADM energy. -/
theorem puncture_penrose_near_sharp [Nonempty ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ}
    {B A M : ℝ} (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B)
    (hi : Integrable ρ) (hA : IsCoareaFloor (punctureFactor α c ρ) c A)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass A ≤ 49 / 48 * M := by
  have hfin := isFiniteMeasure_source (α := α) (c := c) hi
  have hI0 : 0 ≤ ∫ y, ρ y := integral_nonneg h0
  have hm := two_mul_mass_le hα h0 hB hi hM
  set S := ∑ i, α i + (4 * π)⁻¹ * ∫ y, ρ y with hS
  have hS0 : 0 < S := add_pos_of_pos_of_nonneg (sum_pos (fun i _ => hα i) univ_nonempty)
    (by positivity)
  have hψ : ∀ x, 0 ≤ punctureFactor α c ρ x := fun x => by
    have h1 : 0 ≤ ∑ i, α i / ‖x - c i‖ :=
      sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _)
    have h2 : 0 ≤ ∫ y, ρ y / ‖x - y‖ :=
      integral_nonneg fun y => div_nonneg (h0 y) (norm_nonneg _)
    rw [punctureFactor]
    positivity
  have h := area_le_of_approx hA hψ hS0 (source_mass hα h0 hi) (source_approx hα h0 hB hi)
  have hM0 : 0 ≤ M := by linarith
  rw [penroseMass_le_iff (by positivity)]
  have h2 : (2 * S) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (49 / 48) ^ 2 * (16 * π))
  linarith

/-- **Brill–Lindquist data at any distance, constant `49 / 48`.** -/
theorem brillLindquist_penrose_near_sharp [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {A M : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ 49 / 48 * M := by
  rw [← punctureFactor_zero] at hA hM
  exact puncture_penrose_near_sharp hα (fun _ => le_rfl) (fun _ => le_rfl)
    (integrable_zero _ _ _) hA hM

end Penrose

end
