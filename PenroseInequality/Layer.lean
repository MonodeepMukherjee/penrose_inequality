/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Flux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Test functions of the potential

Let `u` be the smoothed potential of a measure of mass `S`, `g ≥ 0` a continuous density of
integral `1` supported in `[a, b]`, `a > 0`, and `f = ∫ₐᵘ g`. The flux bound gives
`∫ g(u) |∇u|² ≤ 4π S`, so by Cauchy–Schwarz, if `W² g ≤ C`,

`(∫ W(u) |∇f|)² ≤ 4π S · C · (|{u ≥ a}| - |{u ≥ b}|)`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric

/-- A continuous nonnegative function supported in `[a, b]`, `0 < a < b`, with integral `1`. -/
structure IsDensity (g : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : Continuous g
  nonneg : ∀ z, 0 ≤ g z
  low : ∀ z ≤ a, g z = 0
  high : ∀ z, b ≤ z → g z = 0
  pos : 0 < a
  lt : a < b
  mass : ∫ t in a..b, g t = 1

/-- The profile `∫ₐᶻ g`. -/
noncomputable def primitive (g : ℝ → ℝ) (a z : ℝ) : ℝ := ∫ t in a..z, g t

namespace IsDensity

variable {g : ℝ → ℝ} {a b : ℝ}

theorem hasDerivAt (hg : IsDensity g a b) (z : ℝ) : HasDerivAt (primitive g a) (g z) z :=
  intervalIntegral.integral_hasDerivAt_right (hg.cont.intervalIntegrable _ _)
    (hg.cont.stronglyMeasurableAtFilter _ _) hg.cont.continuousAt

theorem contDiff (hg : IsDensity g a b) : ContDiff ℝ 1 (primitive g a) := by
  refine contDiff_one_iff_deriv.2 ⟨fun z => (hg.hasDerivAt z).differentiableAt, ?_⟩
  rw [show deriv (primitive g a) = g from funext fun z => (hg.hasDerivAt z).deriv]
  exact hg.cont

theorem monotone (hg : IsDensity g a b) : Monotone (primitive g a) :=
  monotone_of_deriv_nonneg (fun z => (hg.hasDerivAt z).differentiableAt) fun z => by
    rw [(hg.hasDerivAt z).deriv]
    exact hg.nonneg z

theorem eq_zero (hg : IsDensity g a b) {z : ℝ} (hz : z ≤ a) : primitive g a z = 0 := by
  rw [primitive, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [uIcc_of_ge hz] at ht
    exact hg.low t ht.2

theorem eq_one (hg : IsDensity g a b) {z : ℝ} (hz : b ≤ z) : primitive g a z = 1 := by
  have hi := fun p q => hg.cont.intervalIntegrable (μ := volume) p q
  have h0 : ∫ t in b..z, g t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hz] at ht
      exact hg.high t ht.1
  rw [primitive, ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b z), h0,
    hg.mass, add_zero]

theorem prim_nonneg (hg : IsDensity g a b) (z : ℝ) : 0 ≤ primitive g a z := by
  rw [← hg.eq_zero (min_le_right z a)]
  exact hg.monotone (min_le_left _ _)

theorem prim_le_one (hg : IsDensity g a b) (z : ℝ) : primitive g a z ≤ 1 := by
  rw [← hg.eq_one (le_max_right z b)]
  exact hg.monotone (le_max_left _ _)

end IsDensity

/-- Cauchy–Schwarz for real integrals. -/
theorem sq_integral_mul_le {p q : E3 → ℝ} (hp : Integrable fun x => p x ^ 2)
    (hq : Integrable fun x => q x ^ 2) (hpq : Integrable fun x => p x * q x) :
    (∫ x, p x * q x) ^ 2 ≤ (∫ x, p x ^ 2) * ∫ x, q x ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, p x ^ 2) * (t * t) + (2 * ∫ x, p x * q x) * t
      + ∫ x, q x ^ 2 := by
    intro t
    have h1 : ∫ x, (t * p x + q x) ^ 2 = (∫ x, p x ^ 2) * (t * t)
        + (2 * ∫ x, p x * q x) * t + ∫ x, q x ^ 2 := by
      have h2 : ∀ x, (t * p x + q x) ^ 2
          = t * t * p x ^ 2 + 2 * t * (p x * q x) + q x ^ 2 := fun x => by ring
      simp only [h2]
      have i1 : Integrable fun x => t * t * p x ^ 2 := hp.const_mul _
      have i2 : Integrable fun x => 2 * t * (p x * q x) := hpq.const_mul _
      have i3 : Integrable fun x => t * t * p x ^ 2 + 2 * t * (p x * q x) := i1.add i2
      rw [integral_add i3 hq, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← h1]
    exact integral_nonneg fun x => by positivity
  have := discrim_le_zero h
  rw [discrim] at this
  linarith

/-- `f = ∫ₐᵘ g`, with `u` the smoothed potential. -/
noncomputable def layer (μ : Measure E3) (d : ℝ) (g : ℝ → ℝ) (a : ℝ) (x : E3) : ℝ :=
  primitive g a (pot μ d x)

section

variable {μ : Measure E3} [IsFiniteMeasure μ] {d a b : ℝ} {g : ℝ → ℝ}

theorem isCompact_superlevel (hd : 0 < d) (ha : 0 < a) : IsCompact {x | a ≤ pot μ d x} := by
  refine isCompact_of_isClosed_isBounded (isClosed_le continuous_const (continuous_pot hd)) ?_
  have h := (tendsto_pot_cobounded (μ := μ) hd).eventually_lt_const ha
  have h2 : {x | pot μ d x < a}ᶜ = {x | a ≤ pot μ d x} := by
    ext x
    simp
  rw [← h2]
  exact Bornology.isBounded_def.2 (by rw [compl_compl]; exact h)

theorem hasFDerivAt_layer (hd : 0 < d) (hg : IsDensity g a b) (x : E3) :
    HasFDerivAt (layer μ d g a) (g (pot μ d x) • -(innerSL ℝ (potField μ d x))) x :=
  (hg.hasDerivAt _).comp_hasFDerivAt x (hasFDerivAt_pot hd x)

theorem norm_fderiv_layer (hd : 0 < d) (hg : IsDensity g a b) (x : E3) :
    ‖fderiv ℝ (layer μ d g a) x‖ = g (pot μ d x) * ‖potField μ d x‖ := by
  rw [(hasFDerivAt_layer hd hg x).fderiv, norm_smul, Real.norm_of_nonneg (hg.nonneg _), norm_neg,
    innerSL_apply_norm]

theorem contDiff_layer (hd : 0 < d) (hg : IsDensity g a b) : ContDiff ℝ 1 (layer μ d g a) := by
  refine hg.contDiff.comp (contDiff_one_iff_fderiv.2
    ⟨fun x => (hasFDerivAt_pot hd x).differentiableAt, ?_⟩)
  rw [show fderiv ℝ (pot μ d) = fun x => -(innerSL ℝ (potField μ d x)) from
    funext fun x => (hasFDerivAt_pot hd x).fderiv]
  exact ((innerSL ℝ).continuous.comp (continuous_potField hd)).neg

theorem hasCompactSupport_layer (hd : 0 < d) (hg : IsDensity g a b) :
    HasCompactSupport (layer μ d g a) :=
  HasCompactSupport.intro (isCompact_superlevel (μ := μ) hd hg.pos) fun _ hx =>
    hg.eq_zero (not_le.1 hx).le

theorem hasCompactSupport_density (hd : 0 < d) (hg : IsDensity g a b) :
    HasCompactSupport fun x => g (pot μ d x) :=
  HasCompactSupport.intro (isCompact_superlevel (μ := μ) hd hg.pos) fun _ hx =>
    hg.low _ (not_le.1 hx).le

/-- `∫ g(u) |∇u|² ≤ 4π S`. -/
theorem flux_layer_le (hd : 0 < d) (hg : IsDensity g a b) :
    ∫ x, g (pot μ d x) * ‖potField μ d x‖ ^ 2 ≤ 4 * π * μ.real univ := by
  have h := flux_le (μ := μ) hd (contDiff_layer (μ := μ) hd hg) (hasCompactSupport_layer hd hg)
    fun x => hg.prim_le_one _
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  simp only [(hasFDerivAt_layer hd hg x).fderiv]
  simp

/-- Cauchy–Schwarz on a layer, for any bound `Φ` of the flux. -/
theorem sq_integral_layer_le_of_flux (hd : 0 < d) (hg : IsDensity g a b) {W : ℝ → ℝ}
    (hW : Continuous W) {C Φ : ℝ} (hC : ∀ z, 0 ≤ z → W z ^ 2 * g z ≤ C)
    (hΦ : ∫ x, g (pot μ d x) * ‖potField μ d x‖ ^ 2 ≤ Φ) :
    (∫ x, W (pot μ d x) * ‖fderiv ℝ (layer μ d g a) x‖) ^ 2 ≤ Φ
      * (C * (volume.real {x | a ≤ pot μ d x} - volume.real {x | b ≤ pot μ d x})) := by
  have hv := continuous_pot (μ := μ) hd
  have hF := continuous_potField (μ := μ) hd
  have hgv : Continuous fun x => g (pot μ d x) := hg.cont.comp hv
  have hWv : Continuous fun x => W (pot μ d x) := hW.comp hv
  have hs := hasCompactSupport_density (μ := μ) hd hg
  have hsq : ∀ x, √(g (pot μ d x)) ^ 2 = g (pot μ d x) := fun x => sq_sqrt (hg.nonneg _)
  have e1 : ∀ x, (W (pot μ d x) * √(g (pot μ d x))) ^ 2 = W (pot μ d x) ^ 2 * g (pot μ d x) :=
    fun x => by rw [mul_pow, hsq]
  have e2 : ∀ x, (√(g (pot μ d x)) * ‖potField μ d x‖) ^ 2
      = g (pot μ d x) * ‖potField μ d x‖ ^ 2 := fun x => by rw [mul_pow, hsq]
  have e3 : ∀ x, W (pot μ d x) * √(g (pot μ d x)) * (√(g (pot μ d x)) * ‖potField μ d x‖)
      = W (pot μ d x) * ‖fderiv ℝ (layer μ d g a) x‖ := fun x => by
    rw [norm_fderiv_layer hd hg]
    linear_combination W (pot μ d x) * ‖potField μ d x‖ * hsq x
  have i1 : Integrable fun x => W (pot μ d x) ^ 2 * g (pot μ d x) :=
    ((hWv.pow 2).mul hgv).integrable_of_hasCompactSupport hs.mul_left
  have i2 : Integrable fun x => g (pot μ d x) * ‖potField μ d x‖ ^ 2 :=
    (hgv.mul (hF.norm.pow 2)).integrable_of_hasCompactSupport hs.mul_right
  have i3 : Integrable fun x => W (pot μ d x) * ‖fderiv ℝ (layer μ d g a) x‖ := by
    simp only [norm_fderiv_layer hd hg]
    exact (hWv.mul (hgv.mul hF.norm)).integrable_of_hasCompactSupport hs.mul_right.mul_left
  have h := sq_integral_mul_le (p := fun x => W (pot μ d x) * √(g (pot μ d x)))
    (q := fun x => √(g (pot μ d x)) * ‖potField μ d x‖) (by simpa only [e1] using i1)
    (by simpa only [e2] using i2) (by simpa only [e3] using i3)
  simp only [e1, e2, e3] at h
  have ca := isCompact_superlevel (μ := μ) hd hg.pos
  have cb := isCompact_superlevel (μ := μ) hd (hg.pos.trans hg.lt)
  have h2 : ∫ x, W (pot μ d x) ^ 2 * g (pot μ d x)
      ≤ C * (volume.real {x | a ≤ pot μ d x} - volume.real {x | b ≤ pot μ d x}) := by
    have hsub : {x | b ≤ pot μ d x} ⊆ {x | a ≤ pot μ d x} := fun x hx => hg.lt.le.trans hx
    rw [← measureReal_sdiff hsub cb.measurableSet ca.measure_lt_top.ne, mul_comm C,
      ← smul_eq_mul, ← setIntegral_const,
      ← integral_indicator (ca.measurableSet.diff cb.measurableSet)]
    refine integral_mono i1 ((integrable_indicator_iff
      (ca.measurableSet.diff cb.measurableSet)).2 (integrableOn_const
        ((measure_mono sdiff_subset).trans_lt ca.measure_lt_top).ne)) fun x => ?_
    by_cases hx : x ∈ {x | a ≤ pot μ d x} \ {x | b ≤ pot μ d x}
    · rw [indicator_of_mem hx]
      exact hC _ (pot_nonneg hd x)
    · rw [indicator_of_notMem hx]
      have h0 : g (pot μ d x) = 0 := by
        rcases le_total (pot μ d x) a with h1 | h1
        · exact hg.low _ h1
        · refine hg.high _ ?_
          by_contra hb
          exact hx ⟨h1, hb⟩
      simp [h0]
  have h3 : 0 ≤ ∫ x, W (pot μ d x) ^ 2 * g (pot μ d x) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hg.nonneg _)
  calc _ ≤ _ := h
    _ ≤ (∫ x, W (pot μ d x) ^ 2 * g (pot μ d x)) * Φ :=
        mul_le_mul_of_nonneg_left hΦ h3
    _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 ((integral_nonneg fun x =>
          mul_nonneg (hg.nonneg _) (sq_nonneg _)).trans hΦ)

/-- **The basic estimate**: flux bound plus Cauchy–Schwarz. -/
theorem sq_integral_layer_le (hd : 0 < d) (hg : IsDensity g a b) {W : ℝ → ℝ}
    (hW : Continuous W) {C : ℝ} (hC : ∀ z, 0 ≤ z → W z ^ 2 * g z ≤ C) :
    (∫ x, W (pot μ d x) * ‖fderiv ℝ (layer μ d g a) x‖) ^ 2 ≤ 4 * π * μ.real univ
      * (C * (volume.real {x | a ≤ pot μ d x} - volume.real {x | b ≤ pot μ d x})) :=
  sq_integral_layer_le_of_flux hd hg hW hC (flux_layer_le hd hg)

end

/-! ### Cut-off densities -/

/-- `1` on `[a + η, b - η]`, `0` outside `[a, b]`, and linear in between. -/
noncomputable def trap (a b η z : ℝ) : ℝ := max 0 (min 1 (min (z - a) (b - z) / η))

section

variable {a b η : ℝ}

theorem continuous_trap : Continuous (trap a b η) := by
  unfold trap
  fun_prop

theorem trap_nonneg (z : ℝ) : 0 ≤ trap a b η z := le_max_left _ _

theorem trap_le_one (z : ℝ) : trap a b η z ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem trap_eq_zero (hη : 0 < η) {z : ℝ} (hz : z ≤ a ∨ b ≤ z) : trap a b η z = 0 := by
  have h : min (z - a) (b - z) ≤ 0 := by
    rcases hz with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg h hη.le))

theorem trap_eq_one (hη : 0 < η) {z : ℝ} (h1 : a + η ≤ z) (h2 : z ≤ b - η) :
    trap a b η z = 1 := by
  have h : 1 ≤ min (z - a) (b - z) / η := by
    rw [one_le_div hη]
    exact le_min (by linarith) (by linarith)
  rw [trap, min_eq_left h, max_eq_right zero_le_one]

/-- A positive continuous function, cut off and normalized, is a density. -/
theorem exists_density {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ z, 0 ≤ q z) (ha : 0 < a)
    (hη : 0 < η) (hab : a + 2 * η < b) {J : ℝ} (hJ : 0 < J)
    (hJq : J ≤ ∫ t in (a + η)..(b - η), q t) :
    ∃ g, IsDensity g a b ∧ ∀ z, J * g z ≤ q z := by
  have hc : Continuous fun z => q z * trap a b η z := hq.mul continuous_trap
  have hn : ∀ z, 0 ≤ q z * trap a b η z := fun z => mul_nonneg (hq0 z) (trap_nonneg z)
  have hm : J ≤ ∫ t in a..b, q t * trap a b η t := by
    refine hJq.trans ?_
    calc ∫ t in (a + η)..(b - η), q t
        = ∫ t in (a + η)..(b - η), q t * trap a b η t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le (by linarith)] at ht
          simp only [trap_eq_one hη ht.1 ht.2, mul_one]
      _ ≤ _ := intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (Eventually.of_forall hn) (hc.intervalIntegrable _ _)
  set m := ∫ t in a..b, q t * trap a b η t with hmdef
  have hm0 : 0 < m := hJ.trans_le hm
  refine ⟨fun z => q z * trap a b η z / m, ⟨hc.div_const _, fun z => div_nonneg (hn z) hm0.le,
    fun z hz => by simp [trap_eq_zero hη (Or.inl hz)],
    fun z hz => by simp [trap_eq_zero hη (Or.inr hz)], ha, by linarith, ?_⟩, fun z => ?_⟩
  · rw [intervalIntegral.integral_div, ← hmdef, div_self hm0.ne']
  · calc J * (q z * trap a b η z / m) ≤ m * (q z * trap a b η z / m) :=
          mul_le_mul_of_nonneg_right hm (div_nonneg (hn z) hm0.le)
      _ = q z * trap a b η z := by field_simp
      _ ≤ q z := mul_le_of_le_one_right (hq0 z) (trap_le_one z)

end

end Penrose

end
