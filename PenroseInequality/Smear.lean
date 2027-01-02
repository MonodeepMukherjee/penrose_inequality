/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Flux
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Smoothing a density

The kernel `plumDiv d / 4π` is an approximate identity: for `ρ ≥ 0` integrable and `d` small,
`∫ ρ(y) ∫ f(x) plumDiv d (x - y) dx dy ≤ 4π ∫ ρ f + ε`, uniformly in `0 ≤ f ≤ 1`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric

variable {ρ : E3 → ℝ}

/-- Translation is continuous in `L¹`, for continuous functions of compact support. -/
theorem tendsto_translate_aux {g : E3 → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Tendsto (fun z : E3 => ∫ x, |g (x - z) - g x|) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hout : ∀ x : E3, R < ‖x‖ → g x = 0 := fun x hx => by
    by_contra h
    have := hR (subset_tsupport g h)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure E3))
    (l := 𝓝 (0 : E3)) (F := fun z x => |g (x - z) - g x|) (f := fun _ => 0)
    ((closedBall (0 : E3) (R + 1)).indicator fun _ => 2 * C)
    (Eventually.of_forall fun z =>
      ((hg.comp (by fun_prop)).sub hg).abs.aestronglyMeasurable) ?_
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top).ne))
    (Eventually.of_forall fun x => ?_)
  · simpa using h
  · filter_upwards [ball_mem_nhds (0 : E3) one_pos] with z hz
    rw [mem_ball, dist_zero_right] at hz
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E3) (R + 1)
    · rw [indicator_of_mem hx, norm_eq_abs, abs_abs]
      have h1 := hC (x - z)
      have h2 := hC x
      rw [norm_eq_abs] at h1 h2
      exact (abs_sub _ _).trans (by linarith)
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      have h1 := norm_sub_norm_le x z
      rw [hout x (by linarith), hout (x - z) (by linarith)]
      simp
  · have h1 : Continuous fun z : E3 => |g (x - z) - g x| := by fun_prop
    simpa using h1.tendsto 0

/-- Translation is continuous in `L¹`. -/
theorem exists_translate_le (hi : Integrable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ ∀ z : E3, ‖z‖ < r → ∫ x, |ρ (x - z) - ρ x| ≤ ε := by
  obtain ⟨g, hs, hρg, hg, hgi⟩ := hi.exists_hasCompactSupport_integral_sub_le
    (by positivity : 0 < ε / 3)
  have h1 := (tendsto_translate_aux hg hs).eventually_lt_const (by positivity : 0 < ε / 3)
  obtain ⟨r, hr, hr1⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r, hr, fun z hz => ?_⟩
  have h2 := hr1 (by simpa using hz : dist z 0 < r)
  have i1 : Integrable fun x => ‖ρ x - g x‖ := (hi.sub hgi).norm
  have i2 : Integrable fun x => ‖ρ (x - z) - g (x - z)‖ := i1.comp_sub_right z
  have i3 : Integrable fun x => |g (x - z) - g x| := ((hgi.comp_sub_right z).sub hgi).norm
  have i4 : Integrable fun x => |ρ (x - z) - ρ x| := ((hi.comp_sub_right z).sub hi).norm
  have i5 : Integrable fun x => ‖ρ (x - z) - g (x - z)‖ + |g (x - z) - g x| := i2.add i3
  calc ∫ x, |ρ (x - z) - ρ x|
      ≤ ∫ x, (‖ρ (x - z) - g (x - z)‖ + |g (x - z) - g x| + ‖ρ x - g x‖) := by
        refine integral_mono i4 (i5.add i1) fun x => ?_
        simp only [norm_eq_abs]
        have e : ρ (x - z) - ρ x
            = ρ (x - z) - g (x - z) + (g (x - z) - g x) + -(ρ x - g x) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        have := abs_add_le (ρ (x - z) - g (x - z)) (g (x - z) - g x)
        linarith
    _ = (∫ x, ‖ρ (x - z) - g (x - z)‖) + (∫ x, |g (x - z) - g x|) + ∫ x, ‖ρ x - g x‖ := by
        rw [integral_add i5 i1, integral_add i2 i3]
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [integral_sub_right_eq_self (fun x => ‖ρ x - g x‖) z]
        gcongr
    _ = ε := by ring

/-- Away from `0` the kernel is `O(d²)`. -/
theorem plumDiv_tail {d r : ℝ} (hd : 0 < d) (hr : 0 < r) {z : E3} (hz : r ≤ ‖z‖) :
    plumDiv d z ≤ d ^ 2 * (1 + 1 / r) ^ 5 * plumDiv 1 z := by
  have hz0 : 0 < ‖z‖ := hr.trans_le hz
  have h1 : plum d z ≤ (1 + 1 / r) * plum 1 z := by
    refine (plum_le_inv_norm d (norm_pos_iff.1 hz0)).trans ?_
    have h2 : 1 / (‖z‖ + 1) ≤ plum 1 z := by
      rw [plum, one_div]
      refine inv_anti₀ (by positivity) (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      nlinarith
    calc 1 / ‖z‖ = (1 + 1 / ‖z‖) * (1 / (‖z‖ + 1)) := by field_simp
      _ ≤ (1 + 1 / r) * plum 1 z := by gcongr
  have h2 := plum_pos hd z
  rw [plumDiv, plumDiv]
  calc 3 * d ^ 2 * plum d z ^ 5 ≤ 3 * d ^ 2 * ((1 + 1 / r) * plum 1 z) ^ 5 := by gcongr
    _ = _ := by ring

/-- **The smoothing estimate**, uniform in the test function. -/
theorem exists_smear_le (h0 : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ d, 0 < d → d < δ → ∀ f : E3 → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ 1) →
      ∫ y, ρ y * ∫ x, f x * plumDiv d (x - y) ≤ 4 * π * ((∫ x, ρ x * f x) + ε) := by
  obtain ⟨r, hr, hT⟩ := exists_translate_le hi (half_pos hε)
  have hI : 0 ≤ ∫ x, ρ x := integral_nonneg h0
  set C := (1 + 1 / r) ^ 5 * ∫ x, ρ x with hCdef
  have hC : 0 ≤ C := by positivity
  refine ⟨min 1 (ε / 2 / (C + 1)), by positivity, fun d hd hdδ f hf hf0 hf1 => ?_⟩
  have hd1 : d < 1 := hdδ.trans_le (min_le_left _ _)
  have hd2 : d * (C + 1) < ε / 2 :=
    (lt_div_iff₀ (by positivity)).1 (hdδ.trans_le (min_le_right _ _))
  have hD := integrable_plumDiv hd
  have hprod : Integrable (Function.uncurry fun y z : E3 => ρ y * (f (y + z) * plumDiv d z))
      ((volume : Measure E3).prod volume) := by
    have h := (hi.mul_prod hD).bdd_mul (c := 1) (f := fun p : E3 × E3 => f (p.1 + p.2))
      (by fun_prop) (Eventually.of_forall fun p => by
        rw [norm_of_nonneg (hf0 _)]
        exact hf1 _)
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry]
    ring
  have e1 : ∀ y, ρ y * ∫ x, f x * plumDiv d (x - y)
      = ∫ z, ρ y * (f (y + z) * plumDiv d z) := fun y => by
    rw [integral_const_mul, ← integral_add_right_eq_self _ y]
    simp [add_comm]
  simp only [e1]
  rw [integral_integral_swap hprod]
  have i1 : Integrable fun x => ρ x * f x := hi.mul_bdd (c := 1) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [norm_of_nonneg (hf0 _)]
      exact hf1 _)
  have hi2 : ∀ z : E3, Integrable fun y => ρ y * f (y + z) := fun z =>
    hi.mul_bdd (c := 1) (hf.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_of_nonneg (hf0 _)]
        exact hf1 _)
  have near : ∀ z : E3, ‖z‖ < r → ∫ y, ρ y * f (y + z) ≤ (∫ x, ρ x * f x) + ε / 2 := by
    intro z hz
    have e2 : ∫ y, ρ y * f (y + z) = ∫ x, ρ (x - z) * f x := by
      rw [← integral_sub_right_eq_self _ z]
      simp
    have i3 : Integrable fun x => ρ (x - z) * f x := by
      simpa using (hi2 z).comp_sub_right z
    have i4 : Integrable fun x => |ρ (x - z) - ρ x| := ((hi.comp_sub_right z).sub hi).norm
    rw [e2]
    refine (integral_mono i3 (i1.add i4) fun x => ?_).trans ?_
    · simp only [Pi.add_apply]
      have h1 : (ρ (x - z) - ρ x) * f x ≤ |ρ (x - z) - ρ x| * 1 :=
        mul_le_mul (le_abs_self _) (hf1 x) (hf0 x) (abs_nonneg _)
      linarith
    · simp only [Pi.add_apply]
      rw [integral_add i1 i4]
      linarith [hT z hz]
  have far : ∀ z : E3, ∫ y, ρ y * f (y + z) ≤ ∫ x, ρ x := fun z =>
    integral_mono (hi2 z) hi fun y => mul_le_of_le_one_right (h0 y) (hf1 _)
  have hK : 0 ≤ ∫ x, ρ x * f x := integral_nonneg fun x => mul_nonneg (h0 x) (hf0 x)
  have hpt : ∀ z : E3, ∫ y, ρ y * (f (y + z) * plumDiv d z)
      ≤ ((∫ x, ρ x * f x) + ε / 2) * plumDiv d z + d ^ 2 * C * plumDiv 1 z := by
    intro z
    have e3 : ∫ y, ρ y * (f (y + z) * plumDiv d z)
        = (∫ y, ρ y * f (y + z)) * plumDiv d z := by
      rw [← integral_mul_const]
      simp only [mul_assoc]
    have hp := plumDiv_nonneg hd z
    have hp1 := plumDiv_nonneg one_pos z
    rw [e3]
    rcases lt_or_ge ‖z‖ r with hz | hz
    · have h1 := mul_le_mul_of_nonneg_right (near z hz) hp
      have h2 : 0 ≤ d ^ 2 * C * plumDiv 1 z := by positivity
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (far z) hp
      have h2 := mul_le_mul_of_nonneg_left (plumDiv_tail hd hr hz) hI
      have h3 : 0 ≤ ((∫ x, ρ x * f x) + ε / 2) * plumDiv d z := by positivity
      have h4 : (∫ x, ρ x) * (d ^ 2 * (1 + 1 / r) ^ 5 * plumDiv 1 z)
          = d ^ 2 * C * plumDiv 1 z := by
        rw [hCdef]
        ring
      linarith
  have i5 := (hD.const_mul ((∫ x, ρ x * f x) + ε / 2))
  have i6 := ((integrable_plumDiv one_pos).const_mul (d ^ 2 * C))
  calc ∫ z, ∫ y, ρ y * (f (y + z) * plumDiv d z)
      ≤ ∫ z, (((∫ x, ρ x * f x) + ε / 2) * plumDiv d z + d ^ 2 * C * plumDiv 1 z) :=
        integral_mono hprod.integral_prod_right (i5.add i6) hpt
    _ = ((∫ x, ρ x * f x) + ε / 2) * (4 * π) + d ^ 2 * C * (4 * π) := by
        rw [integral_add i5 i6, integral_const_mul, integral_const_mul, integral_plumDiv hd,
          integral_plumDiv one_pos]
    _ = 4 * π * ((∫ x, ρ x * f x) + (ε / 2 + d ^ 2 * C)) := by ring
    _ ≤ _ := by
        gcongr
        have : d ^ 2 * C ≤ d * (C + 1) := by nlinarith [mul_nonneg hd.le hC]
        linarith

end Penrose

end
