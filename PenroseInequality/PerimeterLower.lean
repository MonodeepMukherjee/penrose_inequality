/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Perimeter
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A lower bound for the least enclosing perimeter

The bounds proved for the capacity hold for `enclosingPerimeter` too:
`64 π ∑ᵢ ∑ⱼ αᵢ² αⱼ / (αᵢ + (27/16) |cᵢ - cⱼ|) ≤ enclosingPerimeter`, and for one black hole it is
exactly `16 π M²`. So the perimeter in `Perimeter.lean` is not trivially small.

For a bounded open `Ω` containing `c`, `fluxField` is `(x - c) / |x - c|³` cut off smoothly near
`c` (inside `Ω`) and far away (outside `Ω`). Its divergence over `Ω` integrates to `4 π`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal

/-! ### The radial profile -/

/-- A smooth cutoff in `s = |x - c|²`: `0` for `s ≤ a`, `1` on `[2a, b]`, `0` for `s ≥ 2b`. -/
noncomputable def profileCut (a b s : ℝ) : ℝ :=
  smoothTransition ((s - a) / a) * smoothTransition (2 - s / b)

/-- The cutoff times `s ^ (-3/2)`. -/
noncomputable def profile (a b s : ℝ) : ℝ := profileCut a b s * s ^ (-(3 / 2) : ℝ)

section Profile

variable {a b s : ℝ}

theorem profileCut_mem (a b s : ℝ) : profileCut a b s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
      (smoothTransition.le_one _)⟩

theorem profileCut_eq_one (ha : 0 < a) (hb : 0 < b) (h1 : 2 * a ≤ s) (h2 : s ≤ b) :
    profileCut a b s = 1 := by
  have h3 : 1 ≤ (s - a) / a := (one_le_div ha).2 (by linarith)
  have h4 : s / b ≤ 1 := (div_le_one hb).2 h2
  rw [profileCut, smoothTransition.one_of_one_le h3,
    smoothTransition.one_of_one_le (by linarith), one_mul]

theorem profile_eq_zero_of_le (ha : 0 < a) (h : s ≤ a) : profile a b s = 0 := by
  have h3 : (s - a) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  rw [profile, profileCut, smoothTransition.zero_of_nonpos h3, zero_mul, zero_mul]

theorem profile_eq_zero_of_ge (hb : 0 < b) (h : 2 * b ≤ s) : profile a b s = 0 := by
  have h3 : 2 ≤ s / b := (le_div_iff₀ hb).2 h
  rw [profile, profileCut, smoothTransition.zero_of_nonpos (x := 2 - s / b) (by linarith),
    mul_zero, zero_mul]

theorem contDiff_profile (ha : 0 < a) (b : ℝ) : ContDiff ℝ 1 (profile a b) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s a with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with y hy
    exact profile_eq_zero_of_le ha hy.le
  · have h1 : ContDiffAt ℝ 1 (fun s : ℝ => s ^ (-(3 / 2) : ℝ)) s :=
      contDiffAt_rpow_const_of_ne (ha.trans_le h).ne'
    have h2 : ContDiff ℝ 1 fun s => smoothTransition ((s - a) / a) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have h3 : ContDiff ℝ 1 fun s => smoothTransition (2 - s / b) :=
      smoothTransition.contDiff.comp (by fun_prop)
    exact (h2.mul h3).contDiffAt.mul h1

/-- Where the cutoff is `1`, the field is divergence free. -/
theorem profile_div_eq_zero (ha : 0 < a) (h1 : 2 * a < s) (h2 : s < b) :
    3 * profile a b s + 2 * s * deriv (profile a b) s = 0 := by
  have hs : 0 < s := by linarith
  have hloc : profile a b =ᶠ[𝓝 s] fun s => s ^ (-(3 / 2) : ℝ) := by
    filter_upwards [eventually_gt_nhds h1, eventually_lt_nhds h2] with y hy1 hy2
    rw [profile, profileCut_eq_one ha (hs.trans h2) hy1.le hy2.le, one_mul]
  rw [hloc.deriv_eq, hloc.self_of_nhds, (hasDerivAt_rpow_const (Or.inl hs.ne')).deriv,
    rpow_sub_one hs.ne']
  field_simp
  ring

theorem sq_rpow_neg {r : ℝ} (hr : 0 < r) : (r ^ 2) ^ (-(3 / 2) : ℝ) = (r ^ 3)⁻¹ := by
  rw [← rpow_natCast r 2, ← rpow_mul hr.le, ← rpow_natCast r 3, ← rpow_neg hr.le]
  norm_num

/-- The flux through spheres rises from `0` to `1`. -/
theorem integral_profile (ha : 0 < a) {r : ℝ} (hr : 0 < r) (h1 : 2 * a ≤ r ^ 2)
    (h2 : r ^ 2 ≤ b) :
    ∫ t in (0 : ℝ)..r, t ^ 2 * (3 * profile a b (t ^ 2)
      + 2 * t ^ 2 * deriv (profile a b) (t ^ 2)) = 1 := by
  have hp := contDiff_profile ha b
  have hp' : Continuous (deriv (profile a b)) := hp.continuous_deriv le_rfl
  have hpc := hp.continuous
  have hd : ∀ t ∈ uIcc 0 r, HasDerivAt (fun t : ℝ => t ^ 3 * profile a b (t ^ 2))
      (t ^ 2 * (3 * profile a b (t ^ 2) + 2 * t ^ 2 * deriv (profile a b) (t ^ 2))) t := by
    intro t _
    have h3 := (hp.differentiable one_ne_zero (t ^ 2)).hasDerivAt.comp t (hasDerivAt_pow 2 t)
    refine ((hasDerivAt_pow 3 t).mul h3).congr_deriv ?_
    rw [Function.comp_apply]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _), profile,
    profileCut_eq_one ha ((by positivity : 0 < r ^ 2).trans_le h2) h1 h2, sq_rpow_neg hr]
  have := hr.ne'
  simp [this]

end Profile

/-! ### The flux field -/

/-- `(x - c) / |x - c|³`, cut off near `c` and far away. -/
noncomputable def fluxField (c : E3) (a b : ℝ) (x : E3) : E3 :=
  profile a b (‖x - c‖ ^ 2) • (x - c)

section Flux

variable {c : E3} {a b : ℝ}

theorem contDiff_fluxField (c : E3) (ha : 0 < a) (b : ℝ) : ContDiff ℝ 1 (fluxField c a b) := by
  have h1 : ContDiff ℝ 1 fun x : E3 => x - c := by fun_prop
  exact ((contDiff_profile ha b).comp (h1.norm_sq ℝ)).smul h1

theorem hasCompactSupport_fluxField (c : E3) (a : ℝ) (hb : 0 < b) :
    HasCompactSupport (fluxField c a b) := by
  refine HasCompactSupport.intro (isCompact_closedBall c (2 * b + 1)) fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  rw [fluxField, profile_eq_zero_of_ge hb (by nlinarith), zero_smul]

theorem norm_fluxField_le (c : E3) (a b : ℝ) (x : E3) :
    ‖fluxField c a b x‖ ≤ 1 / ‖x - c‖ ^ 2 := by
  rcases (norm_nonneg (x - c)).eq_or_lt with h | h
  · rw [fluxField, norm_smul, ← h]
    simp
  · have h1 := profileCut_mem a b (‖x - c‖ ^ 2)
    rw [fluxField, norm_smul, profile, sq_rpow_neg h, norm_mul, norm_of_nonneg h1.1,
      norm_inv, norm_pow, norm_norm]
    calc _ ≤ 1 * (‖x - c‖ ^ 3)⁻¹ * ‖x - c‖ := by
          gcongr
          exact h1.2
      _ = _ := by field_simp

theorem divergence_fluxField (c : E3) (ha : 0 < a) (b : ℝ) (x : E3) :
    divergence (fluxField c a b) x = 3 * profile a b (‖x - c‖ ^ 2)
      + 2 * ‖x - c‖ ^ 2 * deriv (profile a b) (‖x - c‖ ^ 2) := by
  have h1 : HasFDerivAt (fun x : E3 => x - c) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const c
  have h2 := ((contDiff_profile ha b).differentiable one_ne_zero
    (‖x - c‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x h1.norm_sq
  have h3 : HasFDerivAt (fluxField c a b) _ x := h2.smul h1
  have hn : ∑ k, (x - c) k * (x - c) k = ‖x - c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hk : ∀ k, fderiv ℝ (fluxField c a b) x (EuclideanSpace.single k 1) k
      = profile a b (‖x - c‖ ^ 2)
        + 2 * deriv (profile a b) (‖x - c‖ ^ 2) * ((x - c) k * (x - c) k) := fun k => by
    rw [h3.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  rw [divergence, sum_congr rfl fun k _ => hk k, sum_add_distrib, ← mul_sum, hn]
  simp
  ring

/-- The divergence over a bounded open set around `c` integrates to `4 π`. -/
theorem exists_flux {Ω : Set E3} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : c ∈ Ω) :
    ∃ a b, 0 < a ∧ 0 < b ∧ ∫ x in Ω, divergence (fluxField c a b) x = 4 * π := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ c hc
  obtain ⟨R, hR⟩ := hb.subset_closedBall c
  set b := (max R ε + 1) ^ 2
  have hRb : ∀ r, 0 ≤ r → r ≤ max R ε → r ^ 2 < b := fun r h0 h => by
    have : r < max R ε + 1 := by linarith
    exact pow_lt_pow_left₀ this h0 two_ne_zero
  have hεb := hRb ε hε.le (le_max_right _ _)
  have ha : 0 < ε ^ 2 / 4 := by positivity
  refine ⟨ε ^ 2 / 4, b, ha, by positivity, ?_⟩
  set k : ℝ → ℝ := fun r => 3 * profile (ε ^ 2 / 4) b (r ^ 2)
    + 2 * r ^ 2 * deriv (profile (ε ^ 2 / 4) b) (r ^ 2)
  have hind : ∀ x, Ω.indicator (divergence (fluxField c (ε ^ 2 / 4) b)) x
      = (Iio ε).indicator k ‖x - c‖ := by
    intro x
    have hk : divergence (fluxField c (ε ^ 2 / 4) b) x = k ‖x - c‖ :=
      divergence_fluxField c ha b x
    by_cases h1 : ‖x - c‖ < ε
    · rw [indicator_of_mem (show ‖x - c‖ ∈ Iio ε from h1),
        indicator_of_mem (hball (by rwa [mem_ball, dist_eq_norm])), hk]
    · rw [indicator_of_notMem (show ‖x - c‖ ∉ Iio ε from h1)]
      by_cases h2 : x ∈ Ω
      · have h3 := hR h2
        rw [mem_closedBall, dist_eq_norm] at h3
        rw [indicator_of_mem h2, hk]
        refine profile_div_eq_zero ha ?_ (hRb _ (norm_nonneg _) (h3.trans (le_max_left _ _)))
        have h4 : ε ^ 2 ≤ ‖x - c‖ ^ 2 := pow_le_pow_left₀ hε.le (not_lt.1 h1) 2
        linarith [sq_pos_of_pos hε]
      · rw [indicator_of_notMem h2]
  have hvol : (volume : Measure E3).real (ball 0 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    rw [ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ 2 • (Iio ε).indicator k y = 1 := by
    rw [← integral_profile ha hε (by linarith [sq_pos_of_pos hε]) hεb.le,
      intervalIntegral.integral_of_le hε.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext y
    by_cases h1 : 0 < y <;> by_cases h2 : y < ε <;> simp [indicator, h1, h2, k]
  rw [← integral_indicator hΩ.measurableSet]
  simp_rw [hind]
  rw [integral_sub_right_eq_self (fun x : E3 => (Iio ε).indicator k ‖x‖) c,
    integral_fun_norm_addHaar, hdim, hvol, hrad]
  simp
  ring

end Flux

/-! ### The lower bound -/

theorem divergence_sum_smul {ι : Type*} [Fintype ι] {β : ι → ℝ} {X : ι → E3 → E3}
    (hX : ∀ i, ContDiff ℝ 1 (X i)) (x : E3) :
    divergence (fun x => ∑ i, β i • X i x) x = ∑ i, β i * divergence (X i) x := by
  have h : HasFDerivAt (fun x => ∑ i, β i • X i x) (∑ i, β i • fderiv ℝ (X i) x) x :=
    HasFDerivAt.fun_sum fun i _ =>
      ((hX i).differentiable one_ne_zero x).hasFDerivAt.const_smul (β i)
  simp only [divergence, h.fderiv, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp [_root_.sum_apply]

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3}

/-- **Lower bound for the least enclosing perimeter**, for any number of black holes at any
distance. -/
theorem interaction_le_enclosingPerimeter (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, interactionWeight α c i)
      ≤ enclosingPerimeter (brillLindquist α c) c := by
  refine le_iInf fun Ω => le_iInf fun hΩ => le_iInf fun hb => le_iInf fun hc => ?_
  choose a b ha hb hflux using fun i => exists_flux hΩ hb (hc i)
  have hw := interactionWeight_nonneg c hα
  set X : E3 → E3 := fun x => ∑ i, (16 * interactionWeight α c i) • fluxField (c i) (a i) (b i) x
  have hXi : ∀ i, ContDiff ℝ 1 (fluxField (c i) (a i) (b i)) := fun i =>
    contDiff_fluxField (c i) (ha i) (b i)
  have hsi : ∀ i, HasCompactSupport (fluxField (c i) (a i) (b i)) := fun i =>
    hasCompactSupport_fluxField (c i) (a i) (hb i)
  have hX : ContDiff ℝ 1 X := ContDiff.sum fun i _ => (hXi i).const_smul _
  have hs : HasCompactSupport X := by
    refine HasCompactSupport.intro (isCompact_iUnion fun i => hsi i) fun x hx => ?_
    rw [mem_iUnion, not_exists] at hx
    exact sum_eq_zero fun i _ => by rw [image_eq_zero_of_notMem_tsupport (hx i), smul_zero]
  have hbd : ∀ᵐ x, ‖X x‖ ≤ brillLindquist α c x ^ 4 := by
    filter_upwards [ae_all_iff.2 fun i => Measure.ae_ne volume (c i)] with x hx
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans
      (sum_interactionWeight_le hα hx))
    have h16 : 0 ≤ 16 * interactionWeight α c i := mul_nonneg (by norm_num) (hw i)
    rw [norm_smul, norm_of_nonneg h16, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (norm_fluxField_le _ _ _ x) h16
  refine le_trans (le_of_eq ?_) (le_iSup_of_le X <| le_iSup_of_le hX <| le_iSup_of_le hs <|
    le_iSup_of_le hbd le_rfl)
  congr 1
  simp_rw [X, divergence_sum_smul hXi]
  rw [integral_finsetSum _ fun i _ =>
    ((integrable_divergence (hXi i) (hsi i)).const_mul _).integrableOn, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hflux i]
  ring

/-- The least enclosing perimeter is at least the sum of the separate horizon areas. -/
theorem sum_le_enclosingPerimeter (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2) ≤ enclosingPerimeter (brillLindquist α c) c := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (interaction_le_enclosingPerimeter hα)
  gcongr with i _
  exact sq_le_interactionWeight c hα i

/-- **One black hole.** The least enclosing perimeter is exactly `16 π M²`, with `M = 2 α`. -/
theorem enclosingPerimeter_one [Unique ι] (hα : ∀ i, 0 < α i) :
    enclosingPerimeter (brillLindquist α c) c
      = ENNReal.ofReal (16 * π * (2 * α default) ^ 2) := by
  refine le_antisymm ((enclosingPerimeter_le_capacity (brillLindquist_measurable α c) c).trans
    (enclosingCapacity_one hα).le) (le_trans (le_of_eq ?_) (sum_le_enclosingPerimeter hα))
  rw [Fintype.sum_unique]
  congr 1
  ring

end Penrose

end
