/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AnyDistance
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Many black holes at any distance, with a better constant

For Brill–Lindquist data with any number of punctures, any masses and **no condition on the
distances**, we prove `√(A / 16π) ≤ √(18 / (128 log 2 - 75)) M`, where the constant is below
`1.1453`. This improves the `1.378` of `brillLindquist_penrose_any_distance`.

The constant is not sharp, and the result is weaker than Bray's theorem, which gives the sharp
constant `1` for these data and is not proved here.

The area `A` enters through the hypothesis `IsCoareaFloor`: `A ≤ ∫ ψ⁴ |∇f|` for every
admissible test function `f`. That the least area enclosing the punctures has this property
follows from the coarea formula; see `isCoareaFloor_area` in `PenroseInequality.Sandwich`.

Let `u = ψ - 1` and `S = ∑ α`. We take `f = F u`, constant where `u ≤ 1 / 3`, with `F'`
proportional to `(1 - 1 / (9 u²)) (1 + u)⁻⁴`. The Cauchy–Schwarz inequality
`u² ≤ S ∑ α / r²` then bounds `ψ⁴ |∇f|` by a sum of radial kernels of compact support.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι]

/-! ### The radial kernel -/

/-- The kernel `1 / r² - 1 / (9 S²)`, cut off where it becomes negative, at `r = 3 S`. -/
noncomputable def sharperKernel (S r : ℝ) : ℝ := max 0 (1 / r ^ 2 - 1 / (9 * S ^ 2))

theorem sharperKernel_nonneg (S r : ℝ) : 0 ≤ sharperKernel S r := le_max_left _ _

theorem sq_mul_sharperKernel {S r : ℝ} (hS : 0 < S) (hr : 0 < r) :
    r ^ 2 * sharperKernel S r =
      (Ioc 0 (3 * S)).indicator (fun y => 1 - 1 / (9 * S ^ 2) * y ^ 2) r := by
  have h : 1 / r ^ 2 - 1 / (9 * S ^ 2) = (3 * S - r) * (3 * S + r) / (9 * S ^ 2 * r ^ 2) := by
    field_simp
    ring
  by_cases hrS : r ≤ 3 * S
  · rw [indicator_of_mem (show r ∈ Ioc 0 (3 * S) from ⟨hr, hrS⟩), sharperKernel, max_eq_right]
    · field_simp
    · rw [h]
      have : 0 ≤ 3 * S - r := by linarith
      positivity
  · rw [indicator_of_notMem (fun h' : r ∈ Ioc 0 (3 * S) => hrS h'.2), sharperKernel,
      max_eq_left, mul_zero]
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)

theorem integrableOn_sq_mul_sharperKernel {S : ℝ} (hS : 0 < S) :
    IntegrableOn (fun r => r ^ 2 * sharperKernel S r) (Ioi 0) := by
  rw [integrableOn_congr_fun (fun r hr => sq_mul_sharperKernel hS hr) measurableSet_Ioi]
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

theorem integral_sq_mul_sharperKernel {S : ℝ} (hS : 0 < S) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * sharperKernel S r = 2 * S := by
  have hsub : Set.Ioi 0 ∩ Set.Ioc 0 (3 * S) = Set.Ioc 0 (3 * S) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    tauto
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => sq_mul_sharperKernel hS hr),
    setIntegral_indicator measurableSet_Ioc,
    hsub,
    ← intervalIntegral.integral_of_le (by positivity)]
  have hd : ∀ x ∈ uIcc 0 (3 * S), HasDerivAt
      (fun y => y - 1 / (27 * S ^ 2) * y ^ 3)
      (1 - 1 / (9 * S ^ 2) * x ^ 2) x := by
    intro x _
    refine ((hasDerivAt_id' x).sub
      ((hasDerivAt_pow 3 x).const_mul _)).congr_deriv ?_
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

theorem integrable_sharperKernel {S : ℝ} (hS : 0 < S) (c : E3) :
    Integrable (fun x : E3 => sharperKernel S ‖x - c‖) := by
  have h : Integrable (fun x : E3 => sharperKernel S ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := sharperKernel S)]
    simpa using integrableOn_sq_mul_sharperKernel hS
  exact h.comp_sub_right c

theorem integral_sharperKernel {S : ℝ} (hS : 0 < S) (c : E3) :
    ∫ x : E3, sharperKernel S ‖x - c‖ = 8 * π * S := by
  have h1 := sphere_measure_univ
  rw [Measure.toSphere_real_apply_univ] at h1
  rw [integral_sub_right_eq_self (fun x : E3 => sharperKernel S ‖x‖) c,
    integral_fun_norm_addHaar (volume : Measure E3) (sharperKernel S), nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, h1]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Nat.add_one_sub_one]
  rw [integral_sq_mul_sharperKernel hS]
  ring

/-- Where the potential `u` is positive, Cauchy–Schwarz bounds the weighted gradient by
`∑ α sharperKernel`. -/
theorem weight_mul_sum_div_sq_le {α r : ι → ℝ} (hα : ∀ i, 0 < α i) (hS : 0 < ∑ k, α k)
    (hu : 0 < ∑ i, α i / r i) :
    (1 - 1 / (9 * (∑ i, α i / r i) ^ 2)) * ∑ i, α i / r i ^ 2
      ≤ ∑ i, α i * sharperKernel (∑ k, α k) (r i) := by
  have hcs : (∑ i, α i / r i) ^ 2 ≤ (∑ k, α k) * ∑ i, α i / r i ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => (hα i).le)
      (fun i _ => div_nonneg (hα i).le (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  set S := ∑ k, α k with hSdef
  set u := ∑ i, α i / r i
  set Q := ∑ i, α i / r i ^ 2 with hQ
  have h1 : ∑ i, α i * (1 / r i ^ 2 - 1 / (9 * S ^ 2)) ≤ ∑ i, α i * sharperKernel S (r i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hα i).le
  have h2 : ∑ i, α i * (1 / r i ^ 2 - 1 / (9 * S ^ 2)) = Q - S * (1 / (9 * S ^ 2)) := by
    rw [hSdef, sum_mul, hQ, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h3 : S * (1 / (9 * S ^ 2)) ≤ 1 / (9 * u ^ 2) * Q := by
    have h4 : S * (1 / (9 * S ^ 2)) = 1 / (9 * S) := by field_simp
    rw [h4, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-! ### The height function -/

/-- `(1 - 1 / (9 u²)) (1 + u)⁻⁴`, the derivative of the height function. -/
noncomputable def sharperSlope (u : ℝ) : ℝ := (1 - 1 / (9 * u ^ 2)) / (1 + u) ^ 4

/-- The total height `(128 log 2 - 75) / 144`, the integral of `sharperSlope` over
`(1 / 3, ∞)`. -/
noncomputable def sharperTotal : ℝ := (128 * log 2 - 75) / 144

/-- The integral of `sharperSlope` from `1 / 3` to `u`. -/
noncomputable def sharperHeight (u : ℝ) : ℝ :=
  sharperTotal + (1 / 9 * (u⁻¹ + 4 * (log u - log (1 + u)) + 3 * (1 + u)⁻¹ + ((1 + u)⁻¹) ^ 2)
    - 8 / 27 * ((1 + u)⁻¹) ^ 3)

theorem sharperTotal_gt : 13.7228 / 144 < sharperTotal := by
  rw [sharperTotal]
  have := log_two_gt_d9
  gcongr
  linarith

theorem sharperHeight_third : sharperHeight (1 / 3) = 0 := by
  have h1 : log (1 / 3) - log (1 + 1 / 3) = -(2 * log 2) := by
    rw [← log_div (by norm_num) (by norm_num), show (1 / 3 / (1 + 1 / 3) : ℝ) = (2 ^ 2)⁻¹ by
      norm_num, log_inv, log_pow]
    norm_num
  rw [sharperHeight, h1, sharperTotal]
  ring

theorem hasDerivAt_sharperHeight {u : ℝ} (hu : 0 < u) :
    HasDerivAt sharperHeight (sharperSlope u) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have h1 := (hasDerivAt_id' u).const_add 1
  have h2 := h1.fun_inv h1u
  have h3 := (((((hasDerivAt_inv hu.ne').add
    (((hasDerivAt_log hu.ne').sub (h1.log h1u)).const_mul 4)).add (h2.const_mul 3)).add
    (h2.fun_pow 2)).const_mul (1 / 9)).sub ((h2.fun_pow 3).const_mul (8 / 27))
  refine (h3.const_add sharperTotal).congr_deriv ?_
  rw [sharperSlope]
  push_cast
  field_simp
  ring

theorem sharperSlope_weight_nonneg {u : ℝ} (hu : 1 / 3 ≤ u) : 0 ≤ 1 - 1 / (9 * u ^ 2) := by
  have h0 : 0 < u := by linarith
  rw [sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem sharperSlope_nonneg {u : ℝ} (hu : 1 / 3 ≤ u) : 0 ≤ sharperSlope u := by
  have := sharperSlope_weight_nonneg hu
  exact div_nonneg this (by positivity)

theorem sharperSlope_pos {u : ℝ} (hu : 1 / 3 < u) : 0 < sharperSlope u := by
  have h0 : 0 < u := by linarith
  refine div_pos ?_ (by positivity)
  rw [sub_pos, div_lt_one (by positivity)]
  nlinarith

theorem sharperSlope_le_one {u : ℝ} (hu : 1 / 3 ≤ u) : sharperSlope u ≤ 1 := by
  have h0 : 0 < u := by linarith
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h1 : 0 ≤ 1 / (9 * u ^ 2) := by positivity
  have h2 : 1 ≤ (1 + u) ^ 4 := one_le_pow₀ (by linarith)
  linarith

theorem sharperHeight_strictMonoOn : StrictMonoOn sharperHeight (Ici (1 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun u hu => ?_) fun u hu => ?_
  · have hu' : 1 / 3 ≤ u := hu
    exact (hasDerivAt_sharperHeight (by linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hu
    have hu' : 1 / 3 < u := hu
    rw [(hasDerivAt_sharperHeight (by linarith)).deriv]
    exact sharperSlope_pos hu'

theorem sharperHeight_pos {T : ℝ} (hT : 1 / 3 < T) : 0 < sharperHeight T := by
  rw [← sharperHeight_third]
  exact sharperHeight_strictMonoOn self_mem_Ici hT.le hT

theorem sharperHeight_mono {s t : ℝ} (hs : 1 / 3 ≤ s) (hst : s ≤ t) :
    sharperHeight s ≤ sharperHeight t :=
  sharperHeight_strictMonoOn.monotoneOn hs (hs.trans hst) hst

theorem abs_sharperHeight_sub_le {s t : ℝ} (hs : 1 / 3 ≤ s) (ht : 1 / 3 ≤ t) :
    |sharperHeight s - sharperHeight t| ≤ |s - t| := by
  have h := (convex_Ici (1 / 3 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := sharperHeight) (f' := sharperSlope) (x := t) (y := s)
    (fun u hu => (hasDerivAt_sharperHeight
      (by linarith [show 1 / 3 ≤ u from hu])).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sharperSlope_nonneg hu)]
      exact sharperSlope_le_one hu) ht hs
  simpa using h

theorem tendsto_sharperHeight : Tendsto sharperHeight atTop (𝓝 sharperTotal) := by
  have h1 : Tendsto (fun u : ℝ => (1 + u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)
  have h2 : Tendsto (fun u : ℝ => log u - log (1 + u)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun u : ℝ => log (1 - (1 + u)⁻¹)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun u : ℝ => 1 - (1 + u)⁻¹) atTop (𝓝 1) := by
        simpa using h1.const_sub 1
      simpa using h4.log one_ne_zero
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    have h1u : 1 + u ≠ 0 := by linarith
    rw [← log_div hu.ne' h1u]
    congr 1
    field_simp
    ring
  have h5 := ((((tendsto_inv_atTop_zero.add (h2.const_mul 4)).add (h1.const_mul 3)).add
    (h1.pow 2)).const_mul (1 / 9)).sub ((h1.pow 3).const_mul (8 / 27))
  have h6 := h5.const_add sharperTotal
  norm_num only [mul_zero, add_zero, sub_zero] at h6
  exact h6

/-! ### The test function -/

/-- The test function: `0` where the potential is at most `1 / 3`, `1` where it is at least
`T`, and a normalized `sharperHeight` of the potential in between. -/
noncomputable def sharperTestFun (α : ι → ℝ) (c : ι → E3) (T : ℝ) (x : E3) : ℝ :=
  sharperHeight (min T (max (1 / 3) (cutPotential α c T x))) / sharperHeight T

section

variable {α : ι → ℝ} {c : ι → E3} {T : ℝ}

theorem sharperTestFun_nonneg (hT : 1 / 3 < T) (x : E3) : 0 ≤ sharperTestFun α c T x := by
  refine div_nonneg ?_ (sharperHeight_pos hT).le
  rw [← sharperHeight_third]
  exact sharperHeight_mono le_rfl (le_min hT.le (le_max_left _ _))

theorem sharperTestFun_le_one (hT : 1 / 3 < T) (x : E3) : sharperTestFun α c T x ≤ 1 := by
  refine (div_le_one (sharperHeight_pos hT)).2 (sharperHeight_mono ?_ (min_le_left _ _))
  exact le_min hT.le (le_max_left _ _)

theorem sharperTestFun_eq_zero (hT : 1 / 3 < T) {x : E3} (h : cutPotential α c T x ≤ 1 / 3) :
    sharperTestFun α c T x = 0 := by
  rw [sharperTestFun, max_eq_left h, min_eq_right hT.le, sharperHeight_third, zero_div]

theorem sharperTestFun_eq_one (hT : 1 / 3 < T) {x : E3} (h : T ≤ cutPotential α c T x) :
    sharperTestFun α c T x = 1 := by
  rw [sharperTestFun, min_eq_left (h.trans (le_max_right _ _)),
    div_self (sharperHeight_pos hT).ne']

theorem sharperTestFun_lipschitz (hα : ∀ i, 0 < α i) (hT : 1 / 3 < T) :
    ∃ K, LipschitzWith K (sharperTestFun α c T) := by
  obtain ⟨K, hK⟩ := cutPotential_lipschitz (c := c) hα (by linarith : 0 < T)
  have hp := sharperHeight_pos hT
  refine ⟨_, LipschitzWith.of_dist_le' (K := K / sharperHeight T) fun x y => ?_⟩
  have h0 : ∀ z, 1 / 3 ≤ min T (max (1 / 3) (cutPotential α c T z)) := fun z =>
    le_min hT.le (le_max_left _ _)
  have h1 := ((hK.const_max (1 / 3)).const_min T).dist_le_mul x y
  rw [Real.dist_eq] at h1
  rw [Real.dist_eq, sharperTestFun, sharperTestFun, ← sub_div, abs_div, abs_of_pos hp,
    div_mul_eq_mul_div]
  gcongr
  exact (abs_sharperHeight_sub_le (h0 x) (h0 y)).trans h1

theorem sharperTestFun_hasCompactSupport (hα : ∀ i, 0 < α i) (hT : 1 / 3 < T)
    (hS : 0 < ∑ k, α k) : HasCompactSupport (sharperTestFun α c T) := by
  refine HasCompactSupport.intro
    (isCompact_iUnion fun i => isCompact_closedBall (c i) (3 * ∑ k, α k)) fun x hx => ?_
  refine sharperTestFun_eq_zero hT ?_
  simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm] at hx
  calc cutPotential α c T x ≤ ∑ i, α i / (3 * ∑ k, α k) := by
        refine sum_le_sum fun i _ => ?_
        have := (hα i).le
        gcongr
        exact (hx i).le.trans (le_max_left _ _)
    _ = 1 / 3 := by
        rw [← sum_div]
        field_simp

theorem sharperTestFun_eventually_eq_one (hα : ∀ i, 0 < α i) (hT : 1 / 3 < T) (i : ι) :
    ∀ᶠ x in 𝓝 (c i), sharperTestFun α c T x = 1 := by
  have hT0 : 0 < T := by linarith
  have hr : 0 < α i / T := div_pos (hα i) hT0
  filter_upwards [ball_mem_nhds (c i) hr] with x hx
  rw [mem_ball, dist_eq_norm] at hx
  refine sharperTestFun_eq_one hT ?_
  have h1 : α i / max ‖x - c i‖ (α i / T) = T := by
    rw [max_eq_right hx.le]
    have := (hα i).ne'
    field_simp
  have h2 := single_le_sum (f := fun j => α j / max ‖x - c j‖ (α j / T))
    (fun j _ => div_nonneg (hα j).le ((norm_nonneg _).trans (le_max_left _ _)))
    (mem_univ i)
  simp only [h1] at h2
  exact h2

/-- The pointwise estimate: the weight `ψ⁴` cancels. -/
theorem sharper_weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 3 < T) (hS : 0 < ∑ k, α k)
    (x : E3) : brillLindquist α c x ^ 4 * ‖fderiv ℝ (sharperTestFun α c T) x‖
      ≤ 1 / sharperHeight T * ∑ i, α i * sharperKernel (∑ k, α k) ‖x - c i‖ := by
  have hT0 : 0 < T := by linarith
  have hp := sharperHeight_pos hT
  have hR : 0 ≤ 1 / sharperHeight T * ∑ i, α i * sharperKernel (∑ k, α k) ‖x - c i‖ :=
    mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (hα i).le (sharperKernel_nonneg _ _))
  rcases le_or_gt (cutPotential α c T x) (1 / 3) with h | h
  · have hmin : IsLocalMin (sharperTestFun α c T) x := Eventually.of_forall fun y => by
      rw [sharperTestFun_eq_zero hT h]
      exact sharperTestFun_nonneg hT y
    rw [hmin.fderiv_eq_zero, norm_zero, mul_zero]
    exact hR
  rcases le_or_gt T (cutPotential α c T x) with h' | h'
  · have hmax : IsLocalMax (sharperTestFun α c T) x := Eventually.of_forall fun y => by
      rw [sharperTestFun_eq_one hT h']
      exact sharperTestFun_le_one hT y
    rw [hmax.fderiv_eq_zero, norm_zero, mul_zero]
    exact hR
  have hfar : ∀ i, α i / T < ‖x - c i‖ := by
    intro i
    by_contra! hle
    refine absurd h' (not_lt.2 ?_)
    have h2 := single_le_sum (f := fun j => α j / max ‖x - c j‖ (α j / T))
      (fun j _ => div_nonneg (hα j).le ((norm_nonneg _).trans (le_max_left _ _)))
      (mem_univ i)
    have h1 : α i / max ‖x - c i‖ (α i / T) = T := by
      rw [max_eq_right hle]
      have := (hα i).ne'
      field_simp
    simp only [h1] at h2
    exact h2
  have hne : ∀ i, x - c i ≠ 0 := fun i =>
    norm_pos_iff.1 ((div_pos (hα i) hT0).trans (hfar i))
  set u : E3 → ℝ := fun y => ∑ i, α i / ‖y - c i‖ with hu
  have hcut : ∀ᶠ y in 𝓝 x, cutPotential α c T y = u y := by
    have : ∀ᶠ y in 𝓝 x, ∀ i, α i / T < ‖y - c i‖ := eventually_all.2 fun i =>
      (Continuous.tendsto (f := fun y : E3 => ‖y - c i‖) (by fun_prop) x).eventually_const_lt
        (hfar i)
    filter_upwards [this] with y hy
    exact sum_congr rfl fun i _ => by rw [max_eq_left (hy i).le]
  have hux : cutPotential α c T x = u x := hcut.self_of_nhds
  obtain ⟨L, hL, hLn⟩ := exists_hasFDerivAt_potential hα hne
  have hL' : HasFDerivAt u L x := hL
  rw [hux] at h h'
  have h1u : 0 < 1 + u x := by linarith
  have heq : sharperTestFun α c T =ᶠ[𝓝 x] fun y => sharperHeight (u y) / sharperHeight T := by
    filter_upwards [hcut, hL'.continuousAt.eventually_const_lt h,
      hL'.continuousAt.eventually_lt_const h'] with y h1 h2 h3
    rw [sharperTestFun, h1, max_eq_right h2.le, min_eq_right h3.le]
  have hd := (hasDerivAt_sharperHeight (u := u x) (by linarith)).div_const (sharperHeight T)
  have hf := (hd.comp_hasFDerivAt x hL').congr_of_eventuallyEq heq
  have hψ : brillLindquist α c x = 1 + u x := rfl
  have hw := sharperSlope_weight_nonneg h.le
  have hs := sharperSlope_nonneg h.le
  rw [hf.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hψ]
  calc (1 + u x) ^ 4 * (sharperSlope (u x) / sharperHeight T * ‖L‖)
      = 1 / sharperHeight T * ((1 - 1 / (9 * u x ^ 2)) * ‖L‖) := by
        rw [sharperSlope]
        field_simp
    _ ≤ 1 / sharperHeight T * ∑ i, α i * sharperKernel (∑ k, α k) ‖x - c i‖ := by
        gcongr
        exact (mul_le_mul_of_nonneg_left hLn hw).trans
          (weight_mul_sum_div_sq_le hα hS ((by norm_num : (0 : ℝ) < 1 / 3).trans h))

theorem sharper_lintegral_weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 3 < T)
    (hS : 0 < ∑ k, α k) :
    ∫⁻ x, ENNReal.ofReal (brillLindquist α c x ^ 4 * ‖fderiv ℝ (sharperTestFun α c T) x‖)
      ≤ ENNReal.ofReal (8 * π * (∑ k, α k) ^ 2 / sharperHeight T) := by
  have hp := sharperHeight_pos hT
  have hint : Integrable fun x : E3 =>
      1 / sharperHeight T * ∑ i, α i * sharperKernel (∑ k, α k) ‖x - c i‖ :=
    (integrable_finsetSum _ fun i _ => (integrable_sharperKernel hS (c i)).const_mul _).const_mul _
  have hval : ∫ x : E3, 1 / sharperHeight T * ∑ i, α i * sharperKernel (∑ k, α k) ‖x - c i‖
      = 8 * π * (∑ k, α k) ^ 2 / sharperHeight T := by
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ => (integrable_sharperKernel hS (c i)).const_mul _]
    simp only [integral_const_mul, integral_sharperKernel hS]
    rw [← sum_mul]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x =>
    mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (hα i).le (sharperKernel_nonneg _ _)))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sharper_weighted_gradient_le hα hT hS x)

end

/-! ### The theorem -/

/-- Area form, with `S = ∑ α = M / 2`: the least enclosing area is at most
`1152 π S² / (128 log 2 - 75) = (18 / (128 log 2 - 75)) · 16π M²`. -/
theorem sharper_area_le_of_isCoareaFloor [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {A : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A) :
    A ≤ 1152 * π * (∑ k, α k) ^ 2 / (128 * log 2 - 75) := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  have h1 : ∀ T : ℝ, 1 / 3 < T → A * sharperHeight T ≤ 8 * π * (∑ k, α k) ^ 2 := by
    intro T hT
    have hp := sharperHeight_pos hT
    have h := (hA (sharperTestFun α c T) (sharperTestFun_lipschitz hα hT)
      (sharperTestFun_hasCompactSupport hα hT hS) (sharperTestFun_eventually_eq_one hα hT)).trans
      (sharper_lintegral_weighted_gradient_le hα hT hS)
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hp] at h
  have h2 := le_of_tendsto (tendsto_sharperHeight.const_mul A)
    ((eventually_gt_atTop (1 / 3)).mono h1)
  have h3 : 0 < 128 * log 2 - 75 := by linarith [log_two_gt_d9]
  rw [sharperTotal] at h2
  rw [le_div_iff₀ h3]
  linarith

/-- **Penrose inequality with a non-sharp constant for any number of black holes at any
distance.** For Brill–Lindquist data with arbitrary punctures and arbitrary positive masses,
`√(A / 16π) ≤ √(18 / (128 log 2 - 75)) M`. The constant is not sharp: this is weaker than
Bray's theorem. The least enclosing area satisfies `hA` by `isCoareaFloor_area`. -/
theorem brillLindquist_penrose_any_distance_sharper [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {A M : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(18 / (128 * Real.log 2 - 75)) * M := by
  have : (Bornology.cobounded E3).NeBot := inferInstance
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  have h3 : 0 < 128 * log 2 - 75 := by linarith [log_two_gt_d9]
  rw [hM', penroseMass_le_iff (by positivity), mul_pow, sq_sqrt (by positivity)]
  refine (sharper_area_le_of_isCoareaFloor hα hA).trans_eq ?_
  ring

/-- The constant is below `1.1453`. -/
theorem sharper_constant_lt : √(18 / (128 * Real.log 2 - 75)) < 1.1453 := by
  have h := log_two_gt_d9
  rw [sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]
  norm_num at h ⊢
  linarith

end Penrose

end
