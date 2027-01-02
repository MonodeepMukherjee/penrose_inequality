/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrillLindquist
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Many black holes at any distance

For Brill–Lindquist data with any number of punctures, any masses and **no condition on the
distances**, we prove `√(A / 16π) ≤ √(243 / 128) M`, where `√(243 / 128) < 1.378`.
The constant is not sharp; `PenroseInequality.SharperConstant` improves it to `1.1453`. The sharp
constant `1` is in `brillLindquist_penrose_closer`, which needs separated punctures; at all
distances it is a case of Bray's theorem, not proved here.

The area `A` enters through test functions. If `f` is Lipschitz with compact support and
`f = 1` near every puncture, each level set `{f = s}`, `0 < s < 1`, encloses the punctures, so
the coarea formula gives `A ≤ ∫ ψ⁴ |∇f|` for the least enclosing area `A`. Here it is
the hypothesis `IsCoareaFloor`, proved in `PenroseInequality.Sandwich` (`isCoareaFloor_area`).
We take `f = F (ψ - 1)`, constant where `ψ ≤ 3 / 2`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι]

/-- `A ≤ ∫ ψ⁴ |∇f|` for every Lipschitz `f` with compact support that is `1` near every
puncture. By the coarea formula the least area enclosing the punctures has this property; see
`isCoareaFloor_area` in `PenroseInequality.Sandwich`. -/
def IsCoareaFloor (ψ : E3 → ℝ) (c : ι → E3) (A : ℝ) : Prop :=
  ∀ f : E3 → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
    (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
    ENNReal.ofReal A ≤ ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)

/-! ### The radial kernel -/

/-- The kernel that dominates `1 / r²` where the potential is at least `1 / 2`. -/
noncomputable def kernel (S r : ℝ) : ℝ := max 0 (1 / r ^ 2 + 2 / (3 * S) / r - 1 / (3 * S ^ 2))

theorem kernel_nonneg (S r : ℝ) : 0 ≤ kernel S r := le_max_left _ _

theorem sq_mul_kernel {S r : ℝ} (hS : 0 < S) (hr : 0 < r) :
    r ^ 2 * kernel S r =
      (Ioc 0 (3 * S)).indicator (fun y => 1 + 2 / (3 * S) * y - 1 / (3 * S ^ 2) * y ^ 2) r := by
  have h : 1 / r ^ 2 + 2 / (3 * S) / r - 1 / (3 * S ^ 2)
      = (3 * S - r) * (S + r) / (3 * S ^ 2 * r ^ 2) := by
    field_simp
    ring
  by_cases hrS : r ≤ 3 * S
  · rw [indicator_of_mem (show r ∈ Ioc 0 (3 * S) from ⟨hr, hrS⟩), kernel, max_eq_right]
    · field_simp
    · rw [h]
      have : 0 ≤ 3 * S - r := by linarith
      positivity
  · rw [indicator_of_notMem (fun h' : r ∈ Ioc 0 (3 * S) => hrS h'.2), kernel, max_eq_left,
      mul_zero]
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)

theorem integrableOn_sq_mul_kernel {S : ℝ} (hS : 0 < S) :
    IntegrableOn (fun r => r ^ 2 * kernel S r) (Ioi 0) := by
  rw [integrableOn_congr_fun (fun r hr => sq_mul_kernel hS hr) measurableSet_Ioi]
  refine Integrable.integrableOn ?_
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self

theorem integral_sq_mul_kernel {S : ℝ} (hS : 0 < S) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * kernel S r = 3 * S := by
  have hsub : Set.Ioi 0 ∩ Set.Ioc 0 (3 * S) = Set.Ioc 0 (3 * S) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    tauto
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => sq_mul_kernel hS hr),
    setIntegral_indicator measurableSet_Ioc,
    hsub,
    ← intervalIntegral.integral_of_le (by positivity)]
  have hd : ∀ x ∈ uIcc 0 (3 * S), HasDerivAt
      (fun y => y + 1 / (3 * S) * y ^ 2 - 1 / (9 * S ^ 2) * y ^ 3)
      (1 + 2 / (3 * S) * x - 1 / (3 * S ^ 2) * x ^ 2) x := by
    intro x _
    refine (((hasDerivAt_id' x).add ((hasDerivAt_pow 2 x).const_mul _)).sub
      ((hasDerivAt_pow 3 x).const_mul _)).congr_deriv ?_
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

theorem integrable_kernel {S : ℝ} (hS : 0 < S) (c : E3) :
    Integrable (fun x : E3 => kernel S ‖x - c‖) := by
  have h : Integrable (fun x : E3 => kernel S ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := kernel S)]
    simpa using integrableOn_sq_mul_kernel hS
  exact h.comp_sub_right c

theorem integral_kernel {S : ℝ} (hS : 0 < S) (c : E3) :
    ∫ x : E3, kernel S ‖x - c‖ = 12 * π * S := by
  have h1 := sphere_measure_univ
  rw [Measure.toSphere_real_apply_univ] at h1
  rw [integral_sub_right_eq_self (fun x : E3 => kernel S ‖x‖) c,
    integral_fun_norm_addHaar (volume : Measure E3) (kernel S), nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, h1]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Nat.add_one_sub_one]
  rw [integral_sq_mul_kernel hS]
  ring

/-- Where the potential is at least `1 / 2`, the bound `∑ α / r²` for its gradient is at most
`∑ α kernel`. -/
theorem sum_div_sq_le {α r : ι → ℝ} (hα : ∀ i, 0 < α i) (hS : 0 < ∑ k, α k)
    (hu : 1 / 2 ≤ ∑ i, α i / r i) :
    ∑ i, α i / r i ^ 2 ≤ ∑ i, α i * kernel (∑ k, α k) (r i) := by
  set S := ∑ k, α k with hSdef
  have h1 : ∑ i, α i * (1 / r i ^ 2 + 2 / (3 * S) / r i - 1 / (3 * S ^ 2))
      ≤ ∑ i, α i * kernel S (r i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hα i).le
  have h2 : ∑ i, α i * (1 / r i ^ 2 + 2 / (3 * S) / r i - 1 / (3 * S ^ 2))
      = ∑ i, α i / r i ^ 2 + 2 / (3 * S) * ∑ i, α i / r i - S * (1 / (3 * S ^ 2)) := by
    have h0 : S * (1 / (3 * S ^ 2)) = ∑ i, α i * (1 / (3 * S ^ 2)) := by
      rw [← sum_mul]
    rw [h0, mul_sum univ _ (2 / (3 * S)), ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h3 : S * (1 / (3 * S ^ 2)) = 2 / (3 * S) * (1 / 2) := by field_simp
  have h4 : 2 / (3 * S) * (1 / 2) ≤ 2 / (3 * S) * ∑ i, α i / r i := by gcongr
  linarith

/-! ### The test function -/

/-- The potential `ψ - 1`, with each term cut off at height `T`. -/
noncomputable def cutPotential (α : ι → ℝ) (c : ι → E3) (T : ℝ) (x : E3) : ℝ :=
  ∑ i, α i / max ‖x - c i‖ (α i / T)

/-- `8 / 27 - (1 + T)⁻³`, which normalizes the test function. -/
noncomputable def height (T : ℝ) : ℝ := 8 / 27 - ((1 + T)⁻¹) ^ 3

/-- The test function: `0` where the potential is at most `1 / 2`, `1` where it is at least
`T`, and with gradient proportional to `ψ⁻⁴ ∇ψ` in between. -/
noncomputable def testFun (α : ι → ℝ) (c : ι → E3) (T : ℝ) (x : E3) : ℝ :=
  height (min T (max (1 / 2) (cutPotential α c T x))) / height T

theorem height_pos {T : ℝ} (hT : 1 / 2 < T) : 0 < height T := by
  have h : (1 + T)⁻¹ < 2 / 3 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 < (1 + T)⁻¹ := by
    have : 0 < 1 + T := by linarith
    positivity
  have := pow_lt_pow_left₀ h h0.le three_ne_zero
  rw [height]
  linarith

theorem height_half : height (1 / 2) = 0 := by norm_num [height]

theorem height_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : height s ≤ height t := by
  have h : (1 + t)⁻¹ ≤ (1 + s)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h0 : 0 ≤ (1 + t)⁻¹ := inv_nonneg.2 (by linarith)
  have := pow_le_pow_left₀ h0 h 3
  rw [height, height]
  linarith

theorem abs_height_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |height s - height t| ≤ 3 * |s - t| := by
  have hs1 : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ht1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs0 : 0 < (1 + s)⁻¹ := inv_pos.2 (by linarith)
  have ht0 : 0 < (1 + t)⁻¹ := inv_pos.2 (by linarith)
  have hsn : 1 + s ≠ 0 := by linarith
  have htn : 1 + t ≠ 0 := by linarith
  have h : height s - height t = (s - t) * ((1 + s)⁻¹ * (1 + t)⁻¹
      * ((1 + s)⁻¹ ^ 2 + (1 + s)⁻¹ * (1 + t)⁻¹ + (1 + t)⁻¹ ^ 2)) := by
    rw [height, height]
    field_simp
    ring
  have h1 : (1 + s)⁻¹ * (1 + t)⁻¹ ≤ 1 := by
    simpa using mul_le_mul hs1 ht1 ht0.le zero_le_one
  have h2 : (1 + s)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
  have h3 : (1 + t)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have h4 : (1 + s)⁻¹ * (1 + t)⁻¹
      * ((1 + s)⁻¹ ^ 2 + (1 + s)⁻¹ * (1 + t)⁻¹ + (1 + t)⁻¹ ^ 2) ≤ 1 * 3 :=
    mul_le_mul h1 (by linarith) (by positivity) zero_le_one
  rw [h, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (1 + s)⁻¹ * (1 + t)⁻¹ * ((1 + s)⁻¹ ^ 2 + (1 + s)⁻¹ * (1 + t)⁻¹ + (1 + t)⁻¹ ^ 2)),
    mul_comm 3]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

section

variable {α : ι → ℝ} {c : ι → E3} {T : ℝ}

theorem testFun_nonneg (hT : 1 / 2 < T) (x : E3) : 0 ≤ testFun α c T x := by
  refine div_nonneg ?_ (height_pos hT).le
  rw [← height_half]
  exact height_mono (by norm_num) (le_min hT.le (le_max_left _ _))

theorem testFun_le_one (hT : 1 / 2 < T) (x : E3) : testFun α c T x ≤ 1 := by
  refine (div_le_one (height_pos hT)).2 (height_mono ?_ (min_le_left _ _))
  exact le_min (by linarith) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _))

theorem testFun_eq_zero (hT : 1 / 2 < T) {x : E3} (h : cutPotential α c T x ≤ 1 / 2) :
    testFun α c T x = 0 := by
  rw [testFun, max_eq_left h, min_eq_right hT.le, height_half, zero_div]

theorem testFun_eq_one (hT : 1 / 2 < T) {x : E3} (h : T ≤ cutPotential α c T x) :
    testFun α c T x = 1 := by
  rw [testFun, min_eq_left (h.trans (le_max_right _ _)), div_self (height_pos hT).ne']

theorem cutPotential_lipschitz (hα : ∀ i, 0 < α i) (hT : 0 < T) :
    ∃ K, LipschitzWith K (cutPotential α c T) := by
  refine ⟨_, LipschitzWith.of_dist_le' (K := ∑ i, T ^ 2 / α i) fun x y => ?_⟩
  rw [Real.dist_eq, cutPotential, cutPotential, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi := hα i
  have hm : 0 < α i / T := by positivity
  set a := max ‖x - c i‖ (α i / T) with ha
  set b := max ‖y - c i‖ (α i / T) with hb
  have ha1 : α i / T ≤ a := le_max_right _ _
  have hb1 : α i / T ≤ b := le_max_right _ _
  have ha0 : 0 < a := hm.trans_le ha1
  have hb0 : 0 < b := hm.trans_le hb1
  have hab : |b - a| ≤ dist x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, dist_comm, dist_eq_norm]
  have h1 : α i / a - α i / b = α i / (a * b) * (b - a) := by field_simp
  have h2 : α i / (a * b) ≤ T ^ 2 / α i := by
    calc α i / (a * b) ≤ α i / (α i / T * (α i / T)) := by gcongr
      _ = T ^ 2 / α i := by field_simp
  rw [h1, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul h2 hab (abs_nonneg _) (by positivity)

theorem testFun_lipschitz (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) :
    ∃ K, LipschitzWith K (testFun α c T) := by
  obtain ⟨K, hK⟩ := cutPotential_lipschitz (c := c) hα (by linarith : 0 < T)
  have hp := height_pos hT
  refine ⟨_, LipschitzWith.of_dist_le' (K := 3 * K / height T) fun x y => ?_⟩
  have h0 : ∀ z, 0 ≤ min T (max (1 / 2) (cutPotential α c T z)) := fun z =>
    le_min (by linarith) ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_left _ _))
  have h1 := ((hK.const_max (1 / 2)).const_min T).dist_le_mul x y
  rw [Real.dist_eq] at h1
  rw [Real.dist_eq, testFun, testFun, ← sub_div, abs_div, abs_of_pos hp, div_mul_eq_mul_div]
  gcongr
  refine (abs_height_sub_le (h0 x) (h0 y)).trans ?_
  rw [mul_assoc]
  gcongr

theorem testFun_hasCompactSupport (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T)
    (hS : 0 < ∑ k, α k) : HasCompactSupport (testFun α c T) := by
  refine HasCompactSupport.intro
    (isCompact_iUnion fun i => isCompact_closedBall (c i) (2 * ∑ k, α k)) fun x hx => ?_
  refine testFun_eq_zero hT ?_
  simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm] at hx
  calc cutPotential α c T x ≤ ∑ i, α i / (2 * ∑ k, α k) := by
        refine sum_le_sum fun i _ => ?_
        have := (hα i).le
        gcongr
        exact (hx i).le.trans (le_max_left _ _)
    _ = 1 / 2 := by
        rw [← sum_div]
        field_simp

theorem testFun_eventually_eq_one (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) (i : ι) :
    ∀ᶠ x in 𝓝 (c i), testFun α c T x = 1 := by
  have hT0 : 0 < T := by linarith
  have hr : 0 < α i / T := div_pos (hα i) hT0
  filter_upwards [ball_mem_nhds (c i) hr] with x hx
  rw [mem_ball, dist_eq_norm] at hx
  refine testFun_eq_one hT ?_
  have h1 : α i / max ‖x - c i‖ (α i / T) = T := by
    rw [max_eq_right hx.le]
    have := (hα i).ne'
    field_simp
  have h2 := single_le_sum (f := fun j => α j / max ‖x - c j‖ (α j / T))
    (fun j _ => div_nonneg (hα j).le ((norm_nonneg _).trans (le_max_left _ _)))
    (mem_univ i)
  simp only [h1] at h2
  exact h2

/-- Gradient of the potential, away from the punctures. -/
theorem exists_hasFDerivAt_potential (hα : ∀ i, 0 < α i) {x : E3} (hx : ∀ i, x - c i ≠ 0) :
    ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => ∑ i, α i / ‖y - c i‖) L x ∧
      ‖L‖ ≤ ∑ i, α i / ‖x - c i‖ ^ 2 := by
  have h : ∀ i, ∃ L : E3 →L[ℝ] ℝ, HasFDerivAt (fun y => α i / ‖y - c i‖) L x ∧
      ‖L‖ ≤ α i / ‖x - c i‖ ^ 2 := by
    intro i
    have h0 : ‖x - c i‖ ≠ 0 := norm_ne_zero_iff.2 (hx i)
    have h1 : DifferentiableAt ℝ (fun y => ‖y - c i‖) x :=
      (differentiableAt_id.sub_const (c i)).norm ℝ (hx i)
    have h2 : ‖fderiv ℝ (fun y => ‖y - c i‖) x‖ ≤ 1 := by
      have hl : LipschitzWith 1 (fun y : E3 => ‖y - c i‖) :=
        LipschitzWith.of_dist_le_mul fun y z => by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          exact (abs_norm_sub_norm_le _ _).trans (by rw [sub_sub_sub_cancel_right])
      simpa using norm_fderiv_le_of_lipschitz ℝ hl (x₀ := x)
    have h3 := ((hasDerivAt_inv h0).const_mul (α i)).comp_hasFDerivAt x h1.hasFDerivAt
    refine ⟨_, h3, ?_⟩
    have h4 := (hα i).le
    rw [norm_smul, Real.norm_eq_abs, mul_neg, abs_neg, abs_of_nonneg (by positivity),
      div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) h2
  choose L hL hLn using h
  exact ⟨∑ i, L i, HasFDerivAt.fun_sum fun i _ => hL i,
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hLn i)⟩

/-- The pointwise estimate: the weight `ψ⁴` cancels. -/
theorem weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) (hS : 0 < ∑ k, α k)
    (x : E3) : brillLindquist α c x ^ 4 * ‖fderiv ℝ (testFun α c T) x‖
      ≤ 3 / height T * ∑ i, α i * kernel (∑ k, α k) ‖x - c i‖ := by
  have hT0 : 0 < T := by linarith
  have hp := height_pos hT
  have hR : 0 ≤ 3 / height T * ∑ i, α i * kernel (∑ k, α k) ‖x - c i‖ :=
    mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (hα i).le (kernel_nonneg _ _))
  rcases le_or_gt (cutPotential α c T x) (1 / 2) with h | h
  · have hmin : IsLocalMin (testFun α c T) x := Eventually.of_forall fun y => by
      rw [testFun_eq_zero hT h]
      exact testFun_nonneg hT y
    rw [hmin.fderiv_eq_zero, norm_zero, mul_zero]
    exact hR
  rcases le_or_gt T (cutPotential α c T x) with h' | h'
  · have hmax : IsLocalMax (testFun α c T) x := Eventually.of_forall fun y => by
      rw [testFun_eq_one hT h']
      exact testFun_le_one hT y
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
  have heq : testFun α c T =ᶠ[𝓝 x] fun y => height (u y) / height T := by
    filter_upwards [hcut, hL'.continuousAt.eventually_const_lt h,
      hL'.continuousAt.eventually_lt_const h'] with y h1 h2 h3
    rw [testFun, h1, max_eq_right h2.le, min_eq_right h3.le]
  have hd : HasDerivAt (fun s => height s / height T) (3 / (1 + u x) ^ 4 / height T) (u x) := by
    have h1 := ((((hasDerivAt_id' (u x)).const_add 1).fun_inv h1u.ne').fun_pow 3).const_sub
      (8 / 27)
    refine (h1.div_const (height T)).congr_deriv ?_
    push_cast
    field_simp
  have hf := (hd.comp_hasFDerivAt x hL').congr_of_eventuallyEq heq
  have hψ : brillLindquist α c x = 1 + u x := rfl
  rw [hf.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hψ]
  calc (1 + u x) ^ 4 * (3 / (1 + u x) ^ 4 / height T * ‖L‖) = 3 / height T * ‖L‖ := by
        field_simp
    _ ≤ 3 / height T * ∑ i, α i * kernel (∑ k, α k) ‖x - c i‖ := by
        gcongr
        exact hLn.trans (sum_div_sq_le hα hS h.le)

theorem lintegral_weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T)
    (hS : 0 < ∑ k, α k) :
    ∫⁻ x, ENNReal.ofReal (brillLindquist α c x ^ 4 * ‖fderiv ℝ (testFun α c T) x‖)
      ≤ ENNReal.ofReal (36 * π * (∑ k, α k) ^ 2 / height T) := by
  have hp := height_pos hT
  have hint : Integrable fun x : E3 =>
      3 / height T * ∑ i, α i * kernel (∑ k, α k) ‖x - c i‖ :=
    (integrable_finsetSum _ fun i _ => (integrable_kernel hS (c i)).const_mul _).const_mul _
  have hval : ∫ x : E3, 3 / height T * ∑ i, α i * kernel (∑ k, α k) ‖x - c i‖
      = 36 * π * (∑ k, α k) ^ 2 / height T := by
    rw [integral_const_mul,
      integral_finsetSum _ fun i _ => (integrable_kernel hS (c i)).const_mul _]
    simp only [integral_const_mul, integral_kernel hS]
    rw [← sum_mul]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x =>
    mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (hα i).le (kernel_nonneg _ _)))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (weighted_gradient_le hα hT hS x)

end

/-! ### The theorem -/

/-- Area form, with `S = ∑ α = M / 2`: the least enclosing area is at most
`(243 / 2) π S² = (243 / 128) · 16π M²`. -/
theorem area_le_of_isCoareaFloor [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {A : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A) :
    A ≤ 243 / 2 * π * (∑ k, α k) ^ 2 := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  have h1 : ∀ T : ℝ, 1 / 2 < T → A * height T ≤ 36 * π * (∑ k, α k) ^ 2 := by
    intro T hT
    have hp := height_pos hT
    have h := (hA (testFun α c T) (testFun_lipschitz hα hT)
      (testFun_hasCompactSupport hα hT hS) (testFun_eventually_eq_one hα hT)).trans
      (lintegral_weighted_gradient_le hα hT hS)
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ hp] at h
  have h2 : Tendsto (fun T : ℝ => A * height T) atTop (𝓝 (A * (8 / 27))) := by
    have h3 : Tendsto (fun T : ℝ => ((1 + T)⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ)
        tendsto_id)).pow 3
    simpa [height] using (h3.const_sub (8 / 27)).const_mul A
  have h4 := le_of_tendsto h2 ((eventually_gt_atTop (1 / 2)).mono h1)
  linarith

/-- **Penrose inequality with a non-sharp constant for any number of black holes at any
distance.** For Brill–Lindquist data with arbitrary punctures and arbitrary positive masses,
`√(A / 16π) ≤ √(243 / 128) M`. The least enclosing area satisfies `hA` by
`isCoareaFloor_area`. -/
theorem brillLindquist_penrose_any_distance [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {A M : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(243 / 128) * M := by
  have : (Bornology.cobounded E3).NeBot := inferInstance
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [hM', penroseMass_le_iff (by positivity), mul_pow, sq_sqrt (by norm_num)]
  linarith [area_le_of_isCoareaFloor hα hA]

/-- The constant is below `1.378`. -/
theorem sqrt_constant_lt : √(243 / 128) < 1.378 := by
  rw [sqrt_lt' (by norm_num)]
  norm_num

end Penrose

end
