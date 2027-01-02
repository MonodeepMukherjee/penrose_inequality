/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CapacitySum

/-!
# A lower bound that sees the distances

`sum_sq_le_enclosingCapacity` bounds the capacity below by `16π ∑ mᵢ²`, whatever the distances
`dᵢⱼ`. Here the bound is `64π ∑ bᵢ` with
`bᵢ = αᵢ² + ∑_{j ≠ i} 2 αᵢ² αⱼ / (αᵢ + αⱼ + dᵢⱼ)`. It tends to `16π M²` as all the distances
tend to `0`, and to `16π ∑ mᵢ²` as they tend to infinity. For two equal holes it is
`16π M² (M + d) / (M + 2d)`.

These are bounds from below for Brill–Lindquist data, the direction opposite to the Penrose
inequality.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

/-! ### The algebraic inequality -/

/-- One pair, with `a / s` and `b / t` the distances of a point from two punctures at mutual
distance `d`. -/
theorem pair_interaction_aux {a b d s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (hst : a * t ≤ b * s) (htri : b / t - a / s ≤ d) :
    (s ^ 2 * b + t ^ 2 * a) / (a + b + d) ≤ s * t * (1 + max 0 (|s - t| - 1)) := by
  have hW : b * s - a * t ≤ s * t * d := by
    have h := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ s * t)
    have e : s * t * (b / t - a / s) = b * s - a * t := by field_simp
    linarith
  rw [div_le_iff₀ (by positivity)]
  set W := b * s - a * t with hWdef
  have hW0 : 0 ≤ W := by linarith
  have h1 : s ^ 2 * b + t ^ 2 * a = s * t * (a + b) + (s - t) * W := by rw [hWdef]; ring
  have hm1 : |s - t| - 1 ≤ max 0 (|s - t| - 1) := le_max_right _ _
  have hm0 : 0 ≤ max 0 (|s - t| - 1) := le_max_left _ _
  set m := max 0 (|s - t| - 1)
  have h2 : (s - t) * W ≤ (1 + m) * W :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (s - t)]) hW0
  have h3 : (1 + m) * W ≤ (1 + m) * (s * t * d) := mul_le_mul_of_nonneg_left hW (by linarith)
  have h4 : 0 ≤ m * (s * t * (a + b)) := by positivity
  nlinarith

theorem pair_interaction {a b d s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (htri : |a / s - b / t| ≤ d) :
    (s ^ 2 * b + t ^ 2 * a) / (a + b + d) ≤ s * t * (1 + max 0 (|s - t| - 1)) := by
  rcases le_total (a * t) (b * s) with h | h
  · exact pair_interaction_aux ha hb hs ht hd h (by linarith [neg_abs_le (a / s - b / t)])
  · have := pair_interaction_aux hb ha ht hs hd h (by linarith [le_abs_self (a / s - b / t)])
    rw [abs_sub_comm t s, mul_comm t s, add_comm b a, add_comm (t ^ 2 * a)] at this
    exact this

variable {ι : Type*} [Fintype ι]

/-- `bᵢ`: the strength of the field at the `i`-th puncture. -/
noncomputable def interactionWeight (α : ι → ℝ) (c : ι → E3) (i : ι) : ℝ :=
  open Classical in
  α i ^ 2 + ∑ j ∈ univ.erase i, 2 * α i ^ 2 * α j / (α i + α j + dist (c i) (c j))

theorem interactionWeight_nonneg {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) (i : ι) :
    0 ≤ interactionWeight α c i := by
  have h : ∀ j, 0 ≤ 2 * α i ^ 2 * α j / (α i + α j + dist (c i) (c j)) := fun j => by
    have := hα i
    have := hα j
    positivity
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ => h j)

/-- `∑ bᵢ / rᵢ² ≤ ψ⁴ / 16`, in the variables `sᵢ = αᵢ / rᵢ`. -/
theorem sum_interaction_le {α : ι → ℝ} (hα : ∀ i, 0 < α i) {d : ι → ι → ℝ}
    (hd : ∀ i j, 0 ≤ d i j) (hsymm : ∀ i j, d i j = d j i) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (htri : ∀ i j, |α i / s i - α j / s j| ≤ d i j) :
    open Classical in
    16 * ∑ i, (s i ^ 2 + ∑ j ∈ univ.erase i, 2 * s i ^ 2 * α j / (α i + α j + d i j))
      ≤ (1 + ∑ i, s i) ^ 4 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image univ s univ_nonempty
  have hk : ∀ i, s i ≤ s k := fun i => hk i (Finset.mem_univ i)
  set u := ∑ i, s i with hu
  have hku : s k ≤ u := single_le_sum (fun i _ => (hs i).le) (Finset.mem_univ k)
  set μ := max 0 (s k - 1)
  have hμ0 : 0 ≤ μ := le_max_left _ _
  have hk0 := hs k
  have hQ : s k ^ 2 ≤ ∑ i, s i ^ 2 :=
    single_le_sum (f := fun i => s i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  -- symmetrize the double sum
  have hsw : ∑ i, ∑ j ∈ univ.erase i, 2 * s i ^ 2 * α j / (α i + α j + d i j)
      = ∑ i, ∑ j ∈ univ.erase i, 2 * s j ^ 2 * α i / (α i + α j + d i j) := by
    simp only [← filter_ne', sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · simp [h]
    · rw [ite_eq_left (Ne.symm h), ite_eq_left h, hsymm j i, add_comm (α j)]
  have hpair : ∀ i j, 2 * s i ^ 2 * α j / (α i + α j + d i j)
      + 2 * s j ^ 2 * α i / (α i + α j + d i j) ≤ 2 * (s i * s j * (1 + μ)) := by
    intro i j
    have h := pair_interaction (hα i) (hα j) (hs i) (hs j) (hd i j) (htri i j)
    have h1 : max 0 (|s i - s j| - 1) ≤ μ := by
      refine max_le_max le_rfl (sub_le_sub_right (abs_le.2 ⟨?_, ?_⟩) 1)
      · linarith [hk j, hs i]
      · linarith [hk i, hs j]
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_right h1 1)
      (mul_pos (hs i) (hs j)).le
    rw [← add_div]
    have h3 : (2 * s i ^ 2 * α j + 2 * s j ^ 2 * α i) / (α i + α j + d i j)
        = 2 * ((s i ^ 2 * α j + s j ^ 2 * α i) / (α i + α j + d i j)) := by ring
    rw [h3]
    linarith
  have hT : ∑ i, ∑ j ∈ univ.erase i, 2 * s i ^ 2 * α j / (α i + α j + d i j)
      ≤ (1 + μ) * ∑ i, ∑ j ∈ univ.erase i, s i * s j := by
    have h : 2 * ∑ i, ∑ j ∈ univ.erase i, 2 * s i ^ 2 * α j / (α i + α j + d i j)
        ≤ 2 * ((1 + μ) * ∑ i, ∑ j ∈ univ.erase i, s i * s j) := by
      rw [two_mul]
      nth_rw 2 [hsw]
      simp only [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hpair i j).trans_eq (by ring)
    linarith
  have hcross : ∑ i, ∑ j ∈ univ.erase i, s i * s j = u ^ 2 - ∑ i, s i ^ 2 := by
    have h : ∀ i, ∑ j ∈ univ.erase i, s i * s j = s i * u - s i ^ 2 := fun i => by
      have h := add_sum_erase univ s (Finset.mem_univ i)
      rw [← mul_sum, hu, ← h]
      ring
    simp only [h, sum_sub_distrib, ← sum_mul, ← hu]
    ring
  rw [hcross] at hT
  rw [sum_add_distrib]
  set Q := ∑ i, s i ^ 2
  have hu0 : 0 < u := hk0.trans_le hku
  have hE : 16 * (μ * (u ^ 2 - Q)) ≤ (1 + u) ^ 4 - 16 * u ^ 2 := by
    have hfac : (1 + u) ^ 4 - 16 * u ^ 2 = (u - 1) ^ 2 * (1 + 6 * u + u ^ 2) := by ring
    have hlow : 8 * u * (u - 1) ^ 2 ≤ (u - 1) ^ 2 * (1 + 6 * u + u ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg (u - 1)) (sq_nonneg (u - 1))]
    rw [hfac]
    refine le_trans ?_ hlow
    rcases le_total (s k) 1 with h1 | h1
    · have : μ = 0 := max_eq_left (by linarith)
      rw [this]
      have := mul_nonneg hu0.le (sq_nonneg (u - 1))
      linarith
    · have hμ : μ = s k - 1 := max_eq_right (by linarith)
      have h2 : μ * (u ^ 2 - Q) ≤ μ * ((u - s k) * (2 * u)) := by
        refine mul_le_mul_of_nonneg_left ?_ hμ0
        nlinarith [mul_nonneg (sub_nonneg.2 hku) (sub_nonneg.2 hku)]
      have h3 : 4 * (μ * (u - s k)) ≤ (u - 1) ^ 2 := by
        rw [hμ]
        nlinarith [sq_nonneg (u - 2 * s k + 1)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hu0.le]
  nlinarith

/-! ### The capacity -/

/-- **Any strengths `bᵢ` with `16 ∑ bᵢ / rᵢ² ≤ ψ⁴` give a lower bound** `64π ∑ bᵢ`. -/
theorem sum_le_enclosingCapacity {ψ : E3 → ℝ} {c : ι → E3} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ᵐ x, ∑ i, 16 * b i / ‖x - c i‖ ^ 2 ≤ ψ x ^ 4) :
    ENNReal.ofReal (64 * π * ∑ i, b i) ≤ enclosingCapacity ψ c := by
  refine le_iInf fun f => le_iInf fun ⟨K, hf⟩ => le_iInf fun hs => le_iInf fun h1 => ?_
  have hfm : Measurable fun x => ‖fderiv ℝ f x‖ := (measurable_fderiv ℝ f).norm
  have hm : ∀ i, Measurable fun x : E3 =>
      ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := fun i =>
    (hfm.div (by fun_prop)).ennreal_ofReal
  have hb16 : ∀ i, 0 ≤ 16 * b i := fun i => mul_nonneg (by norm_num) (hb i)
  calc ENNReal.ofReal (64 * π * ∑ i, b i)
      = ∑ i, ENNReal.ofReal (16 * b i) * ENNReal.ofReal (4 * π) := by
        rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hb i; positivity]
        refine sum_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_mul (hb16 i)]
        congr 1
        ring
    _ ≤ ∑ i, ENNReal.ofReal (16 * b i) *
          ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := by
        gcongr with i
        exact four_pi_le_lintegral_fderiv_div_sq hf hs (h1 i).self_of_nhds
    _ = ∫⁻ x, ∑ i, ENNReal.ofReal (16 * b i) *
          ENNReal.ofReal (‖fderiv ℝ f x‖ / ‖x - c i‖ ^ 2) := by
        rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
        exact sum_congr rfl fun i _ => (lintegral_const_mul _ (hm i)).symm
    _ ≤ _ := by
        refine lintegral_mono_ae (h.mono fun x hx => ?_)
        simp only [← ENNReal.ofReal_mul (hb16 _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hb16 i) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring

/-- The field with strengths `bᵢ` is bounded by `ψ⁴` away from the punctures. -/
theorem interactionWeight_field_le {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) {x : E3}
    (hx : ∀ i, x ≠ c i) :
    ∑ i, 16 * interactionWeight α c i / ‖x - c i‖ ^ 2 ≤ brillLindquist α c x ^ 4 := by
  classical
  have hr : ∀ i, 0 < ‖x - c i‖ := fun i => norm_pos_iff.2 (sub_ne_zero.2 (hx i))
  have h := sum_interaction_le hα (d := fun i j => dist (c i) (c j)) (fun _ _ => dist_nonneg)
    (fun _ _ => dist_comm _ _) (s := fun i => α i / ‖x - c i‖) (fun i => div_pos (hα i) (hr i))
    (fun i j => by
      rw [div_div_cancel₀ (hα i).ne', div_div_cancel₀ (hα j).ne', dist_comm]
      refine (abs_norm_sub_norm_le _ _).trans_eq ?_
      rw [dist_eq_norm, sub_sub_sub_cancel_left])
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := (hr i).ne'
  simp only [interactionWeight, mul_add, mul_sum, add_div, sum_div]
  congr 1
  · ring
  · refine sum_congr ?_ fun j _ => ?_
    · congr
    · rw [div_pow]
      ring

omit [Fintype ι] in
theorem ae_ne_punctures [Finite ι] (c : ι → E3) : ∀ᵐ x : E3, ∀ i, x ≠ c i :=
  eventually_countable_forall.2 fun i => Measure.ae_ne volume (c i)

/-- **Lower bound with interaction**, for any number of holes, any masses, any distances. -/
theorem interaction_le_enclosingCapacity {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    ENNReal.ofReal (64 * π * ∑ i, interactionWeight α c i)
      ≤ enclosingCapacity (brillLindquist α c) c :=
  sum_le_enclosingCapacity (interactionWeight_nonneg hα c)
    ((ae_ne_punctures c).mono fun _ hx => interactionWeight_field_le hα c hx)

/-- The bound for two equal holes of total mass `M = 4a`, in closed form. -/
theorem two_equal_interaction {a : ℝ} (ha : 0 < a) (c : Fin 2 → E3) :
    ENNReal.ofReal (64 * π * ∑ i, interactionWeight (fun _ => a) c i) =
      ENNReal.ofReal (16 * π * (4 * a) ^ 2 *
        ((4 * a + dist (c 0) (c 1)) / (4 * a + 2 * dist (c 0) (c 1)))) := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  congr 1
  rw [Fin.sum_univ_two, interactionWeight, interactionWeight]
  have h0 : ∀ f : Fin 2 → ℝ, (∑ j ∈ @Finset.erase _ (fun a b => Classical.propDecidable (a = b))
      univ 0, f j) = f 1 := fun f => by
    rw [← sum_singleton f 1, ← e0]
    congr!
  have h1 : ∀ f : Fin 2 → ℝ, (∑ j ∈ @Finset.erase _ (fun a b => Classical.propDecidable (a = b))
      univ 1, f j) = f 0 := fun f => by
    rw [← sum_singleton f 0, ← e1]
    congr!
  rw [h0, h1, dist_comm (c 1) (c 0)]
  have hd : 0 ≤ dist (c 0) (c 1) := dist_nonneg
  set d := dist (c 0) (c 1)
  have hd1 : a + a + d ≠ 0 := by positivity
  have hd2 : 4 * a + 2 * d ≠ 0 := by positivity
  field_simp
  ring

/-- **Two equal holes** of total mass `M = 4a` at distance `d`: the capacity is at least
`16π M² (M + d) / (M + 2d)`, which tends to `16π M²` as `d → 0`. -/
theorem two_equal_le_enclosingCapacity {a : ℝ} (ha : 0 < a) (c : Fin 2 → E3) :
    ENNReal.ofReal (16 * π * (4 * a) ^ 2 *
      ((4 * a + dist (c 0) (c 1)) / (4 * a + 2 * dist (c 0) (c 1))))
      ≤ enclosingCapacity (brillLindquist (fun _ => a) c) c := by
  rw [← two_equal_interaction ha c]
  exact interaction_le_enclosingCapacity (fun _ => ha) c

end Penrose.Area

end
