/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CapacityLower

/-!
# A lower bound for the capacity that counts every black hole

For Brill–Lindquist data with positive masses,
`64 π ∑ᵢ ∑ⱼ αᵢ² αⱼ / (αᵢ + (27/16) |cᵢ - cⱼ|) ≤ enclosingCapacity`.

The terms `i = j` give `64 π ∑ αᵢ²`, the sum of the separate horizon areas. The others are
positive, and as the punctures merge the whole bound tends to `64 π (∑ αᵢ)² = 16 π M²`.

Each puncture gets a weight `βᵢ / |x - cᵢ|²`. The weights add up to at most `ψ⁴`, and for each
one the integral against `|∇f|` is at least `4 π βᵢ`, by integrating along rays.

This is about the capacity. That it bounds the least enclosing area is on paper only.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal

/-- The flux of an inverse-square weight: `4 π β ≤ ∫ β |x - c|⁻² |∇f|`. -/
theorem le_lintegral_inv_sq_mul_gradient {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hsupp : HasCompactSupport f) {c : E3} (hc : f c = 1) {β : ℝ} (hβ : 0 ≤ β) :
    ENNReal.ofReal (4 * π * β)
      ≤ ∫⁻ x, ENNReal.ofReal (β / ‖x - c‖ ^ 2 * ‖fderiv ℝ f x‖) := by
  have hF : Measurable fun x => ENNReal.ofReal (β / ‖x - c‖ ^ 2 * ‖fderiv ℝ f x‖) :=
    (Measurable.mul (by fun_prop) (measurable_fderiv ℝ f).norm).ennreal_ofReal
  have hsph : (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * π) := by
    rw [← sphere_measure_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [lintegral_polar c hF]
  calc ENNReal.ofReal (4 * π * β)
      = ∫⁻ _ω : sphere (0 : E3) 1, ENNReal.ofReal β ∂(volume : Measure E3).toSphere := by
        rw [lintegral_const, hsph, ← ENNReal.ofReal_mul hβ, mul_comm]
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ray_of_ae c (measurableSet_of_differentiableAt ℝ f)
          hf.ae_differentiableAt] with ω hω
        calc ENNReal.ofReal β
            ≤ ENNReal.ofReal β * ∫⁻ s in Set.Ioi (0 : ℝ),
                ENNReal.ofReal ‖fderiv ℝ f (c + s • (ω : E3))‖ :=
              le_mul_of_one_le_right' (one_le_lintegral_ray hf hsupp hc ω hω)
          _ = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal β *
                ENNReal.ofReal ‖fderiv ℝ f (c + s • (ω : E3))‖ :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ ≤ _ := by
              refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
              have hs : 0 < s := hs
              rw [← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul (sq_nonneg s),
                add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
                norm_of_nonneg hs.le]
              refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
              field_simp

/-- `256 u³ ≤ 27 (1 + u)⁴`, with equality at `u = 3`. -/
theorem cube_le_one_add_pow_four (u : ℝ) : 256 * u ^ 3 ≤ 27 * (1 + u) ^ 4 := by
  have h : 27 * (1 + u) ^ 4 - 256 * u ^ 3
      = (u - 3) ^ 2 * (27 * (u + 7 / 27) ^ 2 + 32 / 27) := by ring
  have : 0 ≤ (u - 3) ^ 2 * (27 * (u + 7 / 27) ^ 2 + 32 / 27) := by positivity
  linarith

/-- `16 u² max(1, 16 u / 27) ≤ (1 + u)⁴`. -/
theorem sixteen_sq_mul_max_le {u : ℝ} (hu : 0 ≤ u) :
    16 * (u ^ 2 * max 1 (16 / 27 * u)) ≤ (1 + u) ^ 4 := by
  rcases max_cases 1 (16 / 27 * u) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · calc 16 * (u ^ 2 * 1) = (4 * u) ^ 2 := by ring
      _ ≤ ((1 + u) ^ 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg (1 - u)]
      _ = _ := by ring
  · linarith [cube_le_one_add_pow_four u]

/-- One pair: `a² b / ((a + k d) r²) ≤ m (a / r) (b / t)` when `t ≤ r + d` and `a / r ≤ k m`. -/
theorem pair_weight_le {a b d r t m : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 < r)
    (ht : 0 < t) (htr : t ≤ r + d) (hm : 1 ≤ m) (hma : a / r ≤ 27 / 16 * m) :
    a ^ 2 * b / (a + 27 / 16 * d) / r ^ 2 ≤ m * (a / r * (b / t)) := by
  have h1 : a * t ≤ m * (a + 27 / 16 * d) * r := by
    rw [div_le_iff₀ hr] at hma
    nlinarith [mul_le_mul_of_nonneg_left htr ha.le, mul_le_mul_of_nonneg_right hma hd,
      mul_le_mul_of_nonneg_right hm (mul_pos ha hr).le]
  have h2 : m * (a / r * (b / t)) - a ^ 2 * b / (a + 27 / 16 * d) / r ^ 2
      = a * b * (m * (a + 27 / 16 * d) * r - a * t) / ((a + 27 / 16 * d) * r ^ 2 * t) := by
    have : a + 27 / 16 * d ≠ 0 := by positivity
    field_simp
  have h3 : 0 ≤ a * b * (m * (a + 27 / 16 * d) * r - a * t)
      / ((a + 27 / 16 * d) * r ^ 2 * t) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  linarith

variable {ι : Type*} [Fintype ι]

/-- The weight of puncture `i`, over `16`: `∑ⱼ αᵢ² αⱼ / (αᵢ + (27/16) |cᵢ - cⱼ|)`. -/
noncomputable def interactionWeight (α : ι → ℝ) (c : ι → E3) (i : ι) : ℝ :=
  ∑ j, α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j))

theorem interactionWeight_nonneg {α : ι → ℝ} (c : ι → E3) (hα : ∀ i, 0 < α i) (i : ι) :
    0 ≤ interactionWeight α c i :=
  sum_nonneg fun j _ => by
    have hi := hα i
    have hj := hα j
    positivity

/-- Each weight is at least the one for a single black hole. -/
theorem sq_le_interactionWeight {α : ι → ℝ} (c : ι → E3) (hα : ∀ i, 0 < α i) (i : ι) :
    α i ^ 2 ≤ interactionWeight α c i := by
  have h := single_le_sum (f := fun j => α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j)))
    (fun j _ => by
      have hi := hα i
      have hj := hα j
      positivity) (Finset.mem_univ i)
  simp only [dist_self, mul_zero, add_zero, mul_div_cancel_right₀ _ (hα i).ne'] at h
  exact h

/-- Away from the punctures, the weights add up to at most `ψ⁴`. -/
theorem sum_interactionWeight_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {x : E3}
    (hx : ∀ i, x ≠ c i) :
    ∑ i, 16 * interactionWeight α c i / ‖x - c i‖ ^ 2 ≤ brillLindquist α c x ^ 4 := by
  have hr : ∀ i, 0 < ‖x - c i‖ := fun i => norm_pos_iff.2 (sub_ne_zero.2 (hx i))
  set u := ∑ i, α i / ‖x - c i‖ with hu
  have hterm : ∀ i, 0 ≤ α i / ‖x - c i‖ := fun i => div_nonneg (hα i).le (hr i).le
  have hu0 : 0 ≤ u := sum_nonneg fun i _ => hterm i
  set m := max 1 (16 / 27 * u)
  have hpair : ∀ i j, α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j)) / ‖x - c i‖ ^ 2
      ≤ m * (α i / ‖x - c i‖ * (α j / ‖x - c j‖)) := fun i j => by
    refine pair_weight_le (hα i) (hα j) dist_nonneg (hr i) (hr j) ?_ (le_max_left _ _) ?_
    · simpa [dist_eq_norm] using dist_triangle x (c i) (c j)
    · have h1 : α i / ‖x - c i‖ ≤ u := single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      have h2 : 16 / 27 * u ≤ m := le_max_right _ _
      linarith
  calc ∑ i, 16 * interactionWeight α c i / ‖x - c i‖ ^ 2
      = 16 * ∑ i, ∑ j, α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j)) / ‖x - c i‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [interactionWeight, mul_div_assoc, sum_div]
    _ ≤ 16 * ∑ i, ∑ j, m * (α i / ‖x - c i‖ * (α j / ‖x - c j‖)) := by
        gcongr with i _ j _
        exact hpair i j
    _ = 16 * (u ^ 2 * m) := by
        simp_rw [← mul_sum]
        rw [← sum_mul, ← hu]
        ring
    _ ≤ (1 + u) ^ 4 := sixteen_sq_mul_max_le hu0

/-- **Lower bound for several black holes.** As the punctures merge it tends to
`64 π (∑ α)² = 16 π M²`. -/
theorem interaction_le_enclosingCapacity [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, interactionWeight α c i)
      ≤ enclosingCapacity (brillLindquist α c) c := by
  refine le_iInf fun f => le_iInf fun hlip => le_iInf fun hsupp => le_iInf fun hone => ?_
  obtain ⟨K, hK⟩ := hlip
  have hw := interactionWeight_nonneg c hα
  have hae : ∀ᵐ x : E3, ∀ i, x ≠ c i := ae_all_iff.2 fun i => Measure.ae_ne volume (c i)
  calc ENNReal.ofReal (64 * π * ∑ i, interactionWeight α c i)
      = ∑ i, ENNReal.ofReal (4 * π * (16 * interactionWeight α c i)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw i; positivity, mul_sum]
        congr 1
        exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, ∫⁻ x, ENNReal.ofReal
          (16 * interactionWeight α c i / ‖x - c i‖ ^ 2 * ‖fderiv ℝ f x‖) :=
        sum_le_sum fun i _ => le_lintegral_inv_sq_mul_gradient hK hsupp
          (hone i).self_of_nhds (mul_nonneg (by norm_num) (hw i))
    _ = ∫⁻ x, ∑ i, ENNReal.ofReal
          (16 * interactionWeight α c i / ‖x - c i‖ ^ 2 * ‖fderiv ℝ f x‖) := by
        refine (lintegral_finsetSum _ fun i _ => ?_).symm
        exact (Measurable.mul (by fun_prop) (measurable_fderiv ℝ f).norm).ennreal_ofReal
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hw i; positivity, ← sum_mul]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (sum_interactionWeight_le hα hx) (norm_nonneg _))

/-- The capacity is at least the sum of the separate horizon areas, at any distance. -/
theorem sum_le_enclosingCapacity [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2) ≤ enclosingCapacity (brillLindquist α c) c := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (interaction_le_enclosingCapacity hα)
  gcongr with i _
  exact sq_le_interactionWeight c hα i

/-- As all punctures move to one point, the lower bound tends to `64 π (∑ α)² = 16 π M²`. -/
theorem tendsto_interaction {κ : Type*} {l : Filter κ} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    {c : κ → ι → E3} {p : E3} (hc : ∀ i, Tendsto (fun n => c n i) l (𝓝 p)) :
    Tendsto (fun n => 64 * π * ∑ i, interactionWeight α (c n) i) l
      (𝓝 (64 * π * (∑ i, α i) ^ 2)) := by
  have h : ∀ i j, Tendsto (fun n => α i ^ 2 * α j / (α i + 27 / 16 * dist (c n i) (c n j))) l
      (𝓝 (α i * α j)) := fun i j => by
    have h1 := (((hc i).dist (hc j)).const_mul (27 / 16 : ℝ)).const_add (α i)
    rw [dist_self, mul_zero, add_zero] at h1
    have h2 := (tendsto_const_nhds (x := α i ^ 2 * α j)).div h1 (hα i).ne'
    convert h2 using 2
    have := (hα i).ne'
    field_simp
  have h3 := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => h i j).const_mul (64 * π)
  rw [sq, sum_mul_sum]
  exact h3

end Penrose

end
