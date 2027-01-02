/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Coarea
public import PenroseInequality.LowerBound
public import PenroseInequality.InteractionBound
public import PenroseInequality.FarLimit
public import PenroseInequality.FluxConstant
public import PenroseInequality.DistanceConstant

/-!
# Both bounds for the least enclosing area

`leastEnclosingArea` is the infimum, over bounded sets `E` containing a neighbourhood of every
puncture, of the area of the boundary of `E` in the metric `ψ⁴ δ` (De Giorgi perimeter). For
Brill–Lindquist data with positive masses `mᵢ = 2αᵢ` and `M = ∑ mᵢ`, no hypothesis about an
area is left:

* `area_penrose_closer`: `√(A / 16π) ≤ M` if all distances are at least `M / √2`;
* `area_penrose_any_distance`: at any distance, with the constant `1.1453`;
* `area_penrose_flux`: at any distance, with the constant `1.0566`;
* `interaction_le_area`: a lower bound that depends on the distances, and contains
  `16π ∑ mᵢ² ≤ A`;
* `leastEnclosingArea_single`: for one puncture `A = 16π M²`;
* `tendsto_area_far`: `A → 16π ∑ mᵢ²` as all distances tend to infinity.

These data have `K = 0`, where Bray's theorem gives the sharp upper bound at any distance.
`A` is at most the area of the outermost horizon and may be smaller, so the upper bounds here do
not bound the horizon area; Bray's theorem does.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- The least enclosing area is finite, so taking `toReal` loses nothing. -/
theorem leastEnclosingArea_ne_top {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    leastEnclosingArea (brillLindquist α c) c ≠ ∞ :=
  ne_top_of_le_ne_top (enclosingCapacity_ne_top' hα) (leastEnclosingArea_le_capacity _ c)

/-- The mass of the least enclosing area is at most that of the capacity. -/
theorem penroseMass_area_le_capacity {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ penroseMass (enclosingCapacity (brillLindquist α c) c).toReal :=
  penroseMass_mono (ENNReal.toReal_mono (enclosingCapacity_ne_top' hα)
    (leastEnclosingArea_le_capacity _ c))

/-- **Penrose inequality for the least enclosing area, sharp constant:** any number of holes, any
positive masses, mutual distances at least `√2 ∑ α = M / √2`. -/
theorem area_penrose_closer {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_closer hα hsep)

/-- The bound at any distance, with a constant below `1.1453`. -/
theorem area_penrose_any_distance [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_any_distance hα)

/-- The bound at any distance, with a constant below `1.0566` (`flux_constant_lt`). -/
theorem area_penrose_flux [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ √(27 * √7 / 64) * (2 * ∑ i, α i) :=
  (penroseMass_area_le_capacity hα).trans (capacity_penrose_flux hα)

/-- The least enclosing area satisfies the hypothesis `hA` of the earlier theorems. -/
theorem isCoareaFloor_area {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    IsCoareaFloor (brillLindquist α c) c (leastEnclosingArea (brillLindquist α c) c).toReal :=
  fun f h1 h2 h3 => by
    rw [ENNReal.ofReal_toReal (leastEnclosingArea_ne_top hα)]
    exact (leastEnclosingArea_le_capacity _ c).trans
      (iInf_le_of_le f <| iInf_le_of_le h1 <| iInf_le_of_le h2 <| iInf_le _ h3)

/-- Between `M / 2` and `M / √2` the constant improves with the distance `D ∑ α = D M / 2`. -/
theorem area_le_nearConstant {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {D : ℝ}
    (hD1 : 1 ≤ D) (hD2 : D ≤ √2) (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) :
    (leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ nearConstant D * (16 * π * (2 * ∑ i, α i) ^ 2) :=
  brillLindquist_area_le_nearConstant hα hD1 hD2 hsep (isCoareaFloor_area hα).isEnclosingAreaFloor
    (brillLindquist_mass α c)

/-- **Lower bound with interaction, for the least enclosing area**, at any distance. -/
theorem interaction_le_area {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    ENNReal.ofReal (64 * π * ∑ i, interactionWeight α c i)
      ≤ leastEnclosingArea (brillLindquist α c) c := by
  refine le_of_eq_of_le ?_ (sum_le_leastEnclosingArea
    (b := fun i => 16 * interactionWeight α c i)
    (fun i => mul_nonneg (by norm_num) (interactionWeight_nonneg hα c i))
    ((ae_ne_punctures c).mono fun _ hx => interactionWeight_field_le hα c hx))
  rw [← mul_sum]
  ring_nf

/-- **Two equal holes**, `M = 4a`, at distance `d`: `A ≥ 16π M² (M + d) / (M + 2d)`. -/
theorem two_equal_le_area {a : ℝ} (ha : 0 < a) (c : Fin 2 → E3) :
    ENNReal.ofReal (16 * π * (4 * a) ^ 2 *
      ((4 * a + dist (c 0) (c 1)) / (4 * a + 2 * dist (c 0) (c 1))))
      ≤ leastEnclosingArea (brillLindquist (fun _ => a) c) c := by
  rw [← two_equal_interaction ha c]
  exact interaction_le_area (fun _ => ha) c

/-- **One hole:** the least enclosing area is exactly `64π α² = 16π M²`. -/
theorem leastEnclosingArea_single [Unique ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    leastEnclosingArea (brillLindquist α c) c = ENNReal.ofReal (64 * π * α default ^ 2) :=
  le_antisymm ((leastEnclosingArea_le_capacity _ c).trans_eq (enclosingCapacity_single hα c))
    (sq_le_leastEnclosingArea (fun i => (hα i).le) default)

/-- **The sandwich**, as masses: `√(∑ mᵢ²) ≤ √(A / 16π) ≤ ∑ mᵢ` at distances `≥ M / √2`. The
lower bound needs no condition on the distances. -/
theorem area_sandwich {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    √(∑ i, (2 * α i) ^ 2) ≤ penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal ∧
      penroseMass (leastEnclosingArea (brillLindquist α c) c).toReal ≤ ∑ i, 2 * α i := by
  refine ⟨?_, (area_penrose_closer hα hsep).trans_eq (mul_sum _ _ _)⟩
  have h := (ENNReal.ofReal_le_iff_le_toReal (leastEnclosingArea_ne_top hα)).1
    (sum_sq_le_leastEnclosingArea (c := c) fun i => (hα i).le)
  refine Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).2 (le_trans (le_of_eq ?_) h))
  simp only [mul_pow, ← mul_sum]
  ring

/-- **The lower bound is sharp:** with fixed masses, the capacity tends to `16π ∑ mᵢ²` as all
distances tend to infinity. -/
theorem tendsto_capacity_far {κ : Type*} {l : Filter κ} {α : ι → ℝ}
    {c : κ → ι → E3} (hα : ∀ i, 0 < α i)
    (hc : ∀ i j, i ≠ j → Tendsto (fun n => dist (c n i) (c n j)) l atTop) :
    Tendsto (fun n => enclosingCapacity (brillLindquist α (c n)) (c n)) l
      (𝓝 (ENNReal.ofReal (64 * π * ∑ i, α i ^ 2))) :=
  tendsto_enclosingCapacity_of_le hα hc
    (Eventually.of_forall fun n => sum_sq_le_enclosingCapacity (fun i => (hα i).le) (c n))

/-- The same limit for the least enclosing area. -/
theorem tendsto_area_far {κ : Type*} {l : Filter κ} {α : ι → ℝ}
    {c : κ → ι → E3} (hα : ∀ i, 0 < α i)
    (hc : ∀ i j, i ≠ j → Tendsto (fun n => dist (c n i) (c n j)) l atTop) :
    Tendsto (fun n => leastEnclosingArea (brillLindquist α (c n)) (c n)) l
      (𝓝 (ENNReal.ofReal (64 * π * ∑ i, α i ^ 2))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_capacity_far hα hc)
    (fun _ => sum_sq_le_leastEnclosingArea fun i => (hα i).le)
    fun n => leastEnclosingArea_le_capacity _ (c n)

end Penrose.Area

end
