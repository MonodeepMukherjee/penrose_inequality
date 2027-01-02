/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CellFifth

/-!
# Two unequal black holes: the sharp inequality at every distance, mass ratio up to `4`

`TwoUnequal.lean` treats mass ratios up to `2` with an ellipsoid. For more unequal holes at middle
distances no ellipsoid we tried is small enough, so this file uses less symmetric surfaces, given
by polynomials of degree `5`. The certificates are in `CellQuarterThird.lean`,
`CellNineFortieths.lean` and `CellFifth.lean`, one for each range of mass ratios.

* `capacity_penrose_two_unequal_four`, `Area.area_penrose_two_unequal_four` and
  `perimeter_penrose_two_unequal_four`: the sharp bound for two Brill–Lindquist holes at any
  distance, if neither of `α₀`, `α₁` is more than four times the other.

This is a special case of Bray's theorem on time-symmetric data, not the general Penrose
inequality.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {α : Fin 2 → ℝ} {c : Fin 2 → E3}

theorem brillLindquist_swap (α : Fin 2 → ℝ) (c : Fin 2 → E3) :
    brillLindquist (α ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1) = brillLindquist α c := by
  funext x
  simp only [brillLindquist, Fin.sum_univ_two, Function.comp, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  rw [add_comm (α 1 / _)]

/-- Exchanging the two holes does not change what a coarea floor is. -/
theorem IsCoareaFloor.swap {A : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A) :
    IsCoareaFloor (brillLindquist (α ∘ Equiv.swap 0 1) (c ∘ Equiv.swap 0 1))
      (c ∘ Equiv.swap 0 1) A := by
  rw [brillLindquist_swap]
  intro f hf hs h1
  refine hA f hf hs fun i => ?_
  have := h1 (Equiv.swap 0 1 i)
  simpa using this

/-- The smaller hole first. -/
theorem IsCoareaFloor.two_unequal_four_aux {A : ℝ} (hα : ∀ i, 0 < α i)
    (h1 : 2 * α 0 ≤ α 1) (h2 : α 1 ≤ 4 * α 0)
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hdist : dist (c 0) (c 1) < 61 / 50 * (α 0 + α 1)) :
    A ≤ 64 * π * (α 0 + α 1) ^ 2 := by
  have h0 := hα 0
  rcases le_total (α 1) (3 * α 0) with h3 | h3
  · refine hA.cell_le SurfaceCell.QuarterThird.valid hα ?_ ?_ hdist <;>
      simp only [SurfaceCell.QuarterThird.cell] <;> push_cast <;> linarith
  rcases le_total (9 * α 1) (31 * α 0) with h4 | h4
  · refine hA.cell_le SurfaceCell.NineFortieths.valid hα ?_ ?_ hdist <;>
      simp only [SurfaceCell.NineFortieths.cell] <;> push_cast <;> linarith
  · refine hA.cell_le SurfaceCell.Fifth.valid hα ?_ ?_ hdist <;>
      simp only [SurfaceCell.Fifth.cell] <;> push_cast <;> linarith

theorem IsCoareaFloor.two_unequal_four_le {A : ℝ} (hα : ∀ i, 0 < α i)
    (h01 : α 0 ≤ 4 * α 1) (h10 : α 1 ≤ 4 * α 0) (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hdist : dist (c 0) (c 1) < 61 / 50 * (α 0 + α 1)) :
    A ≤ 64 * π * (α 0 + α 1) ^ 2 := by
  rcases le_total (α 1) (2 * α 0) with h1 | h1
  · rcases le_total (α 0) (2 * α 1) with h2 | h2
    · exact hA.two_unequal_le hα h2 h1 hdist.le
    · have h3 := hA.swap.two_unequal_four_aux (fun i => hα _) (by simpa using h2)
        (by simpa using h01) (by simpa [dist_comm, add_comm] using hdist)
      simpa [add_comm] using h3
  · exact hA.two_unequal_four_aux hα h1 h10 hdist

/-- **Two black holes with mass ratio at most `4`, any distance: the sharp Penrose bound for the
capacity.** -/
theorem capacity_penrose_two_unequal_four (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 4 * α 1)
    (h10 : α 1 ≤ 4 * α 0) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  rcases le_or_gt (61 / 50 * ∑ i, α i) (dist (c 0) (c 1)) with h | h
  · refine capacity_penrose_separation hα fun i j hij => ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.trans_eq (dist_comm _ _)
    · exact absurd rfl hij
  · have h0 := hα 0
    have h1 := hα 1
    rw [Fin.sum_univ_two] at h ⊢
    have h2 := (isCoareaFloor_capacity (brillLindquist α c) c).two_unequal_four_le hα h01 h10 h
    rw [penroseMass_le_iff (by positivity)]
    linarith

/-- **The same for the least enclosing area.** -/
theorem Area.area_penrose_two_unequal_four (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 4 * α 1)
    (h10 : α 1 ≤ 4 * α 0) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_two_unequal_four hα h01 h10)

/-- The same for the least perimeter over open sets. -/
theorem perimeter_penrose_two_unequal_four (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 4 * α 1)
    (h10 : α 1 ≤ 4 * α 0) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_two_unequal_four hα h01 h10)

end Penrose

end
