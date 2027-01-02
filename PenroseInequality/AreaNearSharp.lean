/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Punctures
public import PenroseInequality.Sandwich
public import PenroseInequality.AreaComparison

/-!
# The constant `49 / 48` for the least enclosing area

`PenroseInequality.Punctures` proves `√(A / 16π) ≤ (49 / 48) M` for every `A` with the coarea
property. Here the same for the least enclosing area itself, with no hypothesis about an area:

* `Area.area_penrose_near_sharp`, `perimeter_penrose_near_sharp`: Brill–Lindquist data, any number
  of punctures, any positive masses, any distances;
* `Area.puncture_area_penrose_near_sharp`: conformally flat puncture data with a source `ρ ≥ 0`,
  which allows `K ≠ 0`. `Area.puncture_area_ne_top` shows that this area is finite.

The constant is not sharp, and this is not the general spacetime inequality. How `ρ` comes from
`K` and the energy density (the Hamiltonian constraint) is on paper only.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-! ### Brill–Lindquist data -/

theorem capacity_penrose_near_sharp [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ 49 / 48 * (2 * ∑ i, α i) :=
  brillLindquist_penrose_near_sharp hα (isCoareaFloor_capacity _ c) (brillLindquist_mass α c)

/-- **Any number of black holes at any distance, constant `49 / 48`**, for the least enclosing
area. -/
theorem Area.area_penrose_near_sharp [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ 49 / 48 * (2 * ∑ i, α i) :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_near_sharp hα)

theorem perimeter_penrose_near_sharp [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ 49 / 48 * (2 * ∑ i, α i) :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_near_sharp hα)

/-! ### Puncture data with a source, `K ≠ 0` allowed -/

section Source

variable {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B M : ℝ}

/-- If the capacity were infinite, every real number would have the coarea property. -/
theorem puncture_capacity_ne_top [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) (hM : HasConformalMass (punctureFactor α c ρ) M) :
    enclosingCapacity (punctureFactor α c ρ) c ≠ ∞ := by
  intro htop
  have hA : ∀ A : ℝ, IsCoareaFloor (punctureFactor α c ρ) c A := fun A f h1 h2 h3 => by
    have h : enclosingCapacity (punctureFactor α c ρ) c ≤ _ :=
      iInf_le_of_le f <| iInf_le_of_le h1 <| iInf_le_of_le h2 <| iInf_le_of_le h3 le_rfl
    rw [htop, top_le_iff] at h
    rw [h]
    exact le_top
  have hm := fun A => puncture_penrose_near_sharp hα h0 hB hi (hA A) hM
  have hM0 : 0 ≤ 49 / 48 * M := (sqrt_nonneg _).trans (hm 0)
  have h1 := (penroseMass_le_iff hM0).1 (hm (16 * π * (49 / 48 * M) ^ 2 + 1))
  linarith

theorem Area.puncture_area_ne_top [Nonempty ι] (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) (hM : HasConformalMass (punctureFactor α c ρ) M) :
    Area.leastEnclosingArea (punctureFactor α c ρ) c ≠ ∞ :=
  ne_top_of_le_ne_top (puncture_capacity_ne_top hα h0 hB hi hM)
    (Area.leastEnclosingArea_le_capacity _ c)

/-- **Puncture data with `K ≠ 0` allowed, constant `49 / 48`**, for the least enclosing area. Any
number of punctures, any positive masses and distances, any bounded integrable source `ρ ≥ 0`;
`M` is the ADM energy. -/
theorem Area.puncture_area_penrose_near_sharp [Nonempty ι] (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal ≤ 49 / 48 * M :=
  (penroseMass_mono (ENNReal.toReal_mono (puncture_capacity_ne_top hα h0 hB hi hM)
    (Area.leastEnclosingArea_le_capacity _ c))).trans
    (puncture_penrose_near_sharp hα h0 hB hi (isCoareaFloor_capacity _ c) hM)

end Source

end Penrose

end
