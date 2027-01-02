/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.MomentumArea
public import PenroseInequality.AreaNearSharp

/-!
# The momentum bound for the least enclosing area

`puncture_penrose_momentum` holds for every `A` with the coarea property. Here it is stated for
the least enclosing area itself, with no hypothesis about an area:

* `Area.puncture_area_penrose_momentum`:
  `√(A / 16π) ^ 8 ≤ (49 / 48) ^ 8 · M ^ 6 · (M² - θ |P|²)`, `θ = 1 - (4 / 7) ^ 6`;
* `Area.puncture_area_penrose_of_momentum`: if `|P| ≥ 2 M / 5`, then `√(A / 16π) ≤ M`.

The data are maximal and conformally flat, and `M` is the ADM energy, so this is not the general
spacetime inequality. It is weaker than the conjectured bound by `√(M² - |P|²)`. That the
constraint equations give the hypotheses `hH` and `hP` is on paper only.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B M : ℝ}
  {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}

/-- **Area, energy and momentum**, for the least enclosing area. -/
theorem Area.puncture_area_penrose_momentum [Nonempty ι] (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal ^ 8
      ≤ (49 / 48) ^ 8 * (M ^ 6 * (M ^ 2 - boostShare * ‖P‖ ^ 2)) :=
  (pow_le_pow_left₀ (sqrt_nonneg _) (penroseMass_mono
    (ENNReal.toReal_mono (puncture_capacity_ne_top hα h0 hB hi hM)
      (Area.leastEnclosingArea_le_capacity _ c))) 8).trans
    (puncture_penrose_momentum hα h0 hB hi hsym htr hH hP ENNReal.toReal_nonneg
      (isCoareaFloor_capacity _ c) hM)

/-- **Constant `1` for large momentum**: if `|P| ≥ 2 M / 5`, then `√(A / 16π) ≤ M`. -/
theorem Area.puncture_area_penrose_of_momentum [Nonempty ι] (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) (hM : HasConformalMass (punctureFactor α c ρ) M)
    (hlarge : 2 / 5 * M ≤ ‖P‖) :
    penroseMass (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal ≤ M := by
  have hM0 : 0 ≤ M := by
    have h := (sqrt_nonneg _).trans (Area.puncture_area_penrose_near_sharp hα h0 hB hi hM)
    linarith
  refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hM0
    ((Area.puncture_area_penrose_momentum hα h0 hB hi hsym htr hH hP hM).trans ?_)
  have h1 : (2 / 5 * M) ^ 2 ≤ ‖P‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlarge 2
  have h2 : (49 / 48 : ℝ) ^ 8 * (M ^ 2 - boostShare * ‖P‖ ^ 2) ≤ M ^ 2 := by
    rw [boostShare]
    nlinarith [sq_nonneg M]
  calc (49 / 48 : ℝ) ^ 8 * (M ^ 6 * (M ^ 2 - boostShare * ‖P‖ ^ 2))
      = M ^ 6 * ((49 / 48) ^ 8 * (M ^ 2 - boostShare * ‖P‖ ^ 2)) := by ring
    _ ≤ M ^ 6 * M ^ 2 := by gcongr
    _ = M ^ 8 := by ring

end Penrose

end
