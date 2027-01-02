/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity

/-!
# The least enclosing area, as a weighted perimeter

For the metric `ψ⁴ δ` on `ℝ³`, the area of the boundary of `E` is
`sup {∫_E div X : X ∈ C¹_c, |X| ≤ ψ⁴}` (De Giorgi). For a set with smooth boundary and
continuous `ψ` this is the integral of `ψ⁴` over the boundary, by the divergence theorem; that
remark is not formalized. `leastEnclosingArea ψ c` is the infimum over bounded
measurable sets that contain a neighbourhood of every puncture.
-/

@[expose] public section

namespace Penrose.Area

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

/-- Euclidean divergence of a vector field on `ℝ³`. -/
noncomputable def divergence (X : E3 → E3) (x : E3) : ℝ :=
  ∑ k : Fin 3, fderiv ℝ X x (EuclideanSpace.single k 1) k

/-- Fields allowed in the definition of the perimeter: `C¹`, compact support, `|X| ≤ ψ⁴` almost
everywhere. So the value Lean gives `ψ` at a puncture (`α / 0 = 0`) does not matter. Where `ψ` is
continuous the bound then holds at every point. -/
structure IsCalibrating (ψ : E3 → ℝ) (X : E3 → E3) : Prop where
  contDiff : ContDiff ℝ 1 X
  hasCompactSupport : HasCompactSupport X
  norm_le : ∀ᵐ x, ‖X x‖ ≤ ψ x ^ 4

/-- Area of the boundary of `E` in the metric `ψ⁴ δ`, in the sense of De Giorgi. -/
noncomputable def weightedPerimeter (ψ : E3 → ℝ) (E : Set E3) : ℝ≥0∞ :=
  ⨆ (X : E3 → E3) (_ : IsCalibrating ψ X), ENNReal.ofReal (∫ x in E, divergence X x)

/-- `E` is bounded, measurable and contains a neighbourhood of every puncture. -/
structure Encloses {ι : Type*} (c : ι → E3) (E : Set E3) : Prop where
  measurableSet : MeasurableSet E
  isBounded : Bornology.IsBounded E
  mem_nhds : ∀ i, E ∈ 𝓝 (c i)

/-- The least area, in the metric `ψ⁴ δ`, of a boundary enclosing all the punctures. -/
noncomputable def leastEnclosingArea {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) : ℝ≥0∞ :=
  ⨅ (E : Set E3) (_ : Encloses c E), weightedPerimeter ψ E

end Penrose.Area

end
