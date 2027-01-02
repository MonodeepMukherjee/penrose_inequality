/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PerimeterLower
public import PenroseInequality.Sandwich

/-!
# The two definitions of the least enclosing area

`enclosingPerimeter` uses bounded open sets containing the punctures. `Area.leastEnclosingArea`
uses bounded measurable sets that contain a neighbourhood of every puncture. There are more of
the latter, so `Area.leastEnclosingArea ≤ enclosingPerimeter ≤ enclosingCapacity`. Hence the
lower bounds of `PenroseInequality.Sandwich` and the constant `1.0566` also hold for
`enclosingPerimeter`. That the two areas are equal is not proved here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset
open scoped ENNReal

variable {ι : Type*}

/-- An open bounded set containing the punctures is one of the sets for `leastEnclosingArea`. -/
theorem leastEnclosingArea_le_enclosingPerimeter (ψ : E3 → ℝ) (c : ι → E3) :
    Area.leastEnclosingArea ψ c ≤ enclosingPerimeter ψ c :=
  le_iInf fun Ω => le_iInf fun ho => le_iInf fun hb => le_iInf fun hc =>
    (iInf₂_le Ω ⟨ho.measurableSet, hb, fun i => ho.mem_nhds (hc i)⟩).trans <|
      iSup₂_le fun X hX => le_iSup_of_le X <| le_iSup_of_le hX.1 <| le_iSup_of_le hX.2 <|
        le_iSup_of_le hX.3 le_rfl

variable [Fintype ι]

/-- The constant `1.0566` at any distance, for `enclosingPerimeter`. -/
theorem perimeter_penrose_flux [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ √(27 * √7 / 64) * (2 * ∑ i, α i) :=
  (penroseMass_perimeter_le hα).trans (Area.capacity_penrose_flux hα)

/-- The lower bound with interaction, for `enclosingPerimeter`. -/
theorem area_interaction_le_enclosingPerimeter {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    ENNReal.ofReal (64 * π * ∑ i, Area.interactionWeight α c i)
      ≤ enclosingPerimeter (brillLindquist α c) c :=
  (Area.interaction_le_area hα c).trans (leastEnclosingArea_le_enclosingPerimeter _ c)

end Penrose

end
