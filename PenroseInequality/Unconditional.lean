/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EnclosingSharp
public import PenroseInequality.Separated
public import PenroseInequality.NonMaximal
public import PenroseInequality.MomentumArea

/-!
# The bounds for the defined least enclosing area

`enclosingArea ψ c` is the infimum of the outer Minkowski content, in the metric `ψ⁴ δ`, over
compact sets that contain a neighbourhood of every puncture. The theorems of `Separated`,
`NonMaximal` and `MomentumArea` are restated for it, with no area hypothesis left.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ q : E3 → ℝ} {B R M : ℝ}

/-- **Sharp inequality at distance at least `M = 2 ∑ α`**, with no area hypothesis. -/
theorem brillLindquist_penrose_of_two_enclosingArea [Nonempty ι] (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 2 * ∑ k, α k ≤ dist (c i) (c j))
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass (enclosingArea (brillLindquist α c) c) ≤ M :=
  brillLindquist_penrose_of_two hα hsep (isEnclosingAreaFloor_enclosingArea
    (measurable_brillLindquist α c) (continuousOn_brillLindquist α c)) hM

/-- **Scalar curvature of either sign**, with no area hypothesis. -/
theorem nonmaximal_penrose_enclosingArea [Nonempty ι] (hα : ∀ i, 0 < α i)
    (hr : ∀ y, 0 ≤ ρ y + q y) (hrB : ∀ y, ρ y + q y ≤ B) (hi : Integrable ρ)
    (h0 : ∀ y, 0 ≤ q y) (hB : ∀ y, q y ≤ B) (hq : Integrable q)
    (hR : ∀ y, R < ‖y‖ → q y = 0) (hψ : ∀ x, 0 ≤ punctureFactor α c ρ x)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass (enclosingArea (punctureFactor α c ρ) c)
      ≤ 49 / 48 * (M + (2 * π)⁻¹ * ∫ y, q y) := by
  refine nonmaximal_penrose hα hr hrB hi h0 hB hq hR hψ
    (isCoareaFloor_enclosingArea (measurable_punctureFactor hi) fun C hC hc => ?_) hM
  refine ne_top_of_le_ne_top (finiteAwayFrom_punctureFactor hα hr hrB (hi.add hq) C hC hc)
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hψ x) ?_ 4))
  have h1 : 0 ≤ ∫ y, q y / ‖x - y‖ :=
    integral_nonneg fun y => div_nonneg (h0 y) (norm_nonneg _)
  have h2 : 0 ≤ (4 * π)⁻¹ * ∫ y, q y / ‖x - y‖ := by positivity
  rw [punctureFactor_add hr hrB hi h0 hB hq x]
  linarith

/-- **Area, energy and momentum**, with no area hypothesis. -/
theorem puncture_penrose_momentum_enclosingArea [Nonempty ι] (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass (enclosingArea (punctureFactor α c ρ) c) ^ 8
      ≤ (49 / 48) ^ 8 * (M ^ 6 * (M ^ 2 - boostShare * ‖P‖ ^ 2)) :=
  puncture_penrose_momentum hα h0 hB hi hsym htr hH hP ENNReal.toReal_nonneg
    (isCoareaFloor_punctureFactor hα h0 hB hi) hM

end Penrose

end
