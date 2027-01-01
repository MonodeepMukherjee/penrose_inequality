/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# The Penrose mass of a horizon area, and several horizons

`penroseMass A = √(A / 16π)` is the mass of the Schwarzschild black hole of horizon area `A`.
The Penrose inequality says `penroseMass A ≤ M`.

The results on finite families show what the one-component inequality gives for several
horizons: it loses a factor `√n`, and that loss is exact for the arithmetic alone.
-/

@[expose] public section

namespace Penrose

open Real Finset

/-- The mass `√(A / 16π)` that the Penrose inequality assigns to a horizon area `A`. -/
noncomputable def penroseMass (A : ℝ) : ℝ := √(A / (16 * π))

theorem penroseMass_nonneg (A : ℝ) : 0 ≤ penroseMass A := sqrt_nonneg _

theorem penroseMass_mono {A B : ℝ} (h : A ≤ B) : penroseMass A ≤ penroseMass B :=
  sqrt_le_sqrt (by gcongr)

theorem penroseMass_sq {A : ℝ} (hA : 0 ≤ A) : penroseMass A ^ 2 = A / (16 * π) :=
  sq_sqrt (by positivity)

/-- A round sphere of area radius `ρ` has Penrose mass `ρ / 2`. -/
theorem penroseMass_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) : penroseMass (4 * π * ρ ^ 2) = ρ / 2 := by
  have h : 4 * π * ρ ^ 2 / (16 * π) = (ρ / 2) ^ 2 := by
    field_simp
    ring
  rw [penroseMass, h, sqrt_sq (by positivity)]

/-- The Penrose inequality in its area form. -/
theorem penroseMass_le_iff {A M : ℝ} (hM : 0 ≤ M) :
    penroseMass A ≤ M ↔ A ≤ 16 * π * M ^ 2 := by
  rw [penroseMass, sqrt_le_left hM, div_le_iff₀ (by positivity), mul_comm]

variable {ι : Type*}

/-- The Penrose mass of a union of horizons is at most the sum of their Penrose masses. -/
theorem penroseMass_sum_le (s : Finset ι) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) :
    penroseMass (∑ i ∈ s, A i) ≤ ∑ i ∈ s, penroseMass (A i) := by
  have h0 : ∀ i ∈ s, 0 ≤ penroseMass (A i) := fun i _ => penroseMass_nonneg _
  rw [penroseMass, sqrt_le_left (sum_nonneg h0), sum_div]
  calc ∑ i ∈ s, A i / (16 * π) = ∑ i ∈ s, penroseMass (A i) ^ 2 :=
        sum_congr rfl fun i hi => (penroseMass_sq (hA i hi)).symm
    _ ≤ (∑ i ∈ s, penroseMass (A i)) ^ 2 := sum_sq_le_sq_sum_of_nonneg h0

/-- If the inequality is known for each component separately, then it holds for the total area
with the constant `1 / √n`, where `n` is the number of components. -/
theorem penroseMass_sum_le_sqrt_card (s : Finset ι) (A : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, penroseMass (A i) ≤ M) :
    penroseMass (∑ i ∈ s, A i) ≤ √(#s) * M := by
  rw [penroseMass_le_iff (by positivity), mul_pow, sq_sqrt (by positivity)]
  calc ∑ i ∈ s, A i ≤ ∑ _i ∈ s, 16 * π * M ^ 2 :=
        sum_le_sum fun i hi => (penroseMass_le_iff hM).1 (h i hi)
    _ = 16 * π * (#s * M ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        ring

/-- The factor `√n` cannot be improved from the one-component bounds alone: with `n` equal
areas saturating them, the total area saturates the weaker inequality. -/
theorem penroseMass_sum_eq_sqrt_card (s : Finset ι) {M : ℝ} (hM : 0 ≤ M) :
    penroseMass (∑ _i ∈ s, 16 * π * M ^ 2) = √(#s) * M := by
  have h : (∑ _i ∈ s, 16 * π * M ^ 2) / (16 * π) = #s * M ^ 2 := by
    rw [sum_const, nsmul_eq_mul]
    field_simp
  rw [penroseMass, h, sqrt_mul (by positivity), sqrt_sq hM]

end Penrose

end
