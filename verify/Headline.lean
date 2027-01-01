/-
Headline results, restated in full so that every hypothesis is visible. Each `example` is
closed by the library theorem. The `#print axioms` lines must list only `propext`,
`Classical.choice` and `Quot.sound`. Run: `bash scripts/verify_headline.sh`
-/
import PenroseInequality

open Penrose SphericalData Real Filter Topology Finset

/-! ### M1. Spacetime Penrose inequality in spherical symmetry, `K ≠ 0` allowed -/

example (D : SphericalData)
    (dec : ∀ x, D.a ≤ x → |D.momentum x| ≤ D.energy x)
    (untrapped : ∀ x, D.a ≤ x → |D.p x| ≤ D.h x)
    (horizon : |D.h D.a| = |D.p D.a|) (M : ℝ)
    (adm : Tendsto (fun x => D.ρ x / 2 * (1 - D.h x ^ 2)) atTop (𝓝 M))
    (decay : Tendsto (fun x => D.ρ x * D.p x ^ 2) atTop (𝓝 0)) :
    √(4 * π * D.ρ D.a ^ 2 / (16 * π)) ≤ M :=
  penrose dec untrapped horizon adm decay
#print axioms SphericalData.penrose
#print axioms SphericalData.rigidity
#print axioms SphericalData.penrose_timeSymmetric

/-! ### M2. Sharpness, and the decay of `K` cannot be dropped -/

#print axioms schwarzschild_equality
#print axioms painleveGullstrand_violates

/-! ### M3. Any number of separated black holes, sharp constant -/

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 3 * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (fun x => 1 + ∑ j, α j / ‖x - c j‖) (c i) (α i)
      ≤ 16 * π * (2 * ∑ k, α k) ^ 2 :=
  sum_conformalSphereArea_le hα far

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) :
    Tendsto (fun x => 2 * ‖x‖ * ((1 + ∑ i, α i / ‖x - c i‖) - 1))
      (Bornology.cobounded E3) (𝓝 (2 * ∑ i, α i)) :=
  brillLindquist_mass α c
#print axioms brillLindquist_penrose
#print axioms brillLindquist_mass

/-! ### M3'. Any number of black holes at any distance, constant `√(243 / 128) < 1.378` -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (A : ℝ)
    (floor : ∀ f : E3 → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
      ENNReal.ofReal A ≤ ∫⁻ x, ENNReal.ofReal
        ((1 + ∑ i, α i / ‖x - c i‖) ^ 4 * ‖fderiv ℝ f x‖)) :
    √(A / (16 * π)) ≤ √(243 / 128) * (2 * ∑ i, α i) :=
  brillLindquist_penrose_any_distance hα floor (brillLindquist_mass α c)
#print axioms brillLindquist_penrose_any_distance
#print axioms sqrt_constant_lt

/-! ### M7. Any number of punctures at any distance, `K ≠ 0` allowed, constant `49 / 48`

`ρ = -Δψ ≥ 0` is the source in the Hamiltonian constraint of maximal conformally flat data. `A`
is the least area enclosing the punctures, `M` the ADM energy. -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (B A M : ℝ)
    (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : MeasureTheory.Integrable ρ)
    (floor : ∀ f : E3 → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
      ENNReal.ofReal A ≤ ∫⁻ x, ENNReal.ofReal
        ((1 + ∑ i, α i / ‖x - c i‖ + (4 * π)⁻¹ * ∫ y, ρ y / ‖x - y‖) ^ 4 * ‖fderiv ℝ f x‖))
    (adm : Tendsto (fun x => 2 * ‖x‖ * ((1 + ∑ i, α i / ‖x - c i‖
      + (4 * π)⁻¹ * ∫ y, ρ y / ‖x - y‖) - 1)) (Bornology.cobounded E3) (𝓝 M)) :
    √(A / (16 * π)) ≤ 49 / 48 * M :=
  puncture_penrose_near_sharp hα h0 hB hi floor adm
#print axioms puncture_penrose_near_sharp
#print axioms brillLindquist_penrose_near_sharp
#print axioms volume_superlevel_le
#print axioms isoperimetric_fun
#print axioms BrunnMinkowski3D.brunnMinkowski3D

/-! ### M8. A tight cluster on a line, sharp constant -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α z : ι → ℝ) (hα : ∀ i, 0 < α i)
    (hcm : ∑ i, α i * z i = 0) (hz : ∀ i, |z i| ≤ (∑ k, α k) / 40) (A : ℝ)
    (floor : ∀ r r' : ℝ → ℝ, Continuous r' → (∀ x, HasDerivAt r (r' x) x) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |z i| < r x) →
      A ≤ revolutionArea (fun x => 1 + ∑ i, α i / ‖x - axisPoint (z i)‖) r r') :
    √(A / (16 * π)) ≤ 2 * ∑ i, α i :=
  tight_cluster_penrose hα hcm hz floor (brillLindquist_mass α _)
#print axioms tight_cluster_penrose
#print axioms exists_dvd_stability_iff
#print axioms det_hankel

/-! ### M3 and M7 for the defined least enclosing area: no area hypothesis

`enclosingArea ψ c` is the infimum of `liminf (1 / h) ∫_{K_h - K} ψ⁴` over compact `K` that contain a
neighbourhood of every puncture, where `K_h` is the closed `h`-neighbourhood of `K`. -/

example {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) : enclosingArea ψ c
    = (⨅ (K : Set E3) (_ : IsCompact K ∧ ∀ i, K ∈ 𝓝 (c i)), liminf (fun h : ℝ =>
      (∫⁻ x in Metric.cthickening h K \ K, ENNReal.ofReal (ψ x ^ 4)) / ENNReal.ofReal h)
        (𝓝[>] 0)).toReal := rfl

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    √(enclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c / (16 * π)) ≤ 2 * ∑ i, α i :=
  brillLindquist_penrose_of_close_enclosingArea hα far (brillLindquist_mass α c)

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    √(enclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c / (16 * π))
      ≤ 49 / 48 * (2 * ∑ i, α i) :=
  brillLindquist_penrose_enclosingArea hα (brillLindquist_mass α c)
#print axioms brillLindquist_penrose_of_close_enclosingArea
#print axioms archimedes
#print axioms brillLindquist_penrose_of_two_enclosingArea
#print axioms brillLindquist_penrose_enclosingArea
#print axioms puncture_penrose_enclosingArea
#print axioms enclosingArea_schwarzschild

/-! ### M9. Energy, momentum and bare mass; area and momentum

`hH` is the Hamiltonian constraint with nonnegative energy density, `hP` the weak momentum
constraint, which defines `P`. -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (B M : ℝ)
    (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : MeasureTheory.Integrable ρ)
    (Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ) (P : E3)
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) →
      ∑ i, ∑ j, Ab x i j ^ 2 ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : ∀ f : E3 → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) → ∀ e : E3,
      ∫ x, ∑ i, ∑ j, Ab x i j * fderiv ℝ f x (EuclideanSpace.single i 1) * e j
        = -(8 * π * ∑ j, P j * e j))
    (adm : HasConformalMass (punctureFactor α c ρ) M) :
    (2 * ∑ i, α i) ^ 2 + ‖P‖ ^ 2 ≤ M ^ 2 ∧
    √(enclosingArea (punctureFactor α c ρ) c / (16 * π)) ^ 8
      ≤ (49 / 48) ^ 8 * (M ^ 6 * (M ^ 2 - (1 - (4 / 7) ^ 6) * ‖P‖ ^ 2)) :=
  ⟨bareMass_momentum_le hα h0 hB hi hsym htr hH hP adm,
    puncture_penrose_momentum_enclosingArea hα h0 hB hi hsym htr hH hP adm⟩
#print axioms bareMass_momentum_le
#print axioms puncture_penrose_momentum_enclosingArea

/-! ### M10. Scalar curvature of either sign, with a penalty -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (ρ q : E3 → ℝ)
    (B R M : ℝ) (hα : ∀ i, 0 < α i) (hr : ∀ y, 0 ≤ ρ y + q y) (hrB : ∀ y, ρ y + q y ≤ B)
    (hi : MeasureTheory.Integrable ρ) (h0 : ∀ y, 0 ≤ q y) (hB : ∀ y, q y ≤ B)
    (hq : MeasureTheory.Integrable q) (hR : ∀ y, R < ‖y‖ → q y = 0)
    (hψ : ∀ x, 0 ≤ punctureFactor α c ρ x)
    (adm : HasConformalMass (punctureFactor α c ρ) M) :
    √(enclosingArea (punctureFactor α c ρ) c / (16 * π))
      ≤ 49 / 48 * (M + (2 * π)⁻¹ * ∫ y, q y) :=
  nonmaximal_penrose_enclosingArea hα hr hrB hi h0 hB hq hR hψ adm
#print axioms nonmaximal_penrose_enclosingArea

/-! ### M4. From one component to `n`: the constant `1 / √n` -/

#print axioms penroseMass_sum_le_sqrt_card
#print axioms penroseMass_sum_eq_sqrt_card

/-! ### M5. Jang slopes stay below 1 outwards through untrapped spheres -/

#print axioms jang_abs_lt_one

/-! ### M6. Algebra of the second variation at Schwarzschild -/

#print axioms throatVariation_optimal_neg
