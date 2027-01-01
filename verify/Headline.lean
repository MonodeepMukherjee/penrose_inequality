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

/-! ### M4. From one component to `n`: the constant `1 / √n` -/

#print axioms penroseMass_sum_le_sqrt_card
#print axioms penroseMass_sum_eq_sqrt_card

/-! ### M5. Jang slopes stay below 1 outwards through untrapped spheres -/

#print axioms jang_abs_lt_one

/-! ### M6. Algebra of the second variation at Schwarzschild -/

#print axioms throatVariation_optimal_neg
