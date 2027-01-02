/-
Headline results, restated in full so that every hypothesis is visible. Each `example` is
closed by the library theorem. The `#print axioms` lines must list only `propext`,
`Classical.choice` and `Quot.sound`. Run: `bash scripts/verify_headline.sh`
-/
import PenroseInequality

open Penrose SphericalData Real Filter Topology Finset Metric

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

/-! ### M3, earlier version: any number of separated black holes, sharp constant -/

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

/-! ### M3. Any number of black holes, sharp constant: distance at least `√2 ∑ α = M / √2` is enough -/

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) (A : ℝ)
    (floor : ∀ r : ι → ℝ, (∀ i, 0 < r i) →
      Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
      A ≤ ∑ i, conformalSphereArea (fun x => 1 + ∑ j, α j / ‖x - c j‖) (c i) (r i)) :
    √(A / (16 * π)) ≤ 2 * ∑ i, α i :=
  brillLindquist_penrose_closer hα far floor (brillLindquist_mass α c)
#print axioms brillLindquist_penrose_closer
#print axioms integral_sphere_inv_norm_pow_four

/-! ### M3', earlier version: any distance, constant `√(243 / 128) < 1.378` -/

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

/-! ### M3'. Any number of black holes at any distance, `√(18 / (128 log 2 - 75)) < 1.1453` -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (A : ℝ)
    (floor : ∀ f : E3 → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
      ENNReal.ofReal A ≤ ∫⁻ x, ENNReal.ofReal
        ((1 + ∑ i, α i / ‖x - c i‖) ^ 4 * ‖fderiv ℝ f x‖)) :
    √(A / (16 * π)) ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  brillLindquist_penrose_any_distance_sharper hα floor (brillLindquist_mass α c)
#print axioms brillLindquist_penrose_any_distance_sharper
#print axioms sharper_constant_lt

/-! ### M3 and M3' for an explicit area: no hypothesis about `A` -/

example {ι : Type*} [Fintype ι] (ψ : E3 → ℝ) (c : ι → E3) :
    enclosingCapacity ψ c = ⨅ (f : E3 → ℝ) (_ : ∃ K, LipschitzWith K f)
      (_ : HasCompactSupport f) (_ : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1),
      ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) := rfl

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  capacity_penrose_closer hα far

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  capacity_penrose_any_distance hα
#print axioms IsCoareaFloor.isEnclosingAreaFloor
#print axioms capacity_penrose_closer
#print axioms capacity_penrose_any_distance
#print axioms enclosingCapacity_ne_top

/-! ### The explicit area is positive, and exactly `16 π M²` for one black hole -/

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) (i : ι) :
    ENNReal.ofReal (64 * π * α i ^ 2)
      ≤ enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c :=
  le_enclosingCapacity hα i

example (α : ℝ) (c : E3) (hα : 0 < α) :
    enclosingCapacity (fun x => 1 + ∑ _i : Unit, α / ‖x - c‖) (fun _ : Unit => c)
      = ENNReal.ofReal (16 * π * (2 * α) ^ 2) :=
  enclosingCapacity_one (α := fun _ : Unit => α) fun _ => hα
#print axioms le_enclosingCapacity
#print axioms enclosingCapacity_one
#print axioms capacity_penrose_eq_one

/-! ### The lower bound that counts every black hole -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, ∑ j, α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j)))
      ≤ enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c :=
  interaction_le_enclosingCapacity hα

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2)
      ≤ enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c :=
  sum_le_enclosingCapacity hα
#print axioms interaction_le_enclosingCapacity
#print axioms sum_le_enclosingCapacity
#print axioms tendsto_interaction

/-! ### The coarea step: the same bounds for De Giorgi's perimeter -/

example {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) :
    enclosingPerimeter ψ c = ⨅ (Ω : Set E3) (_ : IsOpen Ω) (_ : Bornology.IsBounded Ω)
      (_ : ∀ i, c i ∈ Ω), ⨆ (X : E3 → E3) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X)
      (_ : ∀ᵐ x, ‖X x‖ ≤ ψ x ^ 4),
      ENNReal.ofReal (∫ x in Ω, ∑ k, fderiv ℝ X x (EuclideanSpace.single k 1) k) := rfl

example {ι : Type*} (ψ : E3 → ℝ) (hψ : Measurable ψ) (c : ι → E3) :
    enclosingPerimeter ψ c ≤ enclosingCapacity ψ c :=
  enclosingPerimeter_le_capacity hψ c

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  perimeter_penrose_closer hα far

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  perimeter_penrose_any_distance hα

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (64 * π * ∑ i, ∑ j, α i ^ 2 * α j / (α i + 27 / 16 * dist (c i) (c j)))
      ≤ enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c :=
  interaction_le_enclosingPerimeter hα

example (α : ℝ) (c : E3) (hα : 0 < α) :
    enclosingPerimeter (fun x => 1 + ∑ _i : Unit, α / ‖x - c‖) (fun _ : Unit => c)
      = ENNReal.ofReal (16 * π * (2 * α) ^ 2) :=
  enclosingPerimeter_one (α := fun _ : Unit => α) fun _ => hα
#print axioms enclosingPerimeter_le_capacity
#print axioms enclosingPerimeter_ne_top
#print axioms perimeter_penrose_closer
#print axioms perimeter_penrose_any_distance
#print axioms interaction_le_enclosingPerimeter
#print axioms enclosingPerimeter_one
/-! ### M3, sharper: any number of black holes, sharp constant, distance at least `0.61 M` -/

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) (A : ℝ)
    (floor : ∀ r : ι → ℝ, (∀ i, 0 < r i) →
      Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
      A ≤ ∑ i, conformalSphereArea (fun x => 1 + ∑ j, α j / ‖x - c j‖) (c i) (r i)) :
    √(A / (16 * π)) ≤ 2 * ∑ i, α i :=
  brillLindquist_penrose_separation hα far floor (brillLindquist_mass α c)

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  capacity_penrose_separation hα far
#print axioms sphere_integral_comp_inner
#print axioms conformalSphereArea_le_meanBound
#print axioms sum_separationArea_le
#print axioms brillLindquist_penrose_separation
#print axioms capacity_penrose_separation

/-! ### Close black holes: all punctures within `δ` of a point `p` -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (p : E3) (δ : ℝ) (near : ∀ i, dist p (c i) ≤ δ) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(1 + (δ / ∑ i, α i) ^ 2) * (2 * ∑ i, α i) :=
  capacity_penrose_enclosed hα near
#print axioms IsCoareaFloor.le_sphere
#print axioms brillLindquist_penrose_enclosed
#print axioms capacity_penrose_enclosed
#print axioms brillLindquist_penrose_cluster

/-! ### Two black holes at any distance, with any positive masses: constant `1.0773`.
The constant `1.0566` below is smaller and holds for any number of black holes. -/

example (α : Fin 2 → ℝ) (c : Fin 2 → E3) (hα : ∀ i, 0 < α i) (A : ℝ)
    (floor : ∀ f : E3 → ℝ, (∃ K, LipschitzWith K f) → HasCompactSupport f →
      (∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) →
      ENNReal.ofReal A ≤ ∫⁻ x, ENNReal.ofReal
        ((1 + ∑ i, α i / ‖x - c i‖) ^ 4 * ‖fderiv ℝ f x‖)) :
    √(A / (16 * π)) ≤ 1.0773 * (2 * ∑ i, α i) :=
  brillLindquist_penrose_two hα floor (brillLindquist_mass α c)

example (α : Fin 2 → ℝ) (c : Fin 2 → E3) (hα : ∀ i, 0 < α i) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 1.0773 * (2 * ∑ i, α i) :=
  capacity_penrose_two hα
#print axioms brillLindquist_penrose_two
#print axioms capacity_penrose_two

/-! ### Distance `0.61 M` and close black holes for the least enclosing area: no hypothesis about it -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  perimeter_penrose_separation hα far

example (α : Fin 2 → ℝ) (c : Fin 2 → E3) (hα : ∀ i, 0 < α i) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 1.0773 * (2 * ∑ i, α i) :=
  perimeter_penrose_two hα
#print axioms perimeter_penrose_separation
#print axioms perimeter_penrose_enclosed
#print axioms perimeter_penrose_two

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  Area.area_penrose_separation hα far

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (p : E3) (δ : ℝ) (near : ∀ i, dist p (c i) ≤ δ) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(1 + (δ / ∑ i, α i) ^ 2) * (2 * ∑ i, α i) :=
  Area.area_penrose_enclosed hα near
#print axioms Area.area_penrose_separation
#print axioms Area.area_penrose_enclosed

/-! ### Close black holes, sphere about the centre of mass `p`: the constant is `1 + O(η⁴)` -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (p : E3) (centre : ∑ i, α i • (c i - p) = 0) (η : ℝ) (small : η < 1)
    (near : ∀ i, dist p (c i) ≤ η * ∑ k, α k) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(1 + (24 + 8 * (η ^ 2 / (1 - η)) + (η ^ 2 / (1 - η)) ^ 2) / 16
        * (η ^ 4 / (5 * (1 - η ^ 2)))) * (2 * ∑ i, α i) :=
  Area.area_penrose_centred hα centre small near

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (near : ∀ i j, dist (c i) (c j) ≤ 1 / 2 * ∑ k, α k) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 1.0147 * (2 * ∑ i, α i) :=
  Area.area_penrose_diameter hα near
#print axioms integral_remainder_sq_le
#print axioms conformalSphereArea_centred_le
#print axioms brillLindquist_penrose_centred
#print axioms brillLindquist_penrose_diameter
#print axioms Area.area_penrose_centred
#print axioms Area.area_penrose_diameter

/-! ### Two equal black holes: sharp at every distance -/

example (α : ℝ) (hα : 0 < α) (c : Fin 2 → E3) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * (α + α) :=
  two_holes_perimeter hα c

example (α : ℝ) (hα : 0 < α) (c : Fin 2 → E3) :
    √((enclosingCapacity (fun x => 1 + ∑ i, α / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * (α + α) :=
  two_holes_capacity hα c
#print axioms two_holes_perimeter
#print axioms two_holes_capacity

/-! ### Two black holes, each with at least 30% of the mass: sharp at every distance -/

example (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i) (share : ∀ i, 3 / 10 * ∑ k, α k ≤ α i)
    (c : Fin 2 → E3) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  Area.unequal_holes_area hα share c

example (α : Fin 2 → ℝ) (hα : ∀ i, 0 < α i) (share : ∀ i, 3 / 10 * ∑ k, α k ≤ α i)
    (c : Fin 2 → E3) :
    √((enclosingPerimeter (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  unequal_holes_perimeter hα share c
#print axioms Area.unequal_holes_area
#print axioms unequal_holes_perimeter
#print axioms unequal_holes_capacity

/-! ### M4. From one component to `n`: the constant `1 / √n` -/

#print axioms penroseMass_sum_le_sqrt_card
#print axioms penroseMass_sum_eq_sqrt_card

/-! ### M5. Jang slopes stay below 1 outwards through untrapped spheres -/

#print axioms jang_abs_lt_one

/-! ### M6. Algebra of the second variation at Schwarzschild -/

#print axioms throatVariation_optimal_neg

/-! ### The least enclosing area itself: no step on paper between M3, M3' and an area

`leastEnclosingArea ψ c` is the infimum of the De Giorgi perimeter, in the metric `ψ⁴ δ`, over
bounded measurable sets containing a neighbourhood of every puncture. -/

example {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) :
    Area.leastEnclosingArea ψ c = ⨅ (E : Set E3) (_ : Area.Encloses c E), ⨆ (X : E3 → E3)
      (_ : Area.IsCalibrating ψ X), ENNReal.ofReal (∫ x in E, Area.divergence X x) := rfl

example (ψ : E3 → ℝ) (X : E3 → E3) : Area.IsCalibrating ψ X ↔
    ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ ∀ᵐ x, ‖X x‖ ≤ ψ x ^ 4 :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

example {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) :
    Area.leastEnclosingArea ψ c ≤ enclosingCapacity ψ c :=
  Area.leastEnclosingArea_le_capacity ψ c

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i)
    (far : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    √(∑ i, (2 * α i) ^ 2)
        ≤ √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π)) ∧
      √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
        ≤ ∑ i, 2 * α i :=
  Area.area_sandwich hα far

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 ≤ α i) :
    ENNReal.ofReal (64 * π * ∑ i, α i ^ 2)
      ≤ Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c :=
  Area.sum_sq_le_leastEnclosingArea hα

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ √(27 * √7 / 64) * (2 * ∑ i, α i) :=
  Area.area_penrose_flux hα

example (a : ℝ) (ha : 0 < a) (c : Fin 2 → E3) :
    ENNReal.ofReal (16 * π * (4 * a) ^ 2 *
      ((4 * a + dist (c 0) (c 1)) / (4 * a + 2 * dist (c 0) (c 1))))
      ≤ Area.leastEnclosingArea (fun x => 1 + ∑ i, a / ‖x - c i‖) c :=
  Area.two_equal_le_area ha c
#print axioms Area.leastEnclosingArea_le_capacity
#print axioms leastEnclosingArea_le_enclosingPerimeter
#print axioms perimeter_penrose_flux
#print axioms Area.area_penrose_closer
#print axioms Area.area_penrose_any_distance
#print axioms Area.area_penrose_flux
#print axioms Area.flux_constant_lt
#print axioms Area.area_sandwich
#print axioms Area.sum_sq_le_leastEnclosingArea
#print axioms Area.interaction_le_area
#print axioms Area.two_equal_le_area
#print axioms Area.leastEnclosingArea_single
#print axioms Area.tendsto_area_far
#print axioms Area.area_le_nearConstant

/-! ### Two unequal holes at any distance, mass ratio at most `2` -/

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2 * b) (hba : b ≤ 2 * a) (p q : E3) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, ![a, b] i / ‖x - ![p, q] i‖) ![p, q]).toReal
      / (16 * π)) ≤ 2 * (a + b) := by
  have h := Area.area_penrose_two_unequal (α := ![a, b]) (c := ![p, q])
    (fun i => by fin_cases i <;> assumption) hab hba
  rwa [Fin.sum_univ_two] at h
#print axioms Area.area_penrose_two_unequal
#print axioms capacity_penrose_two_unequal
#print axioms perimeter_penrose_two_unequal
#print axioms PolyCheck.PolyExpr3.nonneg_of_packed

/-! ### Equal holes: the sharp bound at smaller distances -/

example {ι : Type*} [Fintype ι] (a : ℝ) (ha : 0 < a) (c : ι → E3)
    (far : ∀ i j, i ≠ j →
      a * √((1 + √(Fintype.card ι)) ^ 2 + 1 / (Fintype.card ι : ℝ)) ≤ dist (c i) (c j)) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, a / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * (Fintype.card ι * a) :=
  area_penrose_equal ha far

#print axioms area_penrose_equal
#print axioms perimeter_penrose_equal
#print axioms equalDistance_three_lt

/-! ### M11. Any number of black holes at any distance, constant `49 / 48`

Not sharp. In the second statement `ρ = -Δψ ≥ 0` is the source in the Hamiltonian constraint of
maximal conformally flat data with `K ≠ 0`; that equation is on paper only. -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 49 / 48 * (2 * ∑ i, α i) :=
  Area.area_penrose_near_sharp hα

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (B M : ℝ)
    (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B)
    (hi : MeasureTheory.Integrable ρ)
    (adm : Tendsto (fun x => 2 * ‖x‖ * ((1 + ∑ i, α i / ‖x - c i‖
      + (4 * π)⁻¹ * ∫ y, ρ y / ‖x - y‖) - 1)) (Bornology.cobounded E3) (𝓝 M)) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖
      + (4 * π)⁻¹ * ∫ y, ρ y / ‖x - y‖) c).toReal / (16 * π)) ≤ 49 / 48 * M :=
  Area.puncture_area_penrose_near_sharp hα h0 hB hi adm

#print axioms Area.area_penrose_near_sharp
#print axioms Area.puncture_area_penrose_near_sharp
#print axioms Area.puncture_area_ne_top
#print axioms perimeter_penrose_near_sharp
#print axioms capacity_penrose_near_sharp
#print axioms volume_superlevel_le
#print axioms isoperimetric_fun
#print axioms BrunnMinkowski3D.brunnMinkowski3D

/-! ### M12. Energy, momentum, bare mass and area, `K ≠ 0`

`hH` is the Hamiltonian constraint with nonnegative energy density, `hP` the weak momentum
constraint, which defines `P`. Both are hypotheses; that the data give them is on paper only. -/

example {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ) (c : ι → E3) (ρ : E3 → ℝ) (B M : ℝ)
    (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B)
    (hi : MeasureTheory.Integrable ρ)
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
    √((Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal / (16 * π)) ^ 8
      ≤ (49 / 48) ^ 8 * (M ^ 6 * (M ^ 2 - (1 - (4 / 7) ^ 6) * ‖P‖ ^ 2)) ∧
    (2 / 5 * M ≤ ‖P‖ →
      √((Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal / (16 * π)) ≤ M) :=
  ⟨bareMass_momentum_le hα h0 hB hi hsym htr hH hP adm,
    Area.puncture_area_penrose_momentum hα h0 hB hi hsym htr hH hP adm,
    Area.puncture_area_penrose_of_momentum hα h0 hB hi hsym htr hH hP adm⟩

#print axioms bareMass_momentum_le
#print axioms Area.puncture_area_penrose_momentum
#print axioms Area.puncture_area_penrose_of_momentum

/-! ### Spherical symmetry, `K ≠ 0` allowed: outermost horizon, charge, `Λ`, dimension `n` -/

#print axioms SphericalData.exists_penrose
#print axioms SphericalData.positive_mass
#print axioms SphericalData.penrose_charged
#print axioms SphericalData.penrose_lambda
#print axioms SphericalDataDim.penrose
#print axioms SphericalDataDim.penrose_sharp

/-! ### M6. The expansion behind the second variation -/

#print axioms HarmonicMoments.throatArea_expansion

/-! ### M13. Kerr horizon: the Penrose inequality with angular momentum is an equality

The radius and the area of the horizon are definitions; that the Kerr metric has them is on paper. -/

example (M a : ℝ) (ha : |a| ≤ M) :
    8 * π * M * (M + √(M ^ 2 - a ^ 2)) = 4 * π * ((M + √(M ^ 2 - a ^ 2)) ^ 2 + a ^ 2) :=
  kerrArea_eq ha

example (M J A : ℝ) (hM : 0 < M) (hJ : |J| ≤ M ^ 2)
    (hA : A = 8 * π * M * (M + √(M ^ 2 - (J / M) ^ 2))) :
    M ^ 2 = A / (16 * π) + 4 * π * J ^ 2 / A ∧ (√(A / (16 * π)) < M ↔ J ≠ 0) := by
  subst hA
  exact ⟨kerr_penrose_equality_J hM hJ, kerr_penrose_lt_iff hM hJ⟩

example (M J A : ℝ) (hM : 0 < M) (hA : 0 < A) (hAJ : 8 * π * |J| ≤ A) :
    A / (16 * π) + 4 * π * J ^ 2 / A ≤ M ^ 2 ↔
      |J| ≤ M ^ 2 ∧ A ≤ 8 * π * M * (M + √(M ^ 2 - (J / M) ^ 2)) :=
  spin_bound_iff hM hA hAJ

example (E p a : ℝ) (hp : |p| < E) (ha : |a| ≤ √(E ^ 2 - p ^ 2)) :
    √(kerrArea √(E ^ 2 - p ^ 2) a / (16 * π)) ^ 8 ≤ E ^ 6 * (E ^ 2 - p ^ 2) ∧
      E ^ 6 * (E ^ 2 - p ^ 2)
        < (49 / 48) ^ 8 * (E ^ 6 * (E ^ 2 - (1 - (4 / 7) ^ 6) * p ^ 2)) :=
  boosted_kerr_le_momentum_bound hp ha

#print axioms kerrArea_eq
#print axioms kerrArea_zero_eq_schwarzschild
#print axioms kerr_penrose_equality
#print axioms kerr_penrose_strict
#print axioms kerr_penrose_lt_iff
#print axioms spin_bound_iff
#print axioms boosted_kerr_le_momentum_bound
#print axioms momentumCeiling_le_extremal
#print axioms Area.puncture_spin_bound_of_momentum

/-! ### M14. One large black hole with light satellites: sharp below `0.61 M`

`y` is the share of the mass that the satellites have together. -/

example (m r : ℝ) (hm : 0 < m) (hr : 0 < r) (c : E3) :
    16 * π * m ^ 2 ≤ conformalSphereArea (fun x => 1 + m / 2 / ‖x - c‖) c r :=
  throat_le hm hr c

example {ι : Type*} [Fintype ι] (α : ι → ℝ) (c : ι → E3) (hα : ∀ i, 0 < α i) (i₀ : ι) (y : ℝ)
    (hy : α i₀ = (∑ k, α k) * (1 - y)) (hy1 : y ≤ 3 / 10)
    (far : ∀ i j, i ≠ j →
      (1 + 9 / 20 * √y - 3 / 25 * y) * ∑ k, α k ≤ dist (c i) (c j)) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ 2 * ∑ i, α i :=
  Area.area_penrose_satellites hα i₀ hy hy1 far

/-! Two holes, the lighter one with at most 1/8 of the mass, at any distance: not sharp. -/

example (α : Fin 2 → ℝ) (c : Fin 2 → E3) (hα : ∀ i, 0 < α i) (j : Fin 2)
    (hj : α j ≤ 1 / 8 * ∑ k, α k) :
    √((Area.leastEnclosingArea (fun x => 1 + ∑ i, α i / ‖x - c i‖) c).toReal / (16 * π))
      ≤ (1 + α j / (∑ k, α k) / 6) * (2 * ∑ i, α i) :=
  Area.area_penrose_light_companion hα j hj

#print axioms throat_le
#print axioms throat_eq_iff
#print axioms Area.area_penrose_satellites
#print axioms Area.area_penrose_satellites_near
#print axioms Area.area_penrose_light_companion
#print axioms Area.area_penrose_pair
