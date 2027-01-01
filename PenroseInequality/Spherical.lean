/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The spacetime Penrose inequality in spherical symmetry

Initial data `(g, K)` on `[a, ∞) × S²`:

* `g = e(x)² dx² + ρ(x)² dΩ²`, with unit radial derivative `∂ₛ = e⁻¹ ∂ₓ`;
* `K = κ ds² + (p / ρ) ρ² dΩ²`, so `κ` is the radial and `p / ρ` the tangential eigenvalue.

`h = ∂ₛ ρ`. The null expansions of the sphere at `x` are `θ± = 2 (h ± p) / ρ`.
Up to the factors `16π` and `8π`, the energy density `μ` and the radial momentum density `J`
are *defined* by the constraint equations, in `energy` and `momentum`. No symmetry of time is
assumed: `K` is arbitrary within spherical symmetry.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology

/-- Spherically symmetric initial data on `[a, ∞) × S²`. `h'` and `p'` are derivatives in
proper distance, so their `x`-derivatives are `e * h'` and `e * p'`. -/
structure SphericalData where
  /-- inner boundary -/
  a : ℝ
  /-- radial length element -/
  e : ℝ → ℝ
  /-- area radius -/
  ρ : ℝ → ℝ
  /-- derivative of the area radius in proper distance -/
  h : ℝ → ℝ
  /-- second derivative of the area radius in proper distance -/
  h' : ℝ → ℝ
  /-- area radius times the tangential eigenvalue of `K` -/
  p : ℝ → ℝ
  /-- derivative of `p` in proper distance -/
  p' : ℝ → ℝ
  /-- radial eigenvalue of `K` -/
  κ : ℝ → ℝ
  e_pos : ∀ x, a ≤ x → 0 < e x
  ρ_pos : ∀ x, a ≤ x → 0 < ρ x
  hasDerivAt_ρ : ∀ x, a ≤ x → HasDerivAt ρ (e x * h x) x
  hasDerivAt_h : ∀ x, a ≤ x → HasDerivAt h (e x * h' x) x
  hasDerivAt_p : ∀ x, a ≤ x → HasDerivAt p (e x * p' x) x

namespace SphericalData

variable (D : SphericalData)

/-- Scalar curvature of `ds² + ρ² dΩ²`. -/
noncomputable def scalarCurvature (x : ℝ) : ℝ :=
  2 / D.ρ x ^ 2 * (1 - D.h x ^ 2 - 2 * D.ρ x * D.h' x)

/-- `16π μ = R + (tr K)² - |K|²`, the Hamiltonian constraint. -/
noncomputable def energy (x : ℝ) : ℝ :=
  (D.scalarCurvature x + (D.κ x + 2 * (D.p x / D.ρ x)) ^ 2
    - (D.κ x ^ 2 + 2 * (D.p x / D.ρ x) ^ 2)) / (16 * π)

/-- `8π J = div (K - (tr K) g)` in the radial direction, the momentum constraint. With
`k = p / ρ` it is `2 (h / ρ) (κ - k) - 2 ∂ₛ k`, which is the expression used here. -/
noncomputable def momentum (x : ℝ) : ℝ :=
  (2 * (D.h x / D.ρ x) * (D.κ x - D.p x / D.ρ x)
    - 2 * ((D.p' x * D.ρ x - D.p x * D.h x) / D.ρ x ^ 2)) / (8 * π)

/-- Misner–Sharp (spacetime Hawking) mass `ρ / 2 (1 - h² + p²)` of the sphere at `x`. -/
noncomputable def misnerSharp (x : ℝ) : ℝ := D.ρ x / 2 * (1 - D.h x ^ 2 + D.p x ^ 2)

/-- Riemannian Hawking mass `ρ / 2 (1 - h²)` of the sphere at `x`. -/
noncomputable def hawking (x : ℝ) : ℝ := D.ρ x / 2 * (1 - D.h x ^ 2)

/-- Area of the sphere at `x`. -/
noncomputable def area (x : ℝ) : ℝ := 4 * π * D.ρ x ^ 2

/-- Dominant energy condition `|J| ≤ μ`. -/
def DominantEnergy : Prop := ∀ x, D.a ≤ x → |D.momentum x| ≤ D.energy x

/-- No sphere outside the inner boundary is trapped, in either time direction:
`θ₊ ≥ 0` and `θ₋ ≥ 0`, which is `|p| ≤ h`. -/
def Untrapped : Prop := ∀ x, D.a ≤ x → |D.p x| ≤ D.h x

/-- The inner boundary is a future or past apparent horizon: `θ₊ = 0` or `θ₋ = 0`. -/
def HorizonBoundary : Prop := |D.h D.a| = |D.p D.a|

/-- `M` is the ADM mass: the limit of the Riemannian Hawking masses of the spheres. -/
def HasADMMass (M : ℝ) : Prop := Tendsto D.hawking atTop (𝓝 M)

/-- Decay of `K` used to compare the two masses at infinity: `ρ³ k² = ρ p² → 0`, which holds
when `K = O(ρ^(-q))` with `q > 3 / 2`, as for asymptotically flat data. -/
def ExtrinsicDecay : Prop := Tendsto (fun x => D.ρ x * D.p x ^ 2) atTop (𝓝 0)

/-- The first law `∂ₛ m = 4π ρ² (μ h - J p)`, from the two constraint equations. -/
theorem hasDerivAt_misnerSharp {x : ℝ} (hx : D.a ≤ x) :
    HasDerivAt D.misnerSharp
      (D.e x * (4 * π * D.ρ x ^ 2 * (D.energy x * D.h x - D.momentum x * D.p x))) x := by
  have hρ := (D.ρ_pos x hx).ne'
  have h1 := ((D.hasDerivAt_ρ x hx).div_const 2).mul
    ((((D.hasDerivAt_h x hx).pow 2).const_sub 1).add ((D.hasDerivAt_p x hx).pow 2))
  refine h1.congr_deriv ?_
  simp only [energy, momentum, scalarCurvature, Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

variable {D}

theorem deriv_misnerSharp_nonneg (hE : D.DominantEnergy) (hU : D.Untrapped) {x : ℝ}
    (hx : D.a ≤ x) :
    0 ≤ D.e x * (4 * π * D.ρ x ^ 2 * (D.energy x * D.h x - D.momentum x * D.p x)) := by
  have h1 : D.momentum x * D.p x ≤ D.energy x * D.h x :=
    calc D.momentum x * D.p x ≤ |D.momentum x| * |D.p x| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ D.energy x * D.h x :=
          mul_le_mul (hE x hx) (hU x hx) (abs_nonneg _) ((abs_nonneg _).trans (hE x hx))
  have h2 := (D.e_pos x hx).le
  have h3 : 0 ≤ D.energy x * D.h x - D.momentum x * D.p x := sub_nonneg.2 h1
  positivity

/-- The Misner–Sharp mass does not decrease outwards. -/
theorem monotoneOn_misnerSharp (hE : D.DominantEnergy) (hU : D.Untrapped) :
    MonotoneOn D.misnerSharp (Ici D.a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (D.hasDerivAt_misnerSharp hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (D.hasDerivAt_misnerSharp (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(D.hasDerivAt_misnerSharp (le_of_lt hx)).deriv]
    exact deriv_misnerSharp_nonneg hE hU (le_of_lt hx)

theorem misnerSharp_boundary (hB : D.HorizonBoundary) :
    D.misnerSharp D.a = D.ρ D.a / 2 := by
  have h : D.h D.a ^ 2 = D.p D.a ^ 2 := (sq_eq_sq_iff_abs_eq_abs _ _).2 hB
  rw [misnerSharp, h]
  ring

theorem tendsto_misnerSharp {M : ℝ} (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) :
    Tendsto D.misnerSharp atTop (𝓝 M) := by
  have h := hM.add (hK.div_const 2)
  rw [zero_div, add_zero] at h
  refine h.congr fun x => ?_
  simp only [hawking, misnerSharp]
  ring

theorem misnerSharp_le_mass (hE : D.DominantEnergy) (hU : D.Untrapped) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) {x : ℝ} (hx : D.a ≤ x) :
    D.misnerSharp x ≤ M :=
  ge_of_tendsto (tendsto_misnerSharp hM hK) ((eventually_ge_atTop x).mono fun _ hy =>
    monotoneOn_misnerSharp hE hU hx (hx.trans hy) hy)

/-- **Spacetime Penrose inequality in spherical symmetry**, with `K ≠ 0` allowed:
`√(A / 16π) ≤ M` for the area `A` of the apparent horizon. -/
theorem penrose (hE : D.DominantEnergy) (hU : D.Untrapped) (hB : D.HorizonBoundary) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) : penroseMass (D.area D.a) ≤ M := by
  rw [area, penroseMass_sphere (D.ρ_pos _ le_rfl).le, ← misnerSharp_boundary hB]
  exact misnerSharp_le_mass hE hU hM hK le_rfl

/-- Equality case: if `M = √(A / 16π)`, every sphere has mass `M`, and `μ h = J p` outside
the horizon. -/
theorem rigidity (hE : D.DominantEnergy) (hU : D.Untrapped) (hB : D.HorizonBoundary) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) (hEq : penroseMass (D.area D.a) = M) :
    (∀ x, D.a ≤ x → D.misnerSharp x = M) ∧
      ∀ x, D.a < x → D.energy x * D.h x = D.momentum x * D.p x := by
  have h0 : D.misnerSharp D.a = M := by
    rw [misnerSharp_boundary hB, ← hEq, area, penroseMass_sphere (D.ρ_pos _ le_rfl).le]
  have h1 : ∀ x, D.a ≤ x → D.misnerSharp x = M := fun x hx =>
    le_antisymm (misnerSharp_le_mass hE hU hM hK hx)
      (h0 ▸ monotoneOn_misnerSharp hE hU self_mem_Ici hx hx)
  refine ⟨h1, fun x hx => ?_⟩
  have h2 : HasDerivAt D.misnerSharp 0 x :=
    (hasDerivAt_const x M).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => h1 y (le_of_lt hy))
  have h3 := (D.hasDerivAt_misnerSharp hx.le).unique h2
  have he := (D.e_pos x hx.le).ne'
  have hρ := (D.ρ_pos x hx.le).ne'
  have hπ := pi_ne_zero
  have h4 : D.energy x * D.h x - D.momentum x * D.p x = 0 := by
    simpa [he, hρ, hπ] using h3
  linarith

/-- **Riemannian case** (`K = 0`): nonnegative scalar curvature, a minimal inner boundary and
no minimal or inward mean-curved spheres outside give `√(A / 16π) ≤ M`. -/
theorem penrose_timeSymmetric (hp : D.p = 0) (hp' : D.p' = 0) (hκ : D.κ = 0)
    (hR : ∀ x, D.a ≤ x → 0 ≤ D.scalarCurvature x) (hh : ∀ x, D.a ≤ x → 0 ≤ D.h x)
    (hmin : D.h D.a = 0) {M : ℝ} (hM : D.HasADMMass M) : penroseMass (D.area D.a) ≤ M := by
  refine penrose (fun x hx => ?_) (fun x hx => ?_) ?_ hM ?_
  · have h := hR x hx
    simp only [momentum, energy, hp, hp', hκ, Pi.zero_apply]
    simp only [zero_div, sub_zero, mul_zero, zero_mul, abs_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · simpa [hp] using hh x hx
  · simp [HorizonBoundary, hp, hmin]
  · simp [ExtrinsicDecay, hp]

end SphericalData

end Penrose

end
