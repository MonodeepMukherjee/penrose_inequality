/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Penrose inequality with a cosmological constant, in spherical symmetry

Spherically symmetric data `(g, K)` as in `PenroseInequality.Spherical`, with `K ≠ 0` allowed.
`energy` is defined by the Hamiltonian constraint *without* `Λ`, so it is the matter density
plus `Λ / 8π`, and the dominant energy condition on the matter is `|J| ≤ μ - Λ / 8π`.

The mass function is `m_Λ = m - Λ ρ³ / 6`, with `m` the Misner–Sharp mass. **The mass at
infinity is defined here as the limit of `m_Λ`**; it is not compared with a flux integral.
If `m_Λ → M` then `M ≥ (ρ_a / 2) (1 - Λ ρ_a² / 3)`, `ρ_a` the area radius of the horizon.

* For `Λ < 0` this is the asymptotically anti-de Sitter inequality in spherical symmetry. It is
  sharp for every `Λ ≤ 0` and every horizon radius (`exists_sharp`, with `K ≠ 0`). In that
  example the metric is flat or hyperbolic and `ρ p² = 2 M` does not decay, so the mass comes
  from `K` alone: the limit of `(ρ / 2) (1 - h²) - Λ ρ³ / 6` is `0`, not `M`.
* For `Λ > 0` the hypotheses cannot hold on an end with `ρ → ∞`
  (`not_tendsto_radius_of_pos`), so the statement has content only when `ρ` stays bounded.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology

namespace SphericalData

variable (D : SphericalData) (Λ : ℝ)

/-- Dominant energy condition for the matter when the cosmological constant is `Λ`:
`|J| ≤ μ - Λ / 8π`. -/
def DominantEnergyLambda : Prop :=
  ∀ x, D.a ≤ x → |D.momentum x| ≤ D.energy x - Λ / (8 * π)

/-- Misner–Sharp mass with cosmological constant, `m - Λ ρ³ / 6`. -/
noncomputable def massLambda (x : ℝ) : ℝ := D.misnerSharp x - Λ * D.ρ x ^ 3 / 6

/-- `M` is the mass at infinity. This is a definition: the limit of `massLambda`. -/
def HasMassLambda (M : ℝ) : Prop := Tendsto (D.massLambda Λ) atTop (𝓝 M)

/-- For `Λ = 0` the mass function is the Misner–Sharp mass. -/
theorem massLambda_zero : D.massLambda 0 = D.misnerSharp := by
  funext x
  simp [massLambda]

/-- First law with `Λ`: `∂ₛ m_Λ = 4π ρ² ((μ - Λ / 8π) h - J p)`. -/
theorem hasDerivAt_massLambda {x : ℝ} (hx : D.a ≤ x) :
    HasDerivAt (D.massLambda Λ) (D.e x * (4 * π * D.ρ x ^ 2 *
      ((D.energy x - Λ / (8 * π)) * D.h x - D.momentum x * D.p x))) x := by
  have h1 := (D.hasDerivAt_misnerSharp hx).sub
    ((((D.hasDerivAt_ρ x hx).pow 3).const_mul Λ).div_const 6)
  refine h1.congr_deriv ?_
  have hπ := pi_ne_zero
  field_simp
  ring

variable {D Λ}

theorem deriv_massLambda_nonneg (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped) {x : ℝ}
    (hx : D.a ≤ x) :
    0 ≤ D.e x * (4 * π * D.ρ x ^ 2 *
      ((D.energy x - Λ / (8 * π)) * D.h x - D.momentum x * D.p x)) := by
  have h1 : D.momentum x * D.p x ≤ (D.energy x - Λ / (8 * π)) * D.h x :=
    calc D.momentum x * D.p x ≤ |D.momentum x| * |D.p x| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ _ := mul_le_mul (hE x hx) (hU x hx) (abs_nonneg _) ((abs_nonneg _).trans (hE x hx))
  have h2 := (D.e_pos x hx).le
  have h3 := sub_nonneg.2 h1
  positivity

/-- `m_Λ` does not decrease outwards. -/
theorem monotoneOn_massLambda (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped) :
    MonotoneOn (D.massLambda Λ) (Ici D.a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (D.hasDerivAt_massLambda Λ hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (D.hasDerivAt_massLambda Λ (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(D.hasDerivAt_massLambda Λ (le_of_lt hx)).deriv]
    exact deriv_massLambda_nonneg hE hU (le_of_lt hx)

theorem massLambda_boundary (hB : D.HorizonBoundary) :
    D.massLambda Λ D.a = D.ρ D.a / 2 * (1 - Λ * D.ρ D.a ^ 2 / 3) := by
  rw [massLambda, misnerSharp_boundary hB]
  ring

theorem massLambda_le_mass (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped) {M : ℝ}
    (hM : D.HasMassLambda Λ M) {x : ℝ} (hx : D.a ≤ x) : D.massLambda Λ x ≤ M :=
  ge_of_tendsto hM ((eventually_ge_atTop x).mono fun _ hy =>
    monotoneOn_massLambda hE hU hx (hx.trans hy) hy)

/-- **Penrose inequality with cosmological constant in spherical symmetry**, `K ≠ 0` allowed:
`(ρ_a / 2) (1 - Λ ρ_a² / 3) ≤ M`, with `M` the limit of `m_Λ`. -/
theorem penrose_lambda (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) {M : ℝ} (hM : D.HasMassLambda Λ M) :
    D.ρ D.a / 2 * (1 - Λ * D.ρ D.a ^ 2 / 3) ≤ M := by
  rw [← massLambda_boundary hB]
  exact massLambda_le_mass hE hU hM le_rfl

/-- The same in terms of the horizon area `A`: `√(A / 16π) (1 - Λ A / 12π) ≤ M`. -/
theorem penrose_lambda_area (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) {M : ℝ} (hM : D.HasMassLambda Λ M) :
    penroseMass (D.area D.a) * (1 - Λ * D.area D.a / (12 * π)) ≤ M := by
  have h : Λ * D.area D.a / (12 * π) = Λ * D.ρ D.a ^ 2 / 3 := by
    have hπ := pi_ne_zero
    rw [area]
    field_simp
    ring
  rw [h, area, penroseMass_sphere (D.ρ_pos _ le_rfl).le]
  exact penrose_lambda hE hU hB hM

/-- Equality case: `m_Λ` is constant, equal to `M`, and `(μ - Λ / 8π) h = J p` outside the
horizon. -/
theorem rigidity_lambda (hE : D.DominantEnergyLambda Λ) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) {M : ℝ} (hM : D.HasMassLambda Λ M)
    (hEq : D.ρ D.a / 2 * (1 - Λ * D.ρ D.a ^ 2 / 3) = M) :
    (∀ x, D.a ≤ x → D.massLambda Λ x = M) ∧
      ∀ x, D.a < x → (D.energy x - Λ / (8 * π)) * D.h x = D.momentum x * D.p x := by
  have h0 : D.massLambda Λ D.a = M := (massLambda_boundary hB).trans hEq
  have h1 : ∀ x, D.a ≤ x → D.massLambda Λ x = M := fun x hx =>
    le_antisymm (massLambda_le_mass hE hU hM hx)
      (h0 ▸ monotoneOn_massLambda hE hU self_mem_Ici hx hx)
  refine ⟨h1, fun x hx => ?_⟩
  have h2 : HasDerivAt (D.massLambda Λ) 0 x :=
    (hasDerivAt_const x M).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => h1 y (le_of_lt hy))
  have h3 := (D.hasDerivAt_massLambda Λ hx.le).unique h2
  have he := (D.e_pos x hx.le).ne'
  have hc : 4 * π * D.ρ x ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero pi_ne_zero) (pow_ne_zero 2 (D.ρ_pos x hx.le).ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left he)).resolve_left hc)

/-- An untrapped sphere has `m_Λ ≤ (ρ / 2) (1 - Λ ρ² / 3)`. -/
theorem massLambda_le_of_untrapped (hU : D.Untrapped) {x : ℝ} (hx : D.a ≤ x) :
    D.massLambda Λ x ≤ D.ρ x / 2 * (1 - Λ * D.ρ x ^ 2 / 3) := by
  have h1 : D.p x ^ 2 ≤ D.h x ^ 2 := sq_le_sq.2 ((hU x hx).trans (le_abs_self _))
  have h2 := mul_le_mul_of_nonneg_left h1 (D.ρ_pos x hx).le
  rw [massLambda, misnerSharp]
  linarith

/-- For `Λ > 0` the energy condition and the absence of trapped spheres are incompatible with
`ρ → ∞`: `penrose_lambda` then says nothing about an end of infinite area radius. -/
theorem not_tendsto_radius_of_pos (hΛ : 0 < Λ) (hE : D.DominantEnergyLambda Λ)
    (hU : D.Untrapped) : ¬ Tendsto D.ρ atTop atTop := by
  intro hρ
  obtain ⟨x, h1, h2, hx⟩ := ((hρ.eventually_ge_atTop (1 + 6 / Λ)).and
    ((hρ.eventually_ge_atTop (1 - 2 * D.massLambda Λ D.a)).and
      (eventually_ge_atTop D.a))).exists
  have h3 := (monotoneOn_massLambda hE hU self_mem_Ici hx hx).trans
    (massLambda_le_of_untrapped hU hx)
  have h4 : 0 < 6 / Λ := by positivity
  have h5 : 6 / Λ ≤ D.ρ x ^ 2 := by nlinarith
  have h6 : 6 ≤ Λ * D.ρ x ^ 2 := by rwa [div_le_iff₀' hΛ] at h5
  have h7 := mul_le_mul_of_nonneg_left h6 (D.ρ_pos x hx).le
  linarith

/-- A slice of Schwarzschild–anti-de Sitter with `K ≠ 0` and horizon radius `a`:
`ρ = x`, `h = √(1 - Λ x² / 3)`, `p = √(2 M / x)`, `M = (a / 2) (1 - Λ a² / 3)`. -/
noncomputable def adsSlice (Λ a : ℝ) (hΛ : Λ ≤ 0) (ha : 0 < a) : SphericalData where
  a := a
  e x := (√(1 - Λ * x ^ 2 / 3))⁻¹
  ρ x := x
  h x := √(1 - Λ * x ^ 2 / 3)
  h' x := -(Λ * x / 3)
  p x := √(a * (1 - Λ * a ^ 2 / 3) / x)
  p' x := -(√(1 - Λ * x ^ 2 / 3) * √(a * (1 - Λ * a ^ 2 / 3) / x) / (2 * x))
  κ x := -(√(a * (1 - Λ * a ^ 2 / 3) / x) / (2 * x))
  e_pos x _ := inv_pos.2 (sqrt_pos.2 (by nlinarith [sq_nonneg x]))
  ρ_pos _ hx := ha.trans_le hx
  hasDerivAt_ρ x _ := by
    have h : 0 < √(1 - Λ * x ^ 2 / 3) := sqrt_pos.2 (by nlinarith [sq_nonneg x])
    rw [inv_mul_cancel₀ h.ne']
    exact hasDerivAt_id x
  hasDerivAt_h x _ := by
    have h : 0 < 1 - Λ * x ^ 2 / 3 := by nlinarith [sq_nonneg x]
    have h1 := ((((hasDerivAt_pow 2 x).const_mul Λ).div_const 3).const_sub 1).sqrt h.ne'
    refine h1.congr_deriv ?_
    have h2 := (sqrt_pos.2 h).ne'
    field_simp
    norm_num
  hasDerivAt_p x hx := by
    have hx0 : 0 < x := ha.trans_le hx
    have h : 0 < √(1 - Λ * x ^ 2 / 3) := sqrt_pos.2 (by nlinarith [sq_nonneg x])
    have hc : 0 < a * (1 - Λ * a ^ 2 / 3) := mul_pos ha (by nlinarith [sq_nonneg a])
    generalize a * (1 - Λ * a ^ 2 / 3) = c at hc
    have hq : 0 < c / x := by positivity
    have h1 := ((hasDerivAt_inv hx0.ne').const_mul c).sqrt (by positivity)
    simp only [← div_eq_mul_inv] at h1
    refine h1.congr_deriv ?_
    have h2 := (sqrt_pos.2 hq).ne'
    have h3 : √(c / x) ^ 2 = c / x := sq_sqrt hq.le
    generalize √(1 - Λ * x ^ 2 / 3) = b at h
    have hb := h.ne'
    rw [show b⁻¹ * -(b * √(c / x) / (2 * x)) = -(√(c / x) / (2 * x)) by field_simp,
      div_eq_iff (by positivity)]
    rw [show -(√(c / x) / (2 * x)) * (2 * √(c / x)) = -(√(c / x) ^ 2 / x) by field_simp, h3]
    field_simp

section AdsSlice

variable {a : ℝ} (hΛ : Λ ≤ 0) (ha : 0 < a)
include hΛ ha

theorem adsSlice_h_sq (x : ℝ) : (adsSlice Λ a hΛ ha).h x ^ 2 = 1 - Λ * x ^ 2 / 3 :=
  sq_sqrt (by nlinarith [sq_nonneg x])

theorem adsSlice_p_sq {x : ℝ} (hx : a ≤ x) :
    (adsSlice Λ a hΛ ha).p x ^ 2 = a * (1 - Λ * a ^ 2 / 3) / x :=
  sq_sqrt (div_nonneg (mul_nonneg ha.le (by nlinarith [sq_nonneg a])) (ha.le.trans hx))

/-- The slice is vacuum: `μ = Λ / 8π`. -/
theorem adsSlice_energy {x : ℝ} (hx : a ≤ x) :
    (adsSlice Λ a hΛ ha).energy x = Λ / (8 * π) := by
  have hx0 : x ≠ 0 := (ha.trans_le hx).ne'
  have hπ := pi_ne_zero
  have hκ : (adsSlice Λ a hΛ ha).κ x = -((adsSlice Λ a hΛ ha).p x / (2 * x)) := rfl
  have hρ : (adsSlice Λ a hΛ ha).ρ x = x := rfl
  have hh' : (adsSlice Λ a hΛ ha).h' x = -(Λ * x / 3) := rfl
  rw [energy, scalarCurvature, adsSlice_h_sq hΛ ha, hκ, hρ, hh']
  field_simp
  ring

/-- The slice is vacuum: `J = 0`. -/
theorem adsSlice_momentum {x : ℝ} (hx : a ≤ x) : (adsSlice Λ a hΛ ha).momentum x = 0 := by
  have hx0 : x ≠ 0 := (ha.trans_le hx).ne'
  have hκ : (adsSlice Λ a hΛ ha).κ x = -((adsSlice Λ a hΛ ha).p x / (2 * x)) := rfl
  have hρ : (adsSlice Λ a hΛ ha).ρ x = x := rfl
  have hp' : (adsSlice Λ a hΛ ha).p' x
    = -((adsSlice Λ a hΛ ha).h x * (adsSlice Λ a hΛ ha).p x / (2 * x)) := rfl
  rw [momentum, hκ, hρ, hp']
  field_simp
  ring

theorem adsSlice_massLambda {x : ℝ} (hx : a ≤ x) :
    (adsSlice Λ a hΛ ha).massLambda Λ x = a / 2 * (1 - Λ * a ^ 2 / 3) := by
  have hx0 : x ≠ 0 := (ha.trans_le hx).ne'
  have hρ : (adsSlice Λ a hΛ ha).ρ x = x := rfl
  rw [massLambda, misnerSharp, adsSlice_h_sq hΛ ha, adsSlice_p_sq hΛ ha hx, hρ]
  field_simp
  ring

/-- **Sharpness.** For every `Λ ≤ 0` and every `a > 0` there are data with `K ≠ 0`, horizon
radius `a` and `ρ → ∞` that satisfy all hypotheses of `penrose_lambda` with equality. -/
theorem exists_sharp : ∃ D : SphericalData, D.DominantEnergyLambda Λ ∧ D.Untrapped ∧
    D.HorizonBoundary ∧ Tendsto D.ρ atTop atTop ∧ D.ρ D.a = a ∧ (∀ x, D.a ≤ x → D.p x ≠ 0) ∧
    D.HasMassLambda Λ (D.ρ D.a / 2 * (1 - Λ * D.ρ D.a ^ 2 / 3)) := by
  refine ⟨adsSlice Λ a hΛ ha, fun x hx => ?_, fun x hx => ?_, ?_, tendsto_id, rfl,
    fun x hx => ?_, ?_⟩
  · rw [adsSlice_momentum hΛ ha hx, adsSlice_energy hΛ ha hx, abs_zero, sub_self]
  · have hx' : a ≤ x := hx
    have hx0 : 0 < x := ha.trans_le hx'
    refine abs_le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [adsSlice_h_sq hΛ ha, adsSlice_p_sq hΛ ha hx, div_le_iff₀ hx0]
    have h1 : a ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ha.le hx' 3
    nlinarith [mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 hΛ)]
  · refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
    change (adsSlice Λ a hΛ ha).h a ^ 2 = (adsSlice Λ a hΛ ha).p a ^ 2
    rw [adsSlice_h_sq hΛ ha, adsSlice_p_sq hΛ ha le_rfl]
    field_simp
  · have hx0 : 0 < x := ha.trans_le hx
    exact (sqrt_pos.2 (div_pos (mul_pos ha (by nlinarith [sq_nonneg a])) hx0)).ne'
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop a).mono fun x hx =>
      (adsSlice_massLambda hΛ ha hx).symm)

end AdsSlice

end SphericalData

end Penrose

end
