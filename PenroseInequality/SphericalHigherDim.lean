/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The spacetime Penrose inequality in spherical symmetry, in every dimension `n ≥ 3`

Initial data `(g, K)` on `[a, ∞) × S^(n-1)`:

* `g = e(x)² dx² + ρ(x)² dΩ²`, with unit radial derivative `∂ₛ = e⁻¹ ∂ₓ` and `h = ∂ₛ ρ`;
* `K` has eigenvalue `κ` in the radial direction (once) and `p / ρ` along the sphere
  (`n - 1` times).

The profiles `e, ρ, h, h', p, p', κ` are those of `SphericalData`; only the constraint
equations, the mass and the area see the dimension. The energy density `μ` and the radial
momentum density `J` are *defined* by `16π μ = R + (tr K)² - |K|²` and `8π J = div (K - tr K g)`,
with the warped product formulas for `R` and the divergence taken as definitions.

**Normalization of the mass.** `M` is the mass in the geometric normalization, for which the
Riemannian Schwarzschild metric is `(1 + M / (2 r^(n-2)))^(4/(n-2)) δ`, and the inequality is
`(1/2) (A / ω)^((n-2)/(n-1)) ≤ M` with `ω` the area of the unit sphere. The physical energy
with `G = 1` is `(n-1) ω / (8π) * M`, see `physicalMass`; the two agree exactly when `n = 3`.
As in `Spherical.lean`, the ADM mass is defined as the limit of the Hawking masses of the
spheres; its equality with the flux integral at infinity is not formalized.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology

/-- Area `2 π^(n/2) / Γ(n/2)` of the unit sphere `S^(n-1)` in `ℝⁿ`. -/
noncomputable def unitSphereArea (n : ℕ) : ℝ := 2 * π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)

theorem unitSphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < unitSphereArea n := by
  have h : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have := Gamma_pos_of_pos h
  unfold unitSphereArea
  positivity

theorem unitSphereArea_three : unitSphereArea 3 = 4 * π := by
  have h1 : ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  have h2 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [unitSphereArea, h1, Gamma_add_one (by norm_num), Gamma_one_half_eq,
    rpow_add pi_pos, rpow_one, ← sqrt_eq_rpow]
  field_simp
  norm_num

/-- Spherically symmetric initial data on `[a, ∞) × S^(n-1)`, `n ≥ 3`. -/
structure SphericalDataDim (n : ℕ) extends SphericalData where
  three_le : 3 ≤ n

namespace SphericalDataDim

variable {n : ℕ} (D : SphericalDataDim n)

/-- Scalar curvature of `ds² + ρ² dΩ²` in dimension `n`. -/
noncomputable def scalarCurvature (x : ℝ) : ℝ :=
  ((n : ℝ) - 1) / D.ρ x ^ 2 * (((n : ℝ) - 2) * (1 - D.h x ^ 2) - 2 * D.ρ x * D.h' x)

/-- `16π μ = R + (tr K)² - |K|²`, the Hamiltonian constraint. -/
noncomputable def energy (x : ℝ) : ℝ :=
  (D.scalarCurvature x + (D.κ x + ((n : ℝ) - 1) * (D.p x / D.ρ x)) ^ 2
    - (D.κ x ^ 2 + ((n : ℝ) - 1) * (D.p x / D.ρ x) ^ 2)) / (16 * π)

/-- `8π J = div (K - (tr K) g)` in the radial direction, the momentum constraint. With
`k = p / ρ` it is `(n-1) (h / ρ) (κ - k) - (n-1) ∂ₛ k`. -/
noncomputable def momentum (x : ℝ) : ℝ :=
  (((n : ℝ) - 1) * (D.h x / D.ρ x) * (D.κ x - D.p x / D.ρ x)
    - ((n : ℝ) - 1) * ((D.p' x * D.ρ x - D.p x * D.h x) / D.ρ x ^ 2)) / (8 * π)

/-- Misner–Sharp mass `ρ^(n-2) / 2 (1 - h² + p²)`, in the geometric normalization. -/
noncomputable def misnerSharp (x : ℝ) : ℝ :=
  D.ρ x ^ (n - 2) / 2 * (1 - D.h x ^ 2 + D.p x ^ 2)

/-- Riemannian Hawking mass `ρ^(n-2) / 2 (1 - h²)`, in the geometric normalization. -/
noncomputable def hawking (x : ℝ) : ℝ := D.ρ x ^ (n - 2) / 2 * (1 - D.h x ^ 2)

/-- Area of the sphere at `x`. -/
noncomputable def area (x : ℝ) : ℝ := unitSphereArea n * D.ρ x ^ (n - 1)

/-- Misner–Sharp mass in the physical normalization with `G = 1`. -/
noncomputable def physicalMass (x : ℝ) : ℝ :=
  ((n : ℝ) - 1) * unitSphereArea n / (8 * π) * D.misnerSharp x

/-- Dominant energy condition `|J| ≤ μ`. -/
def DominantEnergy : Prop := ∀ x, D.a ≤ x → |D.momentum x| ≤ D.energy x

/-- `M` is the ADM mass: the limit of the Riemannian Hawking masses of the spheres. -/
def HasADMMass (M : ℝ) : Prop := Tendsto D.hawking atTop (𝓝 M)

/-- Decay of `K` used to compare the two masses at infinity: `ρ^(n-2) p² → 0`, which holds
when `K = O(ρ^(-q))` with `q > n / 2`. -/
def ExtrinsicDecay : Prop := Tendsto (fun x => D.ρ x ^ (n - 2) * D.p x ^ 2) atTop (𝓝 0)

/-! ### Reduction to `Spherical.lean` for `n = 3` -/

section Three

variable (D : SphericalDataDim 3)

theorem energy_three : D.energy = D.toSphericalData.energy := by
  funext x
  simp only [energy, scalarCurvature, SphericalData.energy, SphericalData.scalarCurvature]
  norm_num

theorem momentum_three : D.momentum = D.toSphericalData.momentum := by
  funext x
  simp only [momentum, SphericalData.momentum]
  norm_num

theorem misnerSharp_three : D.misnerSharp = D.toSphericalData.misnerSharp := by
  funext x
  simp [misnerSharp, SphericalData.misnerSharp]

theorem hawking_three : D.hawking = D.toSphericalData.hawking := by
  funext x
  simp [hawking, SphericalData.hawking]

theorem area_three : D.area = D.toSphericalData.area := by
  funext x
  simp [area, SphericalData.area, unitSphereArea_three]

theorem physicalMass_three : D.physicalMass = D.misnerSharp := by
  funext x
  have := pi_ne_zero
  rw [physicalMass, unitSphereArea_three]
  push_cast
  field_simp
  ring

end Three

/-! ### The first law and monotonicity -/

/-- The first law `∂ₛ m = 8π / (n-1) ρ^(n-1) (μ h - J p)`, from the two constraints. -/
theorem hasDerivAt_misnerSharp {x : ℝ} (hx : D.a ≤ x) :
    HasDerivAt D.misnerSharp
      (D.e x * (8 * π / ((n : ℝ) - 1) * D.ρ x ^ (n - 1)
        * (D.energy x * D.h x - D.momentum x * D.p x))) x := by
  have hρ := (D.ρ_pos x hx).ne'
  have h1 := (((D.hasDerivAt_ρ x hx).pow (n - 2)).div_const 2).mul
    ((((D.hasDerivAt_h x hx).pow 2).const_sub 1).add ((D.hasDerivAt_p x hx).pow 2))
  refine h1.congr_deriv ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' D.three_le
  have e1 : k + 3 - 2 = k + 1 := by lia
  have e2 : k + 3 - 1 = k + 2 := by lia
  have hk : (k : ℝ) + 3 - 1 ≠ 0 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  simp only [energy, momentum, scalarCurvature, Pi.add_apply, Pi.pow_apply, e1, e2,
    Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- In the physical normalization the first law is `∂ₛ m = A (μ h - J p)` in every dimension. -/
theorem hasDerivAt_physicalMass {x : ℝ} (hx : D.a ≤ x) :
    HasDerivAt D.physicalMass
      (D.e x * (D.area x * (D.energy x * D.h x - D.momentum x * D.p x))) x := by
  refine ((D.hasDerivAt_misnerSharp hx).const_mul _).congr_deriv ?_
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast D.three_le
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have := pi_ne_zero
  rw [area]
  field_simp

variable {D}

theorem flux_nonneg (hE : D.DominantEnergy) (hU : D.Untrapped) {x : ℝ} (hx : D.a ≤ x) :
    0 ≤ D.energy x * D.h x - D.momentum x * D.p x :=
  sub_nonneg.2 <| calc
    D.momentum x * D.p x ≤ |D.momentum x| * |D.p x| := by
      rw [← abs_mul]
      exact le_abs_self _
    _ ≤ D.energy x * D.h x :=
      mul_le_mul (hE x hx) (hU x hx) (abs_nonneg _) ((abs_nonneg _).trans (hE x hx))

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
    have hx' : D.a ≤ x := le_of_lt hx
    rw [(D.hasDerivAt_misnerSharp hx').deriv]
    have h1 : (3 : ℝ) ≤ n := by exact_mod_cast D.three_le
    have h2 : 0 < (n : ℝ) - 1 := by linarith
    have h3 := flux_nonneg hE hU hx'
    have h4 := D.ρ_pos x hx'
    have h5 := D.e_pos x hx'
    positivity

theorem misnerSharp_boundary (hB : D.HorizonBoundary) :
    D.misnerSharp D.a = D.ρ D.a ^ (n - 2) / 2 := by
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

/-- **Penrose inequality in spherical symmetry, dimension `n ≥ 3`**, in terms of the area
radius of the horizon: `ρ^(n-2) / 2 ≤ M`. -/
theorem penrose_radius (hE : D.DominantEnergy) (hU : D.Untrapped) (hB : D.HorizonBoundary)
    {M : ℝ} (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) : D.ρ D.a ^ (n - 2) / 2 ≤ M :=
  misnerSharp_boundary hB ▸ misnerSharp_le_mass hE hU hM hK le_rfl

theorem area_rpow {x : ℝ} (hx : D.a ≤ x) :
    (D.area x / unitSphereArea n) ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) = D.ρ x ^ (n - 2) := by
  have hρ := (D.ρ_pos x hx).le
  have hn := D.three_le
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
  have c1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by lia)]; simp
  have c2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by lia)]; simp
  rw [area, mul_div_cancel_left₀ _ (unitSphereArea_pos (by lia)).ne', ← rpow_natCast,
    ← rpow_mul hρ, c1, mul_div_cancel₀ _ h2, ← c2, rpow_natCast]

/-- **Penrose inequality in spherical symmetry, dimension `n ≥ 3`**, `K ≠ 0` allowed:
`(1/2) (A / ω)^((n-2)/(n-1)) ≤ M` for the area `A` of the apparent horizon. -/
theorem penrose (hE : D.DominantEnergy) (hU : D.Untrapped) (hB : D.HorizonBoundary) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) :
    1 / 2 * (D.area D.a / unitSphereArea n) ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) ≤ M := by
  rw [area_rpow le_rfl]
  linarith [penrose_radius hE hU hB hM hK]

/-- Equality case: if `M = ρ^(n-2) / 2` at the horizon, every sphere has mass `M`, and
`μ h = J p` outside the horizon. -/
theorem rigidity (hE : D.DominantEnergy) (hU : D.Untrapped) (hB : D.HorizonBoundary) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) (hEq : D.ρ D.a ^ (n - 2) / 2 = M) :
    (∀ x, D.a ≤ x → D.misnerSharp x = M) ∧
      ∀ x, D.a < x → D.energy x * D.h x = D.momentum x * D.p x := by
  have h0 : D.misnerSharp D.a = M := by rw [misnerSharp_boundary hB, hEq]
  have h1 : ∀ x, D.a ≤ x → D.misnerSharp x = M := fun x hx =>
    le_antisymm (misnerSharp_le_mass hE hU hM hK hx)
      (h0 ▸ monotoneOn_misnerSharp hE hU self_mem_Ici hx hx)
  refine ⟨h1, fun x hx => ?_⟩
  have h2 : HasDerivAt D.misnerSharp 0 x :=
    (hasDerivAt_const x M).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => h1 y (le_of_lt hy))
  have h3 := (D.hasDerivAt_misnerSharp hx.le).unique h2
  have he := D.e_pos x hx.le
  have hρ := D.ρ_pos x hx.le
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast D.three_le
  have hn' : 0 < (n : ℝ) - 1 := by linarith
  have hc : 0 < 8 * π / ((n : ℝ) - 1) * D.ρ x ^ (n - 1) := by positivity
  have h4 := (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left he.ne')).resolve_left hc.ne'
  linarith

/-! ### Sharpness: the Schwarzschild–Tangherlini slice -/

theorem hasDerivAt_div_pow (a : ℝ) (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y => (a / y) ^ k) (-(k * (a / x) ^ k / x)) x := by
  have h := (((hasDerivAt_id x).inv hx).const_mul a).pow k
  rcases k with _ | k
  · simpa using hasDerivAt_const x (1 : ℝ)
  refine (h.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · simp only [id, Pi.inv_apply, Nat.add_sub_cancel, pow_succ (a / x)]
    rw [← div_eq_mul_inv]
    field_simp

/-- The time symmetric Schwarzschild–Tangherlini slice in isotropic coordinates, from the
horizon `x = a` outwards: conformal factor `(1 + (a / x)^(n-2))^(4/(n-2))`, `K = 0`. -/
noncomputable def schwarzschild (n : ℕ) (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    SphericalDataDim n where
  a := a
  e x := (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ))
  ρ x := x * (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ))
  h x := (1 - (a / x) ^ (n - 2)) / (1 + (a / x) ^ (n - 2))
  h' x := 2 * ((n - 2 : ℕ) : ℝ) * (a / x) ^ (n - 2) / (x * (1 + (a / x) ^ (n - 2)) ^ 2) /
    (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ))
  p := 0
  p' := 0
  κ := 0
  three_le := hn
  e_pos x hx := by
    have : 0 < x := ha.trans_le hx
    positivity
  ρ_pos x hx := by
    have : 0 < x := ha.trans_le hx
    positivity
  hasDerivAt_ρ x hx := by
    have h0 : 0 < x := ha.trans_le hx
    have hk : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
    have hψ : 0 < 1 + (a / x) ^ (n - 2) := by positivity
    have h1 := (hasDerivAt_div_pow a (n - 2) h0.ne').const_add 1
    refine ((hasDerivAt_id x).mul (h1.rpow_const (p := 2 / ((n - 2 : ℕ) : ℝ))
      (.inl hψ.ne'))).congr_deriv ?_
    rw [rpow_sub_one hψ.ne']
    simp only [id]
    field_simp
    ring
  hasDerivAt_h x hx := by
    have h0 : 0 < x := ha.trans_le hx
    have hψ : 0 < 1 + (a / x) ^ (n - 2) := by positivity
    have h1 := hasDerivAt_div_pow a (n - 2) h0.ne'
    have h2 : 0 < (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ)) := by positivity
    refine ((h1.const_sub 1).div (h1.const_add 1) hψ.ne').congr_deriv ?_
    rw [mul_div_cancel₀ _ h2.ne']
    field_simp
    ring
  hasDerivAt_p x _ := by simp

section Schwarzschild

variable (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a)

theorem schwarzschild_ρ_pow {x : ℝ} (hx : 0 < x) :
    (schwarzschild n hn ha).ρ x ^ (n - 2) = x ^ (n - 2) * (1 + (a / x) ^ (n - 2)) ^ 2 := by
  have hk : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hψ : 0 ≤ 1 + (a / x) ^ (n - 2) := by positivity
  change (x * (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ))) ^ (n - 2) = _
  rw [mul_pow, ← rpow_natCast (_ ^ (2 / _)), ← rpow_mul hψ, div_mul_cancel₀ _ hk]
  norm_num

theorem schwarzschild_scalarCurvature {x : ℝ} (hx : 0 < x) :
    (schwarzschild n hn ha).scalarCurvature x = 0 := by
  have hψ : 0 < 1 + (a / x) ^ (n - 2) := by positivity
  have h2 : 0 < (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ)) := by positivity
  have c2 : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by lia)]; simp
  rw [scalarCurvature, c2]
  refine mul_eq_zero_of_right _ ?_
  simp only [schwarzschild]
  generalize (1 + (a / x) ^ (n - 2)) ^ (2 / ((n - 2 : ℕ) : ℝ)) = w at *
  field_simp
  ring

theorem schwarzschild_hawking {x : ℝ} (hx : 0 < x) :
    (schwarzschild n hn ha).hawking x = 2 * a ^ (n - 2) := by
  have hψ : 0 < 1 + (a / x) ^ (n - 2) := by positivity
  rw [hawking, schwarzschild_ρ_pow hn ha hx]
  simp only [schwarzschild]
  have h1 : a ^ (n - 2) = x ^ (n - 2) * (a / x) ^ (n - 2) := by
    rw [← mul_pow, mul_div_cancel₀ _ hx.ne']
  rw [h1]
  field_simp
  ring

/-- The hypotheses of `penrose` are satisfiable with equality, for every `n ≥ 3` and every
positive mass: the constant in the inequality is sharp. -/
theorem penrose_sharp (hn : 3 ≤ n) {M : ℝ} (hM : 0 < M) :
    ∃ D : SphericalDataDim n, D.DominantEnergy ∧ D.Untrapped ∧ D.HorizonBoundary ∧
      D.HasADMMass M ∧ D.ExtrinsicDecay ∧
      1 / 2 * (D.area D.a / unitSphereArea n) ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) = M := by
  obtain ⟨a, ha, haM⟩ : ∃ a : ℝ, 0 < a ∧ 2 * a ^ (n - 2) = M := by
    refine ⟨(M / 2) ^ (((n - 2 : ℕ) : ℝ)⁻¹), by positivity, ?_⟩
    rw [rpow_inv_natCast_pow (by positivity) (by lia)]
    ring
  have hpos : ∀ x, (schwarzschild n hn ha).a ≤ x → 0 < x := fun x hx => ha.trans_le hx
  refine ⟨schwarzschild n hn ha, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [momentum, energy, schwarzschild_scalarCurvature hn ha (hpos x hx)]
    simp [schwarzschild]
  · have h0 := hpos x hx
    have h1 : (a / x) ^ (n - 2) ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one h0).2 hx)
    have h2 : 0 ≤ 1 - (a / x) ^ (n - 2) := sub_nonneg.2 h1
    simp only [schwarzschild, Pi.zero_apply, abs_zero]
    positivity
  · simp [SphericalData.HorizonBoundary, schwarzschild, ha.ne']
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    rw [schwarzschild_hawking hn ha hx, haM]
  · simp [ExtrinsicDecay, schwarzschild]
  · rw [area_rpow le_rfl, schwarzschild_ρ_pow hn ha (hpos _ le_rfl), ← haM]
    have : (schwarzschild n hn ha).a = a := rfl
    rw [this, div_self ha.ne']
    norm_num
    ring

end Schwarzschild

end SphericalDataDim

end Penrose

end
