/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical

/-!
# The charged spacetime Penrose inequality in spherical symmetry

Spherically symmetric data `(g, K)` as in `Spherical.lean`, with a Maxwell field and no charged
matter outside the horizon. The field is radial with constant charge `Q`, so its energy
density is `Q² / (8π ρ⁴)` and its momentum density vanishes. `Q²` may be read as the sum
of the squares of the electric and magnetic charges. The remaining matter obeys the dominant
energy condition; this is `ChargedDominantEnergy`. The Maxwell equations are not formalized:
only this resulting energy condition is assumed.

The charged mass `m + Q² / (2ρ)` does not decrease outwards, so `M ≥ ρₐ / 2 + Q² / (2ρₐ)`.
This is proved for spherical symmetry only, with `K ≠ 0` allowed. Reissner–Nordström data
attain equality.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology

namespace SphericalData

variable (D : SphericalData)

/-- The matter other than the Maxwell field of charge `Q` satisfies the dominant energy
condition: `|J| ≤ μ - Q² / (8π ρ⁴)`. -/
def ChargedDominantEnergy (Q : ℝ) : Prop :=
  ∀ x, D.a ≤ x → |D.momentum x| ≤ D.energy x - Q ^ 2 / (8 * π * D.ρ x ^ 4)

/-- Misner–Sharp mass plus the field energy `Q² / (2ρ)` outside the sphere at `x`. -/
noncomputable def chargedMass (Q x : ℝ) : ℝ := D.misnerSharp x + Q ^ 2 / (2 * D.ρ x)

/-- `∂ₛ (m + Q² / (2ρ)) = 4π ρ² ((μ - Q² / (8π ρ⁴)) h - J p)`. -/
theorem hasDerivAt_chargedMass (Q : ℝ) {x : ℝ} (hx : D.a ≤ x) :
    HasDerivAt (D.chargedMass Q)
      (D.e x * (4 * π * D.ρ x ^ 2 *
        ((D.energy x - Q ^ 2 / (8 * π * D.ρ x ^ 4)) * D.h x - D.momentum x * D.p x))) x := by
  have hρ := (D.ρ_pos x hx).ne'
  have hπ := pi_ne_zero
  have h1 := (D.hasDerivAt_misnerSharp hx).add
    ((hasDerivAt_const x (Q ^ 2)).div ((D.hasDerivAt_ρ x hx).const_mul 2)
      (mul_ne_zero two_ne_zero hρ))
  refine h1.congr_deriv ?_
  generalize D.energy x = E
  generalize D.momentum x = J
  field_simp
  ring

variable {D} {Q M : ℝ}

/-- Splitting off the field energy only strengthens the dominant energy condition. -/
theorem ChargedDominantEnergy.dominantEnergy (hE : D.ChargedDominantEnergy Q) :
    D.DominantEnergy := fun x hx => by
  have h := D.ρ_pos x hx
  have h1 : 0 ≤ Q ^ 2 / (8 * π * D.ρ x ^ 4) := by positivity
  linarith [hE x hx]

theorem deriv_chargedMass_nonneg (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped) {x : ℝ}
    (hx : D.a ≤ x) :
    0 ≤ D.e x * (4 * π * D.ρ x ^ 2 *
      ((D.energy x - Q ^ 2 / (8 * π * D.ρ x ^ 4)) * D.h x - D.momentum x * D.p x)) := by
  have h1 : D.momentum x * D.p x ≤ (D.energy x - Q ^ 2 / (8 * π * D.ρ x ^ 4)) * D.h x :=
    calc D.momentum x * D.p x ≤ |D.momentum x| * |D.p x| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ _ := mul_le_mul (hE x hx) (hU x hx) (abs_nonneg _) ((abs_nonneg _).trans (hE x hx))
  have h2 := (D.e_pos x hx).le
  have h3 := sub_nonneg.2 h1
  positivity

/-- The charged mass does not decrease outwards. -/
theorem monotoneOn_chargedMass (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped) :
    MonotoneOn (D.chargedMass Q) (Ici D.a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (D.hasDerivAt_chargedMass Q hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (D.hasDerivAt_chargedMass Q (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(D.hasDerivAt_chargedMass Q (le_of_lt hx)).deriv]
    exact deriv_chargedMass_nonneg hE hU (le_of_lt hx)

theorem chargedMass_boundary (hB : D.HorizonBoundary) :
    D.chargedMass Q D.a = D.ρ D.a / 2 + Q ^ 2 / (2 * D.ρ D.a) := by
  rw [chargedMass, misnerSharp_boundary hB]

theorem tendsto_chargedMass (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : Tendsto (D.chargedMass Q) atTop (𝓝 M) := by
  have h := (tendsto_misnerSharp hM hK).add
    ((hρ.const_mul_atTop (zero_lt_two' ℝ)).const_div_atTop (Q ^ 2))
  rwa [add_zero] at h

theorem chargedMass_le_mass (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) (hρ : Tendsto D.ρ atTop atTop) {x : ℝ}
    (hx : D.a ≤ x) : D.chargedMass Q x ≤ M :=
  ge_of_tendsto (tendsto_chargedMass hM hK hρ) ((eventually_ge_atTop x).mono fun _ hy =>
    monotoneOn_chargedMass hE hU hx (hx.trans hy) hy)

/-- **Charged spacetime Penrose inequality in spherical symmetry**, with `K ≠ 0` allowed:
`ρₐ / 2 + Q² / (2ρₐ) ≤ M` for the area radius `ρₐ` of the apparent horizon. -/
theorem penrose_charged (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : D.ρ D.a / 2 + Q ^ 2 / (2 * D.ρ D.a) ≤ M := by
  rw [← chargedMass_boundary hB]
  exact chargedMass_le_mass hE hU hM hK hρ le_rfl

/-- The same inequality in terms of `r = √(A / 16π)`: `r + Q² / (4r) ≤ M`. -/
theorem penrose_charged_area (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) :
    penroseMass (D.area D.a) + Q ^ 2 / (4 * penroseMass (D.area D.a)) ≤ M := by
  rw [area, penroseMass_sphere (D.ρ_pos _ le_rfl).le,
    show 4 * (D.ρ D.a / 2) = 2 * D.ρ D.a by ring]
  exact penrose_charged hE hU hB hM hK hρ

/-- The uncharged bound `√(A / 16π) ≤ M` also holds; no condition on `ρ` is needed. -/
theorem penrose_of_charged (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) :
    penroseMass (D.area D.a) ≤ M := penrose hE.dominantEnergy hU hB hM hK

/-- The inequality as a quadratic one: `(ρₐ - M)² ≤ M² - Q²`. -/
theorem sq_sub_mass_le (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : (D.ρ D.a - M) ^ 2 ≤ M ^ 2 - Q ^ 2 := by
  have h := penrose_charged hE hU hB hM hK hρ
  have hr := D.ρ_pos _ le_rfl
  have h1 : D.ρ D.a / 2 + Q ^ 2 / (2 * D.ρ D.a) = (D.ρ D.a ^ 2 + Q ^ 2) / (2 * D.ρ D.a) := by
    field_simp
  rw [h1, div_le_iff₀ (by positivity)] at h
  linarith

/-- The mass is at least the charge. -/
theorem abs_charge_le_mass (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : |Q| ≤ M := by
  have h1 := sq_sub_mass_le hE hU hB hM hK hρ
  have h2 := penrose_charged hE hU hB hM hK hρ
  have hr := D.ρ_pos _ le_rfl
  have hM0 : 0 ≤ M := le_trans (by positivity) h2
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (D.ρ D.a - M)]) hM0

/-- The horizon lies inside the outer Reissner–Nordström radius: `ρₐ ≤ M + √(M² - Q²)`. -/
theorem radius_le_outer (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : D.ρ D.a ≤ M + √(M ^ 2 - Q ^ 2) := by
  linarith [(abs_le.1 (abs_le_sqrt (sq_sub_mass_le hE hU hB hM hK hρ))).2]

/-- The horizon lies outside the inner Reissner–Nordström radius: `M - √(M² - Q²) ≤ ρₐ`. -/
theorem inner_le_radius (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) : M - √(M ^ 2 - Q ^ 2) ≤ D.ρ D.a := by
  linarith [(abs_le.1 (abs_le_sqrt (sq_sub_mass_le hE hU hB hM hK hρ))).1]

/-- Equality case: if `M = ρₐ / 2 + Q² / (2ρₐ)`, the charged mass is constant, the null
expansions satisfy the Reissner–Nordström relation `h² - p² = 1 - 2M / ρ + Q² / ρ²`, and the
matter other than the field has `μ h = J p` outside the horizon. -/
theorem rigidity_charged (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) (hEq : D.ρ D.a / 2 + Q ^ 2 / (2 * D.ρ D.a) = M) :
    (∀ x, D.a ≤ x → D.chargedMass Q x = M) ∧
      (∀ x, D.a ≤ x →
        D.h x ^ 2 - D.p x ^ 2 = 1 - 2 * M / D.ρ x + Q ^ 2 / D.ρ x ^ 2) ∧
      ∀ x, D.a < x →
        (D.energy x - Q ^ 2 / (8 * π * D.ρ x ^ 4)) * D.h x = D.momentum x * D.p x := by
  have h0 : D.chargedMass Q D.a = M := by rw [chargedMass_boundary hB, hEq]
  have h1 : ∀ x, D.a ≤ x → D.chargedMass Q x = M := fun x hx =>
    le_antisymm (chargedMass_le_mass hE hU hM hK hρ hx)
      (h0 ▸ monotoneOn_chargedMass hE hU self_mem_Ici hx hx)
  refine ⟨h1, fun x hx => ?_, fun x hx => ?_⟩
  · have hr := (D.ρ_pos x hx).ne'
    rw [← h1 x hx, chargedMass, misnerSharp]
    field_simp
    ring
  · have h2 : HasDerivAt (D.chargedMass Q) 0 x :=
      (hasDerivAt_const x M).congr_of_eventuallyEq
        ((lt_mem_nhds hx).mono fun y hy => h1 y (le_of_lt hy))
    have h3 := (D.hasDerivAt_chargedMass Q hx.le).unique h2
    have hr := (D.ρ_pos x hx.le).ne'
    have hc : D.e x * (4 * π * D.ρ x ^ 2) ≠ 0 :=
      mul_ne_zero (D.e_pos x hx.le).ne' (by positivity)
    rw [← mul_assoc] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc)

/-- In the equality case the horizon has exactly the outer Reissner–Nordström radius. -/
theorem radius_eq_outer (hE : D.ChargedDominantEnergy Q) (hU : D.Untrapped)
    (hB : D.HorizonBoundary) (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay)
    (hρ : Tendsto D.ρ atTop atTop) (hEq : D.ρ D.a / 2 + Q ^ 2 / (2 * D.ρ D.a) = M) :
    D.ρ D.a = M + √(M ^ 2 - Q ^ 2) := by
  have hr := D.ρ_pos _ le_rfl
  have hsq : (D.ρ D.a - M) ^ 2 = M ^ 2 - Q ^ 2 := by
    rw [← hEq]
    field_simp
    ring
  have hge : M ≤ D.ρ D.a := by
    by_contra! hlt
    obtain ⟨b, hb, hab⟩ :=
      ((hρ.eventually_ge_atTop M).and (eventually_ge_atTop D.a)).exists
    obtain ⟨x, hx, hxM⟩ := intermediate_value_Icc hab
      (fun y hy => (D.hasDerivAt_ρ y hy.1).continuousAt.continuousWithinAt) ⟨hlt.le, hb⟩
    have h2 := (rigidity_charged hE hU hB hM hK hρ hEq).2.1 x hx.1
    have h3 : D.p x ^ 2 ≤ D.h x ^ 2 := sq_le_sq.2 ((hU x hx.1).trans (le_abs_self _))
    have hM0 : 0 < M := hr.trans hlt
    have h4 : 1 - 2 * M / M + Q ^ 2 / M ^ 2 = (Q ^ 2 - M ^ 2) / M ^ 2 := by
      field_simp
      ring
    rw [hxM, h4] at h2
    have h5 : 0 ≤ (Q ^ 2 - M ^ 2) / M ^ 2 := h2 ▸ sub_nonneg.2 h3
    have h6 : 0 ≤ Q ^ 2 - M ^ 2 := by
      by_contra! h
      exact absurd h5 (not_le.2 (div_neg_of_neg_of_pos h (by positivity)))
    nlinarith [sq_pos_of_neg (sub_neg.2 hlt)]
  rw [← hsq, sqrt_sq (sub_nonneg.2 hge)]
  ring

end SphericalData

/-! ### Reissner–Nordström data: the hypotheses hold and equality is attained -/

/-- The time-symmetric Reissner–Nordström slice of mass `M` in isotropic coordinates,
`ρ = x + M + b² / x` for `x ≥ b`, where `4 b² = M² - Q²`. -/
noncomputable def rnChargedSlice (M b : ℝ) (hM : 0 ≤ M) (hb : 0 < b) : SphericalData where
  a := b
  e x := (x ^ 2 + M * x + b ^ 2) / x ^ 2
  ρ x := x + M + b ^ 2 / x
  h x := (x ^ 2 - b ^ 2) / (x ^ 2 + M * x + b ^ 2)
  h' x := x ^ 2 * (M * x ^ 2 + 4 * b ^ 2 * x + M * b ^ 2) / (x ^ 2 + M * x + b ^ 2) ^ 3
  p := 0
  p' := 0
  κ := 0
  e_pos x hx := by
    have h := hb.trans_le hx
    positivity
  ρ_pos x hx := by
    have h := hb.trans_le hx
    positivity
  hasDerivAt_ρ x hx := by
    have h := hb.trans_le hx
    have hP : x ^ 2 + M * x + b ^ 2 ≠ 0 := by positivity
    refine (((hasDerivAt_id x).add_const M).add
      ((hasDerivAt_const x (b ^ 2)).div (hasDerivAt_id x) h.ne')).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  hasDerivAt_h x hx := by
    have h := hb.trans_le hx
    have hP : x ^ 2 + M * x + b ^ 2 ≠ 0 := by positivity
    refine ((((hasDerivAt_id x).pow 2).sub_const (b ^ 2)).div
      ((((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul M)).add_const (b ^ 2))
      hP).congr_deriv ?_
    simp only [id, Pi.add_apply, Pi.pow_apply]
    field_simp
    ring
  hasDerivAt_p x _ := by simp

section ReissnerNordstrom

variable {M b Q : ℝ} (hM : 0 ≤ M) (hb : 0 < b)

/-- Outside the horizon there is only the field: `μ = Q² / (8π ρ⁴)` and `J = 0`. -/
theorem rnChargedSlice_chargedDominantEnergy (hQ : Q ^ 2 = M ^ 2 - 4 * b ^ 2) :
    (rnChargedSlice M b hM hb).ChargedDominantEnergy Q := fun x hx => by
  have h : 0 < x := hb.trans_le hx
  have hP : x ^ 2 + M * x + b ^ 2 ≠ 0 := by positivity
  have hr : x + M + b ^ 2 / x = (x ^ 2 + M * x + b ^ 2) / x := by
    field_simp
  refine le_of_eq ?_
  simp only [SphericalData.momentum, SphericalData.energy, SphericalData.scalarCurvature,
    rnChargedSlice, Pi.zero_apply, hQ, hr]
  simp only [zero_div, sub_zero, mul_zero, zero_mul, abs_zero, add_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp
  ring

theorem rnChargedSlice_untrapped : (rnChargedSlice M b hM hb).Untrapped := fun x hx => by
  have hx' : b ≤ x := hx
  have h : 0 < x := hb.trans_le hx
  have h1 : 0 ≤ x ^ 2 - b ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hb.le hx' 2)
  simp only [rnChargedSlice, Pi.zero_apply, abs_zero]
  positivity

theorem rnChargedSlice_horizon : (rnChargedSlice M b hM hb).HorizonBoundary := by
  simp [SphericalData.HorizonBoundary, rnChargedSlice]

theorem rnChargedSlice_decay : (rnChargedSlice M b hM hb).ExtrinsicDecay := by
  simp [SphericalData.ExtrinsicDecay, rnChargedSlice]

theorem rnChargedSlice_radius :
    Tendsto (rnChargedSlice M b hM hb).ρ atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_gt_atTop 0).mono fun x hx => by
    have h : 0 ≤ b ^ 2 / x := by positivity
    simp only [rnChargedSlice, id]
    linarith) tendsto_id

theorem rnChargedSlice_mass : (rnChargedSlice M b hM hb).HasADMMass M := by
  have h := ((rnChargedSlice_radius hM hb).const_mul_atTop
    (zero_lt_two' ℝ)).const_div_atTop (M ^ 2 - 4 * b ^ 2)
  have h1 := h.const_sub M
  rw [sub_zero] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
  have hP : x ^ 2 + M * x + b ^ 2 ≠ 0 := by positivity
  have hr : x + M + b ^ 2 / x = (x ^ 2 + M * x + b ^ 2) / x := by
    field_simp
  simp only [SphericalData.hawking, rnChargedSlice, hr]
  field_simp
  ring

/-- Reissner–Nordström data attain equality in `penrose_charged`. -/
theorem rnChargedSlice_equality (hQ : Q ^ 2 = M ^ 2 - 4 * b ^ 2) :
    (rnChargedSlice M b hM hb).ρ b / 2
      + Q ^ 2 / (2 * (rnChargedSlice M b hM hb).ρ b) = M := by
  have h : M + 2 * b ≠ 0 := by positivity
  have hr : b + M + b ^ 2 / b = M + 2 * b := by
    field_simp
    ring
  simp only [rnChargedSlice, hQ, hr]
  field_simp
  ring

end ReissnerNordstrom

end Penrose

end
