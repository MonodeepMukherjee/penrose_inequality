/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The time-symmetric Reissner–Nordström slice

`reissnerNordstrom m Q`, for `|Q| < m`, is the slice in isotropic coordinates: with
`s = √(m² - Q²)` the metric is `(ρ / r)² (dr² + r² dΩ²)` on `r ≥ s / 2`, where
`ρ = r + m + s² / (4 r)`.

* Its ADM mass is `m`, its horizon has area radius `ρₐ = m + s`, and its energy density is that
  of the electric field of a charge `Q`, namely `Q² / (8π ρ⁴)`.
* `m = ρₐ / 2 + Q² / (2 ρₐ)`: equality in the charged Penrose inequality, for every pair
  `|Q| < ρₐ` (`reissnerNordstrom_attains`).
* The uncharged inequality `√(A / 16π) ≤ m` is strict as soon as `Q ≠ 0`.

Here `K = 0`. The charged inequality itself is not proved in this file.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology SphericalData

/-- `√(m² - Q²)`, half the distance between the two horizon radii. -/
noncomputable def rnRoot (m Q : ℝ) : ℝ := √(m ^ 2 - Q ^ 2)

theorem rnRoot_pos {m Q : ℝ} (h : |Q| < m) : 0 < rnRoot m Q :=
  sqrt_pos.2 (sub_pos.2 (sq_lt_sq.2 (h.trans_le (le_abs_self m))))

theorem rnRoot_sq {m Q : ℝ} (h : |Q| < m) : rnRoot m Q ^ 2 = m ^ 2 - Q ^ 2 :=
  sq_sqrt (sub_pos.2 (sq_lt_sq.2 (h.trans_le (le_abs_self m)))).le

/-- Time-symmetric Reissner–Nordström slice `(ρ / r)² (dr² + r² dΩ²)`. -/
noncomputable def reissnerNordstrom (m Q : ℝ) (hQ : |Q| < m) : SphericalData where
  a := rnRoot m Q / 2
  e r := (r + m + rnRoot m Q ^ 2 / (4 * r)) / r
  ρ r := r + m + rnRoot m Q ^ 2 / (4 * r)
  h r := (4 * r ^ 2 - rnRoot m Q ^ 2) / (4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2)
  h' r := 16 * r ^ 2 * (4 * m * r ^ 2 + 4 * r * rnRoot m Q ^ 2 + m * rnRoot m Q ^ 2) /
    (4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2) ^ 3
  p := 0
  p' := 0
  κ := 0
  e_pos r hr := by
    have hs := rnRoot_pos hQ
    have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
    have : 0 < r := by linarith
    positivity
  ρ_pos r hr := by
    have hs := rnRoot_pos hQ
    have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
    have : 0 < r := by linarith
    positivity
  hasDerivAt_ρ r hr := by
    have hs := rnRoot_pos hQ
    have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
    have h0 : 0 < r := by linarith
    have h1 : 4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2 ≠ 0 := by positivity
    have h2 : HasDerivAt (fun r : ℝ => rnRoot m Q ^ 2 / (4 * r))
        (-(rnRoot m Q ^ 2 / (4 * r ^ 2))) r := by
      have h3 := (hasDerivAt_inv h0.ne').const_mul (rnRoot m Q ^ 2 / 4)
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · field_simp
      · change rnRoot m Q ^ 2 / (4 * y) = rnRoot m Q ^ 2 / 4 * y⁻¹
        rw [← div_div, div_eq_mul_inv _ y]
    refine (((hasDerivAt_id' r).add_const m).add h2).congr_deriv ?_
    have h4 : r + m + rnRoot m Q ^ 2 / (4 * r) =
        (4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2) / (4 * r) := by
      field_simp
    rw [h4]
    field_simp
    ring
  hasDerivAt_h r hr := by
    have hs := rnRoot_pos hQ
    have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
    have h0 : 0 < r := by linarith
    have h1 : 4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2 ≠ 0 := by positivity
    have h2 := (hasDerivAt_pow 2 r).const_mul 4
    have h3 := (h2.sub_const (rnRoot m Q ^ 2)).div
      ((h2.add ((hasDerivAt_id' r).const_mul (4 * m))).add_const (rnRoot m Q ^ 2)) h1
    refine h3.congr_deriv ?_
    have h4 : r + m + rnRoot m Q ^ 2 / (4 * r) =
        (4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2) / (4 * r) := by
      field_simp
    rw [h4]
    simp only [Pi.add_apply]
    field_simp
    push_cast
    ring
  hasDerivAt_p r _ := by simp

section

variable {m Q : ℝ} (hQ : |Q| < m)

/-- `ρ` over a common denominator. -/
theorem reissnerNordstrom_ρ {r : ℝ} (hr : 0 < r) : (reissnerNordstrom m Q hQ).ρ r =
    (4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2) / (4 * r) := by
  simp only [reissnerNordstrom]
  field_simp

/-- The coordinates are isotropic: the metric is `e² (dr² + r² dΩ²)`. -/
theorem reissnerNordstrom_isotropic {r : ℝ} (hr : 0 < r) :
    (reissnerNordstrom m Q hQ).ρ r = r * (reissnerNordstrom m Q hQ).e r := by
  simp only [reissnerNordstrom]
  field_simp

theorem reissnerNordstrom_radius_pos {r : ℝ} (hr : (reissnerNordstrom m Q hQ).a ≤ r) :
    0 < r := by
  have h1 : rnRoot m Q / 2 ≤ r := hr
  linarith [rnRoot_pos hQ]

/-- The Hawking mass of the sphere at `r` is `m - Q² / (2 ρ)`. -/
theorem reissnerNordstrom_hawking {r : ℝ} (hr : (reissnerNordstrom m Q hQ).a ≤ r) :
    (reissnerNordstrom m Q hQ).hawking r =
      m - Q ^ 2 / (2 * (reissnerNordstrom m Q hQ).ρ r) := by
  have h0 := reissnerNordstrom_radius_pos hQ hr
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  have h1 : 4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2 ≠ 0 := by positivity
  have h2 : Q ^ 2 = m ^ 2 - rnRoot m Q ^ 2 := by rw [rnRoot_sq hQ]; ring
  rw [hawking, reissnerNordstrom_ρ hQ h0, h2]
  simp only [reissnerNordstrom]
  field_simp
  ring

/-- The scalar curvature is `2 Q² / ρ⁴`. -/
theorem reissnerNordstrom_scalarCurvature {r : ℝ}
    (hr : (reissnerNordstrom m Q hQ).a ≤ r) :
    (reissnerNordstrom m Q hQ).scalarCurvature r =
      2 * Q ^ 2 / (reissnerNordstrom m Q hQ).ρ r ^ 4 := by
  have h0 := reissnerNordstrom_radius_pos hQ hr
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  have h1 : 4 * r ^ 2 + 4 * m * r + rnRoot m Q ^ 2 ≠ 0 := by positivity
  have h2 : Q ^ 2 = m ^ 2 - rnRoot m Q ^ 2 := by rw [rnRoot_sq hQ]; ring
  rw [scalarCurvature, reissnerNordstrom_ρ hQ h0, h2]
  simp only [reissnerNordstrom]
  field_simp
  ring

/-- The energy density is that of the electric field `Q / ρ²`. -/
theorem reissnerNordstrom_energy {r : ℝ} (hr : (reissnerNordstrom m Q hQ).a ≤ r) :
    (reissnerNordstrom m Q hQ).energy r =
      Q ^ 2 / (8 * π * (reissnerNordstrom m Q hQ).ρ r ^ 4) := by
  have h1 := ((reissnerNordstrom m Q hQ).ρ_pos r hr).ne'
  have h2 : (reissnerNordstrom m Q hQ).κ r = 0 := rfl
  have h3 : (reissnerNordstrom m Q hQ).p r = 0 := rfl
  rw [energy, reissnerNordstrom_scalarCurvature hQ hr, h2, h3]
  field_simp
  ring

theorem reissnerNordstrom_momentum (r : ℝ) : (reissnerNordstrom m Q hQ).momentum r = 0 := by
  simp [momentum, reissnerNordstrom]

theorem reissnerNordstrom_tendsto_ρ : Tendsto (reissnerNordstrom m Q hQ).ρ atTop atTop := by
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  refine tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun r (hr : 0 < r) => ?_)
    tendsto_id
  have h1 : 0 ≤ rnRoot m Q ^ 2 / (4 * r) := by positivity
  simp only [reissnerNordstrom, id]
  linarith

/-- The ADM mass is `m`. -/
theorem reissnerNordstrom_mass : (reissnerNordstrom m Q hQ).HasADMMass m := by
  have h1 := ((reissnerNordstrom_tendsto_ρ hQ).const_mul_atTop two_pos).const_div_atTop (Q ^ 2)
  have h2 := h1.const_sub m
  rw [sub_zero] at h2
  exact h2.congr' ((eventually_ge_atTop (reissnerNordstrom m Q hQ).a).mono fun _ hr =>
    (reissnerNordstrom_hawking hQ hr).symm)

/-- The horizon has area radius `m + √(m² - Q²)`. -/
theorem reissnerNordstrom_horizon :
    (reissnerNordstrom m Q hQ).ρ (reissnerNordstrom m Q hQ).a = m + √(m ^ 2 - Q ^ 2) := by
  have hs := rnRoot_pos hQ
  change rnRoot m Q / 2 + m + rnRoot m Q ^ 2 / (4 * (rnRoot m Q / 2)) = m + rnRoot m Q
  field_simp
  ring

/-- Equality in the charged Penrose inequality `ρₐ / 2 + Q² / (2 ρₐ) ≤ m`. -/
theorem reissnerNordstrom_equality :
    (reissnerNordstrom m Q hQ).ρ (reissnerNordstrom m Q hQ).a / 2 +
      Q ^ 2 / (2 * (reissnerNordstrom m Q hQ).ρ (reissnerNordstrom m Q hQ).a) = m := by
  have hs := rnRoot_pos hQ
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  have h1 : m + rnRoot m Q ≠ 0 := by positivity
  have h2 : Q ^ 2 = m ^ 2 - rnRoot m Q ^ 2 := by rw [rnRoot_sq hQ]; ring
  rw [reissnerNordstrom_horizon, ← rnRoot, h2]
  field_simp
  ring

/-- The slice satisfies every hypothesis of `SphericalData.penrose`, and its non-electromagnetic
energy density vanishes: `μ - Q² / (8π ρ⁴) = |J| = 0`. -/
theorem reissnerNordstrom_hypotheses :
    (reissnerNordstrom m Q hQ).DominantEnergy ∧ (reissnerNordstrom m Q hQ).Untrapped ∧
      (reissnerNordstrom m Q hQ).HorizonBoundary ∧
      (reissnerNordstrom m Q hQ).ExtrinsicDecay ∧
      ∀ r, (reissnerNordstrom m Q hQ).a ≤ r →
        |(reissnerNordstrom m Q hQ).momentum r| = (reissnerNordstrom m Q hQ).energy r -
          Q ^ 2 / (8 * π * (reissnerNordstrom m Q hQ).ρ r ^ 4) := by
  have hs := rnRoot_pos hQ
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun r hr => ?_⟩
  · have h1 := (reissnerNordstrom m Q hQ).ρ_pos r hr
    rw [reissnerNordstrom_momentum, reissnerNordstrom_energy hQ hr, abs_zero]
    positivity
  · have h0 := reissnerNordstrom_radius_pos hQ hr
    have hr' : rnRoot m Q / 2 ≤ r := hr
    simp only [reissnerNordstrom, Pi.zero_apply, abs_zero]
    exact div_nonneg (by nlinarith) (by positivity)
  · simp only [HorizonBoundary, reissnerNordstrom, Pi.zero_apply]
    rw [show 4 * (rnRoot m Q / 2) ^ 2 - rnRoot m Q ^ 2 = 0 by ring, zero_div]
  · simp [ExtrinsicDecay, reissnerNordstrom]
  · rw [reissnerNordstrom_momentum, reissnerNordstrom_energy hQ hr, abs_zero, sub_self]

/-- `√(A / 16π) = (m + √(m² - Q²)) / 2` for the horizon area `A`. -/
theorem reissnerNordstrom_penroseMass :
    penroseMass ((reissnerNordstrom m Q hQ).area (reissnerNordstrom m Q hQ).a) =
      (m + √(m ^ 2 - Q ^ 2)) / 2 := by
  rw [area, penroseMass_sphere ((reissnerNordstrom m Q hQ).ρ_pos _ le_rfl).le,
    reissnerNordstrom_horizon]

/-- The uncharged Penrose inequality is strict when `Q ≠ 0`. -/
theorem reissnerNordstrom_strict (hQ0 : Q ≠ 0) :
    penroseMass ((reissnerNordstrom m Q hQ).area (reissnerNordstrom m Q hQ).a) < m := by
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  have h1 : √(m ^ 2 - Q ^ 2) < m := by
    rw [sqrt_lt' hm]
    have : 0 < Q ^ 2 := by positivity
    linarith
  rw [reissnerNordstrom_penroseMass]
  linarith

/-- The uncharged inequality is an equality exactly when `Q = 0`. -/
theorem reissnerNordstrom_penroseMass_eq_iff :
    penroseMass ((reissnerNordstrom m Q hQ).area (reissnerNordstrom m Q hQ).a) = m ↔
      Q = 0 := by
  refine ⟨fun h => by_contra fun h0 => (reissnerNordstrom_strict hQ h0).ne h, fun h => ?_⟩
  have hm : 0 < m := (abs_nonneg Q).trans_lt hQ
  rw [reissnerNordstrom_penroseMass, h, zero_pow two_ne_zero, sub_zero, sqrt_sq hm.le]
  ring

end

/-- **The charged bound is attained at every horizon radius.** For `|Q| < R` the slice of mass
`R / 2 + Q² / (2 R)` and charge `Q` has a horizon of area radius `R`. -/
theorem reissnerNordstrom_attains {R Q : ℝ} (hR : |Q| < R) :
    ∃ hQ : |Q| < R / 2 + Q ^ 2 / (2 * R),
      (reissnerNordstrom _ Q hQ).ρ (reissnerNordstrom _ Q hQ).a = R := by
  have h0 : 0 < R := (abs_nonneg Q).trans_lt hR
  have h1 : Q ^ 2 < R ^ 2 := sq_lt_sq.2 (hR.trans_le (le_abs_self R))
  have h2 : |Q| < R / 2 + Q ^ 2 / (2 * R) := by
    rw [← sq_abs Q, ← sub_pos]
    have h3 : R / 2 + |Q| ^ 2 / (2 * R) - |Q| = (R - |Q|) ^ 2 / (2 * R) := by
      field_simp
      ring
    rw [h3]
    have : 0 < R - |Q| := sub_pos.2 hR
    positivity
  refine ⟨h2, ?_⟩
  have h4 : (R / 2 + Q ^ 2 / (2 * R)) ^ 2 - Q ^ 2 = ((R ^ 2 - Q ^ 2) / (2 * R)) ^ 2 := by
    field_simp
    ring
  have h5 : 0 ≤ (R ^ 2 - Q ^ 2) / (2 * R) := div_nonneg (by linarith) (by positivity)
  rw [reissnerNordstrom_horizon, h4, sqrt_sq h5]
  field_simp
  ring

end Penrose

end
