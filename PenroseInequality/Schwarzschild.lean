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
# Two slices of the Schwarzschild spacetime

* `schwarzschild m`: the time-symmetric slice in isotropic coordinates. Every hypothesis of
  `SphericalData.penrose` holds, and the inequality is an equality.
* `painleveGullstrand m`: the flat slice, with `K ≠ 0`. It is vacuum, untrapped outside and
  bounded by an apparent horizon of area `16π m²`, yet its ADM mass is `0`. Only the decay of
  `K` fails, so that hypothesis cannot be dropped.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology SphericalData

/-- Time-symmetric Schwarzschild slice `(1 + m / 2r)⁴ (dr² + r² dΩ²)` on `r ≥ m / 2`. -/
noncomputable def schwarzschild (m : ℝ) (hm : 0 < m) : SphericalData where
  a := m / 2
  e r := (1 + m / (2 * r)) ^ 2
  ρ r := r * (1 + m / (2 * r)) ^ 2
  h r := (2 * r - m) / (2 * r + m)
  h' r := 4 * m / (2 * r + m) ^ 2 / (1 + m / (2 * r)) ^ 2
  p := 0
  p' := 0
  κ := 0
  e_pos r hr := by
    have : 0 < r := by linarith
    positivity
  ρ_pos r hr := by
    have : 0 < r := by linarith
    positivity
  hasDerivAt_ρ r hr := by
    have h0 : 0 < r := by linarith
    have h1 : 2 * r + m ≠ 0 := by positivity
    have h2 : HasDerivAt (fun r : ℝ => 1 + m / (2 * r)) (-(m / (2 * r ^ 2))) r := by
      have := ((((hasDerivAt_id r).const_mul 2).inv (by simpa using h0.ne')).const_mul
        m).const_add 1
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      · simp only [id]
        field_simp
      · simp [div_eq_mul_inv]
    refine ((hasDerivAt_id r).mul (h2.pow 2)).congr_deriv ?_
    have h3 : 1 + m / (2 * r) = (2 * r + m) / (2 * r) := by field_simp
    simp only [id, Pi.pow_apply, h3, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  hasDerivAt_h r hr := by
    have h0 : 0 < r := by linarith
    have h1 : 2 * r + m ≠ 0 := by positivity
    have h2 : 1 + m / (2 * r) ≠ 0 := by positivity
    have h3 := (((hasDerivAt_id r).const_mul 2).sub_const m).div
      (((hasDerivAt_id r).const_mul 2).add_const m) h1
    refine h3.congr_deriv ?_
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 h2)]
    simp only [id]
    congr 1
    ring
  hasDerivAt_p r _ := by simp

theorem schwarzschild_hawking {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : m / 2 ≤ r) :
    (schwarzschild m hm).hawking r = m := by
  have h0 : 0 < r := by linarith
  have h1 : 2 * r + m ≠ 0 := by positivity
  simp only [hawking, schwarzschild]
  field_simp
  ring

theorem schwarzschild_scalarCurvature {m : ℝ} (hm : 0 < m) {r : ℝ} (hr : m / 2 ≤ r) :
    (schwarzschild m hm).scalarCurvature r = 0 := by
  have h0 : 0 < r := by linarith
  have h1 : 2 * r + m ≠ 0 := by positivity
  have h2 : 1 + m / (2 * r) = (2 * r + m) / (2 * r) := by field_simp
  simp only [scalarCurvature, schwarzschild, h2]
  field_simp
  ring

theorem schwarzschild_mass {m : ℝ} (hm : 0 < m) : (schwarzschild m hm).HasADMMass m :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop (m / 2)).mono fun _ hr =>
    (schwarzschild_hawking hm hr).symm)

theorem schwarzschild_area {m : ℝ} (hm : 0 < m) :
    (schwarzschild m hm).area (m / 2) = 16 * π * m ^ 2 := by
  simp only [area, schwarzschild]
  field_simp
  ring

/-- Schwarzschild satisfies the hypotheses of the spherically symmetric theorem, with
equality in the conclusion: the constant `16π` is sharp. -/
theorem schwarzschild_equality {m : ℝ} (hm : 0 < m) :
    (schwarzschild m hm).DominantEnergy ∧ (schwarzschild m hm).Untrapped ∧
      (schwarzschild m hm).HorizonBoundary ∧ (schwarzschild m hm).ExtrinsicDecay ∧
      (schwarzschild m hm).HasADMMass m ∧
      penroseMass ((schwarzschild m hm).area (schwarzschild m hm).a) = m := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, schwarzschild_mass hm, ?_⟩
  · rw [energy, schwarzschild_scalarCurvature hm hr]
    simp [momentum, schwarzschild]
  · have hr' : m / 2 ≤ r := hr
    have h1 : 0 < 2 * r + m := by linarith
    simp only [schwarzschild, Pi.zero_apply, abs_zero]
    exact div_nonneg (by linarith) h1.le
  · simp only [HorizonBoundary, schwarzschild, Pi.zero_apply]
    rw [show 2 * (m / 2) - m = 0 by ring, zero_div]
  · simp [ExtrinsicDecay, schwarzschild]
  · change penroseMass ((schwarzschild m hm).area (m / 2)) = m
    rw [schwarzschild_area hm, show 16 * π * m ^ 2 = 4 * π * (2 * m) ^ 2 by ring,
      penroseMass_sphere (by positivity)]
    ring

/-- The flat (Painlevé–Gullstrand) slice of Schwarzschild outside its horizon `r = 2m`. -/
noncomputable def painleveGullstrand (m : ℝ) (hm : 0 < m) : SphericalData where
  a := 2 * m
  e _ := 1
  ρ r := r
  h _ := 1
  h' _ := 0
  p r := √(2 * m / r)
  p' r := -(√(2 * m / r) / (2 * r))
  κ r := -(√(2 * m / r) / (2 * r))
  e_pos _ _ := one_pos
  ρ_pos r hr := by linarith
  hasDerivAt_ρ r _ := by simpa using hasDerivAt_id' r
  hasDerivAt_h r _ := by simpa using hasDerivAt_const r (1 : ℝ)
  hasDerivAt_p r hr := by
    have h0 : 0 < r := by linarith
    have hq : 0 < 2 * m / r := by positivity
    have h1 : HasDerivAt (fun r : ℝ => 2 * m / r) (-(2 * m / r ^ 2)) r := by
      refine ((hasDerivAt_inv h0.ne').const_mul (2 * m)).congr_deriv ?_
      ring
    refine (h1.sqrt hq.ne').congr_deriv ?_
    have h2 : √(2 * m / r) ^ 2 = 2 * m / r := sq_sqrt hq.le
    have h3 : √(2 * m / r) ≠ 0 := (sqrt_pos.2 hq).ne'
    have h4 : 2 * m / r ^ 2 = √(2 * m / r) ^ 2 / r := by
      rw [h2]
      field_simp
    rw [h4]
    field_simp

/-- **The decay of `K` is needed.** These data satisfy every other hypothesis of
`SphericalData.penrose`, with horizon area `16π m² > 0` and ADM mass `0`. -/
theorem painleveGullstrand_violates {m : ℝ} (hm : 0 < m) :
    (painleveGullstrand m hm).DominantEnergy ∧ (painleveGullstrand m hm).Untrapped ∧
      (painleveGullstrand m hm).HorizonBoundary ∧ (painleveGullstrand m hm).HasADMMass 0 ∧
      penroseMass ((painleveGullstrand m hm).area (painleveGullstrand m hm).a) = m := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_⟩
  · have hr' : 2 * m ≤ r := hr
    have h0 : 0 < r := by linarith
    have hJ : (painleveGullstrand m hm).momentum r = 0 := by
      simp only [momentum, painleveGullstrand]
      field_simp
      ring
    have hE : (painleveGullstrand m hm).energy r = 0 := by
      simp only [energy, scalarCurvature, painleveGullstrand]
      field_simp
      ring
    rw [hJ, hE, abs_zero]
  · have hr' : 2 * m ≤ r := hr
    have h0 : 0 < r := by linarith
    simp only [painleveGullstrand]
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_le_left zero_le_one, one_pow, div_le_one h0]
    exact hr'
  · simp only [HorizonBoundary, painleveGullstrand]
    rw [div_self (by positivity), sqrt_one]
  · have h : (painleveGullstrand m hm).hawking = fun _ => 0 := by
      funext r
      simp [hawking, painleveGullstrand]
    rw [HasADMMass, h]
    exact tendsto_const_nhds
  · change penroseMass (4 * π * (2 * m) ^ 2) = m
    rw [penroseMass_sphere (by positivity)]
    ring

end Penrose

end
