/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Punctures

/-!
# Puncture data that are not maximal

For conformally flat data `(ψ⁴ δ, K)` the scalar curvature is `R = 8 ρ ψ⁻⁵` with `ρ = -Δψ`, and
the Hamiltonian constraint reads `R = 16π E + |σ|² - (2/3) τ²`, where `τ` is the trace of `K` and
`σ` its trace-free part. So for `E ≥ 0` the source `ρ` can be negative, but `ρ + q ≥ 0` for
`q = τ² ψ⁵ / 12`. Scalar curvature need not be nonnegative, so the Riemannian Penrose
inequality does not apply.

We prove `√(A / 16π) ≤ (49 / 48) (M + (1 / 2π) ∫ q)` for every bounded `q ≥ 0` with bounded
support and `ρ + q ≥ 0`. The penalty is a real loss: this is weaker than a Penrose inequality.
The constraint and the choice of `q` are on paper.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ q : E3 → ℝ} {B R : ℝ}

/-- `2 |x| (1 / 4π) ∫ q(y) / |x - y| dy → (1 / 2π) ∫ q` at infinity. -/
theorem tendsto_newton_mass (h0 : ∀ y, 0 ≤ q y) (hB : ∀ y, q y ≤ B) (hi : Integrable q)
    (hR : ∀ y, R < ‖y‖ → q y = 0) :
    Tendsto (fun x : E3 => 2 * ‖x‖ * ((4 * π)⁻¹ * ∫ y, q y / ‖x - y‖))
      (Bornology.cobounded E3) (𝓝 ((2 * π)⁻¹ * ∫ y, q y)) := by
  have key : Tendsto (fun x : E3 => ∫ y, ‖x‖ * (q y / ‖x - y‖)) (Bornology.cobounded E3)
      (𝓝 (∫ y, q y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 * q y)
      (Eventually.of_forall fun x =>
        ((density_error h0 hB hi one_pos x).1.const_mul _).aestronglyMeasurable) ?_
      (hi.const_mul 2) (Eventually.of_forall fun y => ?_)
    · filter_upwards [(tendsto_norm_cobounded_atTop (E := E3)).eventually_gt_atTop (2 * |R|)]
        with x hx
      refine Eventually.of_forall fun y => ?_
      rcases lt_or_ge R ‖y‖ with hy | hy
      · simp [hR y hy]
      have h1 := norm_sub_norm_le x y
      have h2 : ‖x‖ / 2 < ‖x - y‖ := by linarith [le_abs_self R]
      have h3 : 0 < ‖x - y‖ := lt_of_le_of_lt (by positivity) h2
      rw [norm_of_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (h0 y) h3.le)),
        ← mul_div_assoc, div_le_iff₀ h3]
      nlinarith [mul_le_mul_of_nonneg_right h2.le (h0 y)]
    · have h := (tendsto_norm_div_norm_sub y).const_mul (q y)
      rw [mul_one] at h
      exact h.congr fun x => by ring
  have h := key.const_mul (2 * (4 * π)⁻¹)
  have e : 2 * (4 * π)⁻¹ = (2 * π)⁻¹ := by
    field_simp
    norm_num
  rw [e] at h
  refine h.congr fun x => ?_
  rw [integral_const_mul, ← e]
  ring

/-- Adding `q` to the source adds its Newton potential. -/
theorem punctureFactor_add (hr : ∀ y, 0 ≤ ρ y + q y) (hrB : ∀ y, ρ y + q y ≤ B)
    (hi : Integrable ρ) (h0 : ∀ y, 0 ≤ q y) (hB : ∀ y, q y ≤ B) (hq : Integrable q) (x : E3) :
    punctureFactor α c (fun y => ρ y + q y) x
      = punctureFactor α c ρ x + (4 * π)⁻¹ * ∫ y, q y / ‖x - y‖ := by
  have i1 := (density_error hr hrB (hi.add hq) one_pos x).1
  have i2 := (density_error h0 hB hq one_pos x).1
  have h := integral_sub i1 i2
  have e : ∫ y, ((ρ y + q y) / ‖x - y‖ - q y / ‖x - y‖) = ∫ y, ρ y / ‖x - y‖ :=
    integral_congr_ae (Eventually.of_forall fun y => by
      simp only
      ring)
  rw [e] at h
  rw [punctureFactor, punctureFactor, h]
  ring

/-- **Puncture data with scalar curvature of either sign.** `ρ + q ≥ 0`, where `q ≥ 0` is bounded
with bounded support. Then `√(A / 16π) ≤ (49 / 48) (M + (1 / 2π) ∫ q)`, where `A` is the least
area enclosing the punctures and `M` the ADM energy. -/
theorem nonmaximal_penrose [Nonempty ι] {A M : ℝ} (hα : ∀ i, 0 < α i)
    (hr : ∀ y, 0 ≤ ρ y + q y) (hrB : ∀ y, ρ y + q y ≤ B) (hi : Integrable ρ)
    (h0 : ∀ y, 0 ≤ q y) (hB : ∀ y, q y ≤ B) (hq : Integrable q)
    (hR : ∀ y, R < ‖y‖ → q y = 0) (hψ : ∀ x, 0 ≤ punctureFactor α c ρ x)
    (hA : IsCoareaFloor (punctureFactor α c ρ) c A)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass A ≤ 49 / 48 * (M + (2 * π)⁻¹ * ∫ y, q y) := by
  have hrq : Integrable fun y => ρ y + q y := hi.add hq
  have hfin := isFiniteMeasure_source (α := α) (c := c) hrq
  have hadd := punctureFactor_add (α := α) (c := c) hr hrB hi h0 hB hq
  have hM' : HasConformalMass (punctureFactor α c fun y => ρ y + q y)
      (M + (2 * π)⁻¹ * ∫ y, q y) := by
    refine (Tendsto.add hM (tendsto_newton_mass h0 hB hq hR)).congr fun x => ?_
    rw [hadd]
    ring
  have hm := two_mul_mass_le hα hr hrB hrq hM'
  have hI0 : 0 ≤ ∫ y, (ρ y + q y) := integral_nonneg hr
  set S := ∑ i, α i + (4 * π)⁻¹ * ∫ y, (ρ y + q y) with hS
  have hS0 : 0 < S := add_pos_of_pos_of_nonneg (sum_pos (fun i _ => hα i) univ_nonempty)
    (by positivity)
  have h := area_le_of_approx hA hψ hS0 (source_mass hα hr hrq) fun b ε hb hε => by
    obtain ⟨d, hd, h1, h2⟩ := source_approx (c := c) hα hr hrB hrq b ε hb hε
    refine ⟨d, hd, h1, fun x hx => le_trans ?_ (h2 x hx)⟩
    have h3 : 0 ≤ ∫ y, q y / ‖x - y‖ :=
      integral_nonneg fun y => div_nonneg (h0 y) (norm_nonneg _)
    rw [hadd]
    have : 0 ≤ (4 * π)⁻¹ * ∫ y, q y / ‖x - y‖ := by positivity
    linarith
  have hM0 : 0 ≤ M + (2 * π)⁻¹ * ∫ y, q y := by linarith
  rw [penroseMass_le_iff (by positivity)]
  have h2 := pow_le_pow_left₀ (by positivity) hm 2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (49 / 48) ^ 2 * (16 * π))
  linarith

end Penrose

end
