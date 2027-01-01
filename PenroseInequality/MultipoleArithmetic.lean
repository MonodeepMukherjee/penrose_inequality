/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.SecondVariation
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Arithmetic of the multipole tensors

* The stability operator of the Schwarzschild throat has eigenvalue `l² + l + 1` in degree `l`,
  the norm of the Eisenstein integer `l - ω`. A prime divides one of these numbers exactly when
  it is `3` or `1 mod 3`. For all other primes the operator is invertible modulo `p`.
* The moments `∑ αᵢ zᵢᵏ` of `n` holes on a line have a Hankel determinant equal to the product of
  the masses and the squared Vandermonde determinant: the number of holes is a tensor rank.
* For a trace-free quadrupole tensor with eigenvalues `a, b, -a-b`, the cubic `det (x - Q)` has
  nonnegative discriminant, so the elliptic curve `y² = det (x - Q)` has `j ≥ 1728`.
-/

@[expose] public section

namespace Penrose

open Finset Matrix

/-- `4 (l² + l + 1) = (2 l + 1)² + 3`: the eigenvalue is an Eisenstein norm. -/
theorem four_mul_stability (l : ℤ) : 4 * (l ^ 2 + l + 1) = (2 * l + 1) ^ 2 + 3 := by ring

/-- Least second-order area in degree `l`: `24 / (l² + l + 1) - 8`, times `ε²`. -/
theorem throatVariation_optimal_eq (l ε : ℝ) :
    throatVariation l (optimalShift l ε) ε = (24 / (l ^ 2 + l + 1) - 8) * ε ^ 2 := by
  have h : l ^ 2 + l + 1 ≠ 0 := by nlinarith [sq_nonneg (l + 1 / 2)]
  have h' : l * (l + 1) + 1 ≠ 0 := by
    intro h0
    exact h (by linarith)
  rw [throatVariation_eq, sub_self]
  field_simp
  ring

/-- **Resonant primes.** A prime divides some stability eigenvalue `l² + l + 1` if and only if
it is `3` or congruent to `1` modulo `3`. -/
theorem exists_dvd_stability_iff {p : ℕ} (hp : p.Prime) :
    (∃ l : ℕ, p ∣ l ^ 2 + l + 1) ↔ p = 3 ∨ p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨l, hl⟩
    by_cases h3 : p = 3
    · exact Or.inl h3
    right
    have h0 : (l : ZMod p) ^ 2 + l + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff (l ^ 2 + l + 1) p).2 hl
      push_cast at this
      exact this
    have hc : (l : ZMod p) ^ 3 = 1 := by linear_combination ((l : ZMod p) - 1) * h0
    have h1 : (l : ZMod p) ≠ 1 := by
      intro h
      rw [h] at h0
      have h30 : ((3 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination h0
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
        ((ZMod.natCast_eq_zero_iff 3 p).1 h30))
    have ho : orderOf (l : ZMod p) = 3 := orderOf_eq_prime hc h1
    have hl0 : (l : ZMod p) ≠ 0 := by
      intro h
      rw [h] at hc
      simp at hc
    have hd : 3 ∣ p - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hl0
    have := hp.two_le
    omega
  · rintro (rfl | h)
    · exact ⟨1, by norm_num⟩
    have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hd
    have hc : (u : ZMod p) ^ 3 = 1 := by
      have := pow_orderOf_eq_one u
      rw [hu] at this
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    have h1 : (u : ZMod p) - 1 ≠ 0 := by
      intro h
      have : u = 1 := Units.ext (by simpa using sub_eq_zero.1 h)
      rw [this, orderOf_one] at hu
      norm_num at hu
    refine ⟨(u : ZMod p).val, (ZMod.natCast_eq_zero_iff _ p).1 ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    refine (mul_eq_zero.1 ?_).resolve_left h1
    linear_combination hc

/-- The Hankel matrix `∑ᵢ αᵢ zᵢ^(j+k)` of the multipole moments of `n` holes on a line. -/
def hankel {n : ℕ} (α z : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => ∑ i, α i * z i ^ (j.val + k.val)

theorem det_hankel {n : ℕ} (α z : Fin n → ℝ) :
    (hankel α z).det = (∏ i, α i) * (∏ i, ∏ j ∈ Ioi i, (z j - z i)) ^ 2 := by
  have h : hankel α z = (vandermonde z)ᵀ * (diagonal α * vandermonde z) := by
    ext j k
    rw [Matrix.mul_apply]
    change ∑ i, α i * z i ^ (j.val + k.val) = _
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diagonal_mul, Matrix.transpose_apply, vandermonde_apply, vandermonde_apply]
    ring
  rw [h, det_mul, det_mul, det_transpose, det_diagonal, det_vandermonde]
  ring

/-- Distinct positions and positive masses give a positive Hankel determinant. -/
theorem det_hankel_pos {n : ℕ} {α z : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (hz : Function.Injective z) : 0 < (hankel α z).det := by
  rw [det_hankel]
  refine mul_pos (prod_pos fun i _ => hα i) (pow_pos_of_ne_zero ?_)
  exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => (mem_Ioi.1 hj).ne' (hz h)
where
  pow_pos_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 0 < t ^ 2 := by positivity

/-- For `y² = x³ - A x - B` with real roots `a, b, -a-b`, the discriminant `4 A³ - 27 B²` is a
square, so `j = 1728 · 4 A³ / (4 A³ - 27 B²) ≥ 1728`. -/
theorem quadrupole_j_ge (a b : ℝ)
    (h : 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (-a - b)) ^ 2 ≠ 0) :
    1728 ≤ 1728 * (4 * (a ^ 2 + a * b + b ^ 2) ^ 3)
      / (4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (-a - b)) ^ 2) := by
  have h1 : 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (-a - b)) ^ 2
      = ((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by ring
  have h2 : 0 < 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (-a - b)) ^ 2 :=
    lt_of_le_of_ne (h1 ▸ sq_nonneg _) h.symm
  rw [le_div_iff₀ h2]
  nlinarith [sq_nonneg (a * b * (-a - b))]

end Penrose

end
