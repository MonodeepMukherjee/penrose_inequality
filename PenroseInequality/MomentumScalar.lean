/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic

/-!
# Scalar lemmas for the momentum inequality

* A trace-free symmetric `3 × 3` matrix satisfies `|a e|² ≤ (2/3) |a|² |e|²`.
* If `2 p ≤ t X + Y / t` for all `t > 0` then `p² ≤ X Y`.
* If `φ t ≤ φ s + C (t - s)²` for all `s ≤ t` then `φ` is decreasing.
* A positive function `N` with `2 δ(s, t) ≤ 2 N(s) (N(s) - N(t))` loses at least `∑ 2 δ` in `N²`.
-/

@[expose] public section

namespace Penrose

open Finset Filter Topology

/-- Squared Euclidean norm of a matrix. -/
def frobSq (a : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, a i j ^ 2

theorem frobSq_nonneg (a : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobSq a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sum_sq_ge_of_proj {b₀ b₁ b₂ c₀ c₁ c₂ m₀ m₁ m₂ n₀ n₁ n₂ k : ℝ}
    (hp : b₀ * m₀ + b₁ * m₁ + b₂ * m₂ + 2 * (c₀ * n₀ + c₁ * n₁ + c₂ * n₂) = k)
    (hm : m₀ ^ 2 + m₁ ^ 2 + m₂ ^ 2 + 2 * (n₀ ^ 2 + n₁ ^ 2 + n₂ ^ 2) = k) :
    k ≤ b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + 2 * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) := by
  have h : 0 ≤ (b₀ - m₀) ^ 2 + (b₁ - m₁) ^ 2 + (b₂ - m₂) ^ 2
      + 2 * ((c₀ - n₀) ^ 2 + (c₁ - n₁) ^ 2 + (c₂ - n₂) ^ 2) := by positivity
  linarith

/-- The factor `2/3` comes from the vanishing trace. Here `b = a₀₀`, and so on. -/
theorem traceFree_aux {b₀ b₁ b₂ c₀ c₁ c₂ x y z : ℝ} (ht : b₀ + b₁ + b₂ = 0)
    (he : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    3 / 2 * ((b₀ * x + c₂ * y + c₁ * z) ^ 2 + (c₂ * x + b₁ * y + c₀ * z) ^ 2
      + (c₁ * x + c₀ * y + b₂ * z) ^ 2)
      ≤ b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 + 2 * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = b₀ * x + c₂ * y + c₁ * z := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = c₂ * x + b₁ * y + c₀ * z := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = c₁ * x + c₀ * y + b₂ * z := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = u * x + v * y + w * z := ⟨_, rfl⟩
  rw [← hu, ← hv, ← hw]
  have h1 : s ^ 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
    have h : u ^ 2 + v ^ 2 + w ^ 2 - s ^ 2
        = (u * y - v * x) ^ 2 + (u * z - w * x) ^ 2 + (v * z - w * y) ^ 2 := by
      rw [hs]
      linear_combination (-(u ^ 2 + v ^ 2 + w ^ 2)) * he
    have h2 : 0 ≤ (u * y - v * x) ^ 2 + (u * z - w * x) ^ 2 + (v * z - w * y) ^ 2 := by
      positivity
    linarith
  have hm : (2 * x * u - s / 2 * x ^ 2 - s / 2) ^ 2 + (2 * y * v - s / 2 * y ^ 2 - s / 2) ^ 2
      + (2 * z * w - s / 2 * z ^ 2 - s / 2) ^ 2 + 2 * ((y * w + z * v - s / 2 * (y * z)) ^ 2
      + (x * w + z * u - s / 2 * (x * z)) ^ 2 + (x * v + y * u - s / 2 * (x * y)) ^ 2)
      = 2 * (u ^ 2 + v ^ 2 + w ^ 2) - s ^ 2 / 2 := by
    have hs2 : s * (u * x + v * y + w * z) = s ^ 2 := by rw [← hs, sq]
    have hs3 : (u * x + v * y + w * z) ^ 2 = s ^ 2 := by rw [← hs]
    linear_combination (2 * (u ^ 2 + v ^ 2 + w ^ 2)
      + s ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + 3) / 4 - 2 * s ^ 2) * he + 2 * hs3
      - (2 * (x ^ 2 + y ^ 2 + z ^ 2) + 2) * hs2
  have hp : b₀ * (2 * x * u - s / 2 * x ^ 2 - s / 2) + b₁ * (2 * y * v - s / 2 * y ^ 2 - s / 2)
      + b₂ * (2 * z * w - s / 2 * z ^ 2 - s / 2) + 2 * (c₀ * (y * w + z * v - s / 2 * (y * z))
      + c₁ * (x * w + z * u - s / 2 * (x * z)) + c₂ * (x * v + y * u - s / 2 * (x * y)))
      = 2 * (u ^ 2 + v ^ 2 + w ^ 2) - s ^ 2 / 2 := by
    linear_combination (-(2 * u) + s / 2 * x) * hu + (-(2 * v) + s / 2 * y) * hv
      + (-(2 * w) + s / 2 * z) * hw - s / 2 * ht + s / 2 * hs
  have hf := sum_sq_ge_of_proj hp hm
  linarith

/-- `⟨v, a e⟩² ≤ (2/3) |a|² |v|²` for `a` symmetric and trace-free, `|e| = 1`. -/
theorem sq_sum_traceFree_le {a : Matrix (Fin 3) (Fin 3) ℝ} (hs : a.IsSymm) (ht : a.trace = 0)
    {e v : Fin 3 → ℝ} (he : ∑ i, e i ^ 2 = 1) :
    (∑ i, ∑ j, a i j * v i * e j) ^ 2 ≤ 2 / 3 * frobSq a * ∑ i, v i ^ 2 := by
  have h10 := hs.apply 0 1
  have h20 := hs.apply 0 2
  have h21 := hs.apply 1 2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, frobSq] at *
  rw [h10, h20, h21]
  have h := traceFree_aux (c₀ := a 1 2) (c₁ := a 0 2) (c₂ := a 0 1) ht he
  set u := a 0 0 * e 0 + a 0 1 * e 1 + a 0 2 * e 2
  set w := a 0 1 * e 0 + a 1 1 * e 1 + a 1 2 * e 2
  set z := a 0 2 * e 0 + a 1 2 * e 1 + a 2 2 * e 2
  have h1 : (v 0 * u + v 1 * w + v 2 * z) ^ 2
      ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (u ^ 2 + w ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (v 0 * w - v 1 * u), sq_nonneg (v 0 * z - v 2 * u),
      sq_nonneg (v 1 * z - v 2 * w)]
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
  calc _ = (v 0 * u + v 1 * w + v 2 * z) ^ 2 := by ring
    _ ≤ _ := by linarith

theorem sq_le_of_forall_le {p X Y : ℝ} (hp : 0 ≤ p) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ t, 0 < t → 2 * p ≤ t * X + Y / t) : p ^ 2 ≤ X * Y := by
  have h1 : ∀ t : ℝ, 0 ≤ X * (t * t) + (-(2 * p)) * t + Y := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [mul_nonneg hX (mul_self_nonneg t), mul_nonneg hp (neg_nonneg.2 ht)]
    · have h2 := mul_le_mul_of_nonneg_right (h t ht) ht.le
      have h3 : (t * X + Y / t) * t = X * (t * t) + Y := by field_simp
      linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  linarith

theorem le_of_quadratic {φ : ℝ → ℝ} {a T C : ℝ} (haT : a ≤ T)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ T → φ t ≤ φ s + C * (t - s) ^ 2) : φ T ≤ φ a := by
  have h1 : ∀ n : ℕ, φ T ≤ φ a + C * (T - a) ^ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    set l := (T - a) / ((n : ℝ) + 1) with hl
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hl0 : 0 ≤ l := div_nonneg (by linarith) hn.le
    have hnl : ((n : ℝ) + 1) * l = T - a := by
      rw [hl]
      field_simp
    have h2 : ∀ k : ℕ, k ≤ n + 1 → φ (a + k * l) ≤ φ a + k * (C * l ^ 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have hk' : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hk
        have h3 := ih (by omega)
        have h4 := h (a + k * l) (a + (k + 1) * l) (by nlinarith [mul_nonneg k.cast_nonneg hl0])
          (by nlinarith) (by nlinarith [mul_le_mul_of_nonneg_right hk' hl0])
        have h5 : a + (k + 1) * l - (a + k * l) = l := by ring
        rw [h5] at h4
        push_cast
        linarith
    have h3 := h2 (n + 1) le_rfl
    push_cast at h3
    rw [hnl, show a + (T - a) = T by ring] at h3
    refine h3.trans (le_of_eq ?_)
    rw [hl]
    field_simp
  have h2 : Tendsto (fun n : ℕ => φ a + C * (T - a) ^ 2 * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 (φ a + C * (T - a) ^ 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
  rw [mul_zero, add_zero] at h2
  exact ge_of_tendsto' h2 h1

/-- From band estimates to the total: `N²` drops by at least `(p / 4) (w a - w T)`. -/
theorem sq_add_le_of_bands {N w : ℝ → ℝ} {a T m p L : ℝ} (haT : a ≤ T) (hm : 0 < m) (hp : 0 ≤ p)
    (hN : ∀ t, m ≤ N t) (hw : ∀ s t, a ≤ s → s ≤ t → w t ≤ w s ∧ w s - w t ≤ L * (t - s))
    (h : ∀ s t, a ≤ s → s < t → p * (w s - w t) ≤ 8 * (N s * (N s - N t))) :
    N T ^ 2 + p / 4 * (w a - w T) ≤ N a ^ 2 := by
  have key := le_of_quadratic (φ := fun t => N t ^ 2 - p / 4 * w t) (C := (p * L / 8 / m) ^ 2)
    haT fun s t hs hst _ => by
      rcases hst.eq_or_lt with rfl | hlt
      · simp
      obtain ⟨hw1, hw2⟩ := hw s t hs hst
      have hNs := hm.trans_le (hN s)
      have hNt := hm.trans_le (hN t)
      set δ := p * (w s - w t) / 8 with hδ
      have hδ0 : 0 ≤ δ := by
        have := sub_nonneg.2 hw1
        positivity
      have h1 : N t ≤ N s - δ / N s := by
        have h2 := h s t hs hlt
        have h3 : δ / N s ≤ N s - N t := by
          rw [div_le_iff₀ hNs, hδ]
          linarith
        linarith
      have h2 : N t ^ 2 ≤ N s ^ 2 - 2 * δ + (δ / N s) ^ 2 := by
        calc N t ^ 2 ≤ (N s - δ / N s) ^ 2 := by gcongr
          _ = _ := by field_simp; ring
      have h3 : δ / N s ≤ p * L / 8 / m * (t - s) := by
        calc δ / N s ≤ δ / m := by gcongr; exact hN s
          _ ≤ p * (L * (t - s)) / 8 / m := by rw [hδ]; gcongr
          _ = _ := by ring
      have h4 : (δ / N s) ^ 2 ≤ (p * L / 8 / m) ^ 2 * (t - s) ^ 2 := by
        rw [← mul_pow]
        gcongr
      linarith
  linarith

end Penrose

end
