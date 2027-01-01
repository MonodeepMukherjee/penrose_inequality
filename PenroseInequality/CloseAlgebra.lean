/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.SphereAverage

/-!
# The one-variable inequalities at distance `0.61 M`

A hole with the share `x` of the mass has area at most `64π S² x² closeShare x`. We show
`∑ xᵢ² closeShare xᵢ ≤ 1` when `∑ xᵢ = 1`. On `[0, 1/2]`, `closeShare` is at most the quadratic
polynomial `closeLine`. Both polynomial inequalities are written with nonnegative coefficients
in `y` and `1 - 2y`.
-/

@[expose] public section

namespace Penrose

open Finset

/-- `quarticAvg / (16 (1 + β)²)` for `β = (1 - x) / k`, `k = 61 / 50`. -/
noncomputable def closeShare (x : ℝ) : ℝ :=
  quarticAvg (2 + 50 / 61 * (1 - x)) (50 / 61 * (1 - x)) (50 * x / (111 - 50 * x))
    / (16 * (1 + 50 / 61 * (1 - x)) ^ 2)

/-- Numerator of `closeShare`. -/
noncomputable def closeNum (x : ℝ) : ℝ :=
  (172 - 50 * x) ^ 4 * (111 * (111 - 100 * x)) ^ 2
    + 4 * (172 - 50 * x) ^ 3 * (50 * (1 - x)) * (111 * (111 - 100 * x)) ^ 2
    + 6 * (172 - 50 * x) ^ 2 * (50 * (1 - x)) ^ 2
      * (111 * (111 - 100 * x) * (111 * (111 - 100 * x) + 2500 / 3 * x ^ 2))
    + 4 * (172 - 50 * x) * (50 * (1 - x)) ^ 3 * (111 - 50 * x) ^ 2 * (111 * (111 - 100 * x))
    + (50 * (1 - x)) ^ 4 * (111 - 50 * x) ^ 4

/-- Denominator of `closeShare`. -/
noncomputable def closeDen (x : ℝ) : ℝ :=
  16 * 61 ^ 2 * (111 - 50 * x) ^ 2 * (111 * (111 - 100 * x)) ^ 2

theorem closeDen_pos {x : ℝ} (hx : x ≤ 1) : 0 < closeDen x := by
  have h1 : 0 < 111 - 50 * x := by linarith
  have h2 : 0 < 111 - 100 * x := by linarith
  rw [closeDen]
  positivity

theorem closeShare_eq {x : ℝ} (hx : x ≤ 1) : closeShare x = closeNum x / closeDen x := by
  have h1 : 0 < 111 - 50 * x := by linarith
  have h2 : 0 < 111 - 100 * x := by linarith
  have h3 : 1 - (50 * x / (111 - 50 * x)) ^ 2
      = 111 * (111 - 100 * x) / (111 - 50 * x) ^ 2 := by
    field_simp
    ring
  have h4 : 2 + 50 / 61 * (1 - x) = (172 - 50 * x) / 61 := by ring
  have h5 : 1 + 50 / 61 * (1 - x) = (111 - 50 * x) / 61 := by ring
  have h6 : 50 / 61 * (1 - x) = 50 * (1 - x) / 61 := by ring
  rw [closeShare, quarticAvg, h3, h4, h5, h6, closeNum, closeDen]
  generalize 50 * (1 - x) = b
  generalize 172 - 50 * x = a
  generalize 111 - 50 * x = m at *
  generalize 111 - 100 * x = v at *
  field_simp
  ring

/-- Upper bound for `closeShare` on `[0, 1/2]`. -/
noncomputable def closeLine (y : ℝ) : ℝ := 333 / 100 - 74 / 25 * y + 3 / 5 * y ^ 2

theorem closeLine_cert (y : ℝ) : 25 * (closeLine y * closeDen y - closeNum y)
      = 52319235853047492 * y ^ 0 * (1 - 2 * y) ^ 8
        + 759926987568388368 * y ^ 1 * (1 - 2 * y) ^ 7
        + 4353836861129126688 * y ^ 2 * (1 - 2 * y) ^ 6
        + 13225341304973381760 * y ^ 3 * (1 - 2 * y) ^ 5
        + 23548613229323568320 * y ^ 4 * (1 - 2 * y) ^ 4
        + 25181640840717165824 * y ^ 5 * (1 - 2 * y) ^ 3
        + 15643753910713368576 * y ^ 6 * (1 - 2 * y) ^ 2
        + 5026522664406096896 * y ^ 7 * (1 - 2 * y) ^ 1
        + 594660857276614400 * y ^ 8 * (1 - 2 * y) ^ 0 := by
  rw [closeLine, closeDen, closeNum]
  ring

theorem closeShare_le_line {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 1 / 2) :
    closeShare y ≤ closeLine y := by
  rw [closeShare_eq (by linarith), div_le_iff₀ (closeDen_pos (by linarith))]
  have h := closeLine_cert y
  have hs : 0 ≤ 1 - 2 * y := by linarith
  have h2 : 0 ≤ 25 * (closeLine y * closeDen y - closeNum y) := by
    rw [h]
    positivity
  linarith

theorem closePair_cert (y : ℝ) :
    25 * (closeDen (1 - y) - (1 - y) ^ 2 * closeNum (1 - y)
      - y ^ 2 * closeLine y * closeDen (1 - y))
      = y * (2977854712984800 * y ^ 0 * (1 - 2 * y) ^ 9
        + 92718884735415708 * y ^ 1 * (1 - 2 * y) ^ 8
        + 1093318256802629232 * y ^ 2 * (1 - 2 * y) ^ 7
        + 6299188274227097312 * y ^ 3 * (1 - 2 * y) ^ 6
        + 19612667382654560640 * y ^ 4 * (1 - 2 * y) ^ 5
        + 33568790178275273280 * y ^ 5 * (1 - 2 * y) ^ 4
        + 29573568400981624576 * y ^ 6 * (1 - 2 * y) ^ 3
        + 10730777359580538624 * y ^ 7 * (1 - 2 * y) ^ 2
        + 920085908360047104 * y ^ 8 * (1 - 2 * y) ^ 1
        + 594660857276614400 * y ^ 9 * (1 - 2 * y) ^ 0) := by
  rw [closeLine, closeDen, closeNum]
  ring

/-- The two-hole case. -/
theorem closePair_le {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 1 / 2) :
    y ^ 2 * closeLine y + (1 - y) ^ 2 * closeShare (1 - y) ≤ 1 := by
  have hd := closeDen_pos (by linarith : 1 - y ≤ 1)
  have h := closePair_cert y
  have hs : 0 ≤ 1 - 2 * y := by linarith
  have h2 : 0 ≤ 25 * (closeDen (1 - y) - (1 - y) ^ 2 * closeNum (1 - y)
      - y ^ 2 * closeLine y * closeDen (1 - y)) := by
    rw [h]
    positivity
  have e : y ^ 2 * closeLine y + (1 - y) ^ 2 * closeShare (1 - y)
      = (y ^ 2 * closeLine y * closeDen (1 - y) + (1 - y) ^ 2 * closeNum (1 - y))
        / closeDen (1 - y) := by
    rw [closeShare_eq (by linarith)]
    field_simp
  rw [e, div_le_one hd]
  linarith

theorem mul_closeLine_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x * closeLine x ≤ y * closeLine y := by
  have e : y * closeLine y - x * closeLine x = (y - x) * (333 / 100 - 74 / 25 * (x + y)
      + 3 / 5 * (x ^ 2 + x * y + y ^ 2)) := by
    rw [closeLine, closeLine]
    ring
  have h1 : 0 ≤ 3 / 5 * (x ^ 2 + x * y + y ^ 2) := by
    have := hx.trans hxy
    positivity
  have h2 := mul_nonneg (sub_nonneg.2 hxy) (by linarith : 0 ≤ 333 / 100 - 74 / 25 * (x + y)
      + 3 / 5 * (x ^ 2 + x * y + y ^ 2))
  linarith

/-- The one-variable problem behind the theorem. -/
theorem sum_closeShare_le {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 1) : ∑ i, x i ^ 2 * closeShare (x i) ≤ 1 := by
  classical
  have small : ∀ i y, x i ≤ y → y ≤ 1 / 2 →
      x i ^ 2 * closeShare (x i) ≤ x i * (y * closeLine y) := by
    intro i y h1 h2
    calc x i ^ 2 * closeShare (x i) ≤ x i ^ 2 * closeLine (x i) :=
          mul_le_mul_of_nonneg_left (closeShare_le_line (hx i) (h1.trans h2)) (sq_nonneg _)
      _ = x i * (x i * closeLine (x i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_closeLine_mono (hx i) h1 h2) (hx i)
  by_cases hall : ∀ i, x i ≤ 1 / 2
  · calc ∑ i, x i ^ 2 * closeShare (x i) ≤ ∑ i, x i * (1 / 2 * closeLine (1 / 2)) :=
          sum_le_sum fun i _ => small i _ (hall i) le_rfl
      _ = 1 := by
          rw [← sum_mul, hsum]
          norm_num [closeLine]
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hsplit := add_sum_erase univ x (mem_univ k)
    set y := ∑ i ∈ univ.erase k, x i with hy
    have hy0 : 0 ≤ y := sum_nonneg fun i _ => hx i
    have hxk : x k = 1 - y := by linarith
    have h1 : ∑ i ∈ univ.erase k, x i ^ 2 * closeShare (x i) ≤ y * (y * closeLine y) := by
      conv_rhs => rw [hy, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← hy]
      exact small i y (single_le_sum (fun j _ => hx j) hi) (by linarith)
    rw [← add_sum_erase univ _ (mem_univ k), hxk]
    linarith [closePair_le hy0 (by linarith),
      show y * (y * closeLine y) = y ^ 2 * closeLine y by ring]

end Penrose

end
