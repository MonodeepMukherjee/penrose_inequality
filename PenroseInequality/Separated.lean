/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrillLindquist

/-!
# Separated black holes: distance `M` is enough

For Brill–Lindquist data with `S = ∑ α` and `M = 2 S`, the coordinate spheres `|x - c i| = α i`
have total area at most `16π M²` as soon as all distances are at least `2 S = M`. This improves
the distance `3 S` of `brillLindquist_penrose`. There each sphere was bounded separately by its
share of the mass; here only the sum is bounded.

With `x = α i / S`, the area of sphere `i` is at most `64π S² g(x)`, where
`g(x) = x² ((5 - 3x) / (2 (2 - x)))⁴`. So the claim is `∑ g(xᵢ) ≤ 1` when `∑ xᵢ = 1`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

/-- `sepShare x * x` is the share of sphere `i` in `64π S²`, where `x = α i / S`. -/
noncomputable def sepShare (x : ℝ) : ℝ := x * ((5 - 3 * x) / (2 * (2 - x))) ^ 4

theorem sepShare_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sepShare x := by
  rw [sepShare]
  positivity

/-- `sepShare` is increasing on `[0, 1/2]`. -/
theorem sepShare_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    sepShare x ≤ sepShare y := by
  have h2x : 0 < 2 - x := by linarith
  have h2y : 0 < 2 - y := by linarith
  have h5y : 0 < 5 - 3 * y := by linarith
  have h5x : 0 < 5 - 3 * x := by linarith
  set q := (5 - 3 * y) / (2 * (2 - y)) with hq
  have hq0 : 0 < q := by positivity
  have h1 : (5 - 3 * x) / (2 * (2 - x)) ≤ q * (1 + (y - x) / 5) := by
    have e : q * (1 + (y - x) / 5) - (5 - 3 * x) / (2 * (2 - x))
        = (y - x) * ((5 - 3 * y) * (2 - x) - 5) / (10 * (2 - y) * (2 - x)) := by
      rw [hq]
      field_simp
      ring
    have h3 : 0 ≤ (5 - 3 * y) * (2 - x) - 5 := by nlinarith
    have h4 : 0 ≤ (y - x) * ((5 - 3 * y) * (2 - x) - 5) / (10 * (2 - y) * (2 - x)) :=
      div_nonneg (mul_nonneg (by linarith) h3) (by positivity)
    linarith
  have h5 : x * (1 + (y - x) / 5) ^ 4 ≤ y := by
    obtain ⟨t, rfl⟩ : ∃ t, y = x + t := ⟨y - x, by ring⟩
    have ht : 0 ≤ t := by linarith
    have ht2 : t ≤ 1 / 2 := by linarith
    have h6 : (1 + (x + t - x) / 5) ^ 4 ≤ 1 + 2 * t := by
      have h7 : (1 + (x + t - x) / 5) ^ 2 ≤ 1 + t / 2 := by nlinarith
      calc (1 + (x + t - x) / 5) ^ 4 = ((1 + (x + t - x) / 5) ^ 2) ^ 2 := by ring
        _ ≤ (1 + t / 2) ^ 2 := by gcongr
        _ ≤ 1 + 2 * t := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hx]
  calc sepShare x ≤ x * (q * (1 + (y - x) / 5)) ^ 4 := by
        rw [sepShare]
        gcongr
    _ = x * (1 + (y - x) / 5) ^ 4 * q ^ 4 := by ring
    _ ≤ y * q ^ 4 := by gcongr

/-- The two-hole case, which is the worst one. -/
theorem sepShare_pair {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 1 / 2) :
    y * sepShare y + (1 - y) * sepShare (1 - y) ≤ 1 := by
  have h1 : 0 < 2 - y := by linarith
  have h2 : 0 < 1 + y := by linarith
  have h2' : 0 < 2 - (1 - y) := by linarith
  have e : 1 - (y * sepShare y + (1 - y) * sepShare (1 - y))
      = y ^ 2 * (271 + 152 * y - 1228 * y ^ 2 - 88 * y ^ 3 + 1994 * y ^ 4 - 712 * y ^ 5
        - 1037 * y ^ 6 + 810 * y ^ 7 - 162 * y ^ 8) / (16 * (1 + y) ^ 4 * (2 - y) ^ 4) := by
    have h3 : (2 : ℝ) - (1 - y) = 1 + y := by ring
    rw [sepShare, sepShare, h3]
    field_simp
    ring
  have h4 : 0 ≤ 271 + 152 * y - 1228 * y ^ 2 := by nlinarith
  have h5 : 40 ≤ 271 + 152 * y - 1228 * y ^ 2 := by nlinarith
  have h6 : y ^ 3 ≤ 1 / 8 := by
    calc y ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ = _ := by norm_num
  have h7 : 0 ≤ y ^ 4 * (1994 - 712 * y - 1037 * y ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  have h8 : 0 ≤ y ^ 7 * (810 - 162 * y) := mul_nonneg (by positivity) (by linarith)
  have h9 : 0 ≤ 271 + 152 * y - 1228 * y ^ 2 - 88 * y ^ 3 + 1994 * y ^ 4 - 712 * y ^ 5
      - 1037 * y ^ 6 + 810 * y ^ 7 - 162 * y ^ 8 := by nlinarith
  have h10 := div_nonneg (mul_nonneg (sq_nonneg y) h9)
    (by positivity : 0 ≤ 16 * (1 + y) ^ 4 * (2 - y) ^ 4)
  linarith

variable {ι : Type*} [Fintype ι]

/-- The one-variable problem behind the theorem. -/
theorem sum_mul_sepShare_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 1) :
    ∑ i, x i * sepShare (x i) ≤ 1 := by
  classical
  by_cases hall : ∀ i, x i ≤ 1 / 2
  · have h1 : sepShare (1 / 2) ≤ 1 := by norm_num [sepShare]
    calc ∑ i, x i * sepShare (x i) ≤ ∑ i, x i * 1 := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((sepShare_mono (hx i) (hall i) le_rfl).trans h1) (hx i)
      _ = 1 := by simpa using hsum
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hsplit := add_sum_erase univ x (mem_univ k)
    set y := ∑ i ∈ univ.erase k, x i with hy
    have hy0 : 0 ≤ y := sum_nonneg fun i _ => hx i
    have hxk : x k = 1 - y := by linarith
    have h1 : ∑ i ∈ univ.erase k, x i * sepShare (x i) ≤ y * sepShare y := by
      rw [hy, sum_mul]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hx i)
      exact sepShare_mono (hx i) (single_le_sum (fun j _ => hx j) hi) (by linarith)
    rw [← add_sum_erase univ _ (mem_univ k), hxk]
    linarith [sepShare_pair hy0 (by linarith)]

/-- On the sphere of radius `α i` about `c i`, with all distances at least `2 ∑ α`. -/
theorem brillLindquist_le_of_two {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 2 * ∑ k, α k ≤ dist (c i) (c j)) (i : ι)
    (ω : sphere (0 : E3) 1) :
    brillLindquist α c (c i + α i • (ω : E3))
      ≤ 2 + (∑ k, α k - α i) / (2 * ∑ k, α k - α i) := by
  classical
  have hω : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
  have hpos : 0 < 2 * ∑ k, α k - α i := by linarith [hα i]
  have hself : α i / ‖c i + α i • (ω : E3) - c i‖ = 1 := by
    rw [add_sub_cancel_left, norm_smul, hω, mul_one, norm_of_nonneg (hα i).le,
      div_self (hα i).ne']
  have hother : ∀ j ∈ univ.erase i,
      α j / ‖c i + α i • (ω : E3) - c j‖ ≤ α j / (2 * ∑ k, α k - α i) := by
    intro j hj
    have hd := hsep i j (ne_of_mem_erase hj).symm
    have h1 : dist (c i) (c j) ≤ ‖c i + α i • (ω : E3) - c j‖ + α i := by
      have h2 := norm_sub_le (c i + α i • (ω : E3) - c j) (α i • (ω : E3))
      rw [norm_smul, hω, mul_one, norm_of_nonneg (hα i).le] at h2
      rw [dist_eq_norm]
      convert h2 using 2
      abel
    have := (hα j).le
    gcongr
    linarith
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  calc brillLindquist α c (c i + α i • (ω : E3))
      = 1 + (1 + ∑ j ∈ univ.erase i, α j / ‖c i + α i • (ω : E3) - c j‖) := by
        rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i), hself]
    _ ≤ 1 + (1 + ∑ j ∈ univ.erase i, α j / (2 * ∑ k, α k - α i)) := by
        have := sum_le_sum hother
        linarith
    _ = 2 + (∑ k, α k - α i) / (2 * ∑ k, α k - α i) := by
        rw [← sum_div, hsum]
        ring

/-- The spheres `|x - c i| = α i` have total area at most `16π M²`, where `M = 2 ∑ α`. -/
theorem sum_conformalSphereArea_le_of_two [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) (hsep : ∀ i j, i ≠ j → 2 * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ 16 * π * (2 * ∑ k, α k) ^ 2 := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  have key : ∀ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ 64 * π * S ^ 2 * (α i / S * sepShare (α i / S)) := by
    intro i
    have hiS : α i ≤ S := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
    have hpos : ∀ ω : sphere (0 : E3) 1,
        0 ≤ brillLindquist α c (c i + α i • (ω : E3)) := fun ω =>
      add_nonneg zero_le_one (sum_nonneg fun j _ => div_nonneg (hα j).le (norm_nonneg _))
    refine (conformalSphereArea_le hpos (brillLindquist_le_of_two hα hsep i)).trans
      (le_of_eq ?_)
    have h1 : 0 < 2 * S - α i := by linarith [hα i]
    have h2 : 2 + (S - α i) / (2 * S - α i)
        = 2 * ((5 - 3 * (α i / S)) / (2 * (2 - α i / S))) := by
      have h3 : 2 - α i / S = (2 * S - α i) / S := by field_simp
      rw [h3]
      field_simp
      ring
    rw [← hSdef, h2, sepShare]
    generalize (5 - 3 * (α i / S)) / (2 * (2 - α i / S)) = w
    field_simp
    ring
  have hsum : ∑ i, α i / S = 1 := by rw [← sum_div, div_self hS.ne']
  calc ∑ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ ∑ i, 64 * π * S ^ 2 * (α i / S * sepShare (α i / S)) := sum_le_sum fun i _ => key i
    _ = 64 * π * S ^ 2 * ∑ i, α i / S * sepShare (α i / S) := by rw [mul_sum]
    _ ≤ 64 * π * S ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (sum_mul_sepShare_le (fun i => div_nonneg (hα i).le hS.le) hsum) (by positivity)
    _ = 16 * π * (2 * S) ^ 2 := by ring

/-- **Sharp Penrose inequality for black holes at distance at least `M`.** For Brill–Lindquist
data whose punctures are at mutual distance at least `2 ∑ α = M`, the least enclosing area `A`
satisfies `√(A / 16π) ≤ M`. -/
theorem brillLindquist_penrose_of_two [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) (hsep : ∀ i j, i ≠ j → 2 * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  rw [hM', penroseMass_le_iff (by positivity)]
  refine (hA α hα fun i j hij => closedBall_disjoint_closedBall ?_).trans
    (sum_conformalSphereArea_le_of_two hα hsep)
  classical
  have h1 := hsep i j hij
  have h2 : ∑ k ∈ {i, j}, α k ≤ ∑ k, α k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hα k).le
  rw [sum_pair hij] at h2
  linarith

end Penrose

end
