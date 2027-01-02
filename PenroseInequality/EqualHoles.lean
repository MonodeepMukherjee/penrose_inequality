/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AreaComparison

/-!
# Equal black holes: the sharp bound at smaller distances

For `n` equal Brill–Lindquist holes, `αᵢ = a` and `M = 2na`, put a sphere of radius `a / √n` about
every puncture. If all distances are at least `a √((1 + √n)² + 1 / n)`, each sphere has area at
most `64π n a²`, so the total is at most `64π n² a² = 16π M²`. The distance needed is
`0.466 M` for three holes and decreases like `M / (2 √n)`. For arbitrary masses
`PenroseInequality.CloserStill` needs `0.61 M`. For two equal holes `PenroseInequality.TwoHoles` is
better: it needs no condition.

This is a special case of Bray's theorem on time-symmetric data, which needs no condition on
the distances. It is not the general Penrose inequality.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric
open scoped ENNReal

/-- The distance that suffices for `n` equal holes, in units of `a = M / (2n)`. -/
noncomputable def equalDistance (n : ℕ) : ℝ := √((1 + √n) ^ 2 + 1 / n)

/-- Three equal holes: `d ≥ 0.466 M` suffices, as `M = 6a`. -/
theorem equalDistance_three_lt : equalDistance 3 < 6 * 0.466 := by
  have h : √((3 : ℕ) : ℝ) < 1.73206 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  rw [equalDistance, sqrt_lt' (by norm_num)]
  have h0 := Real.sqrt_nonneg ((3 : ℕ) : ℝ)
  have h1 := pow_lt_pow_left₀ (add_lt_add_right h 1) (by positivity) two_ne_zero
  norm_num at h1 ⊢
  linarith

variable {ι : Type*} [Fintype ι] {a : ℝ} {c : ι → E3}

/-- The square of the separation condition. -/
theorem equal_sq_le_dist_sq (ha : 0 < a) {d : ℝ}
    (hd : a * equalDistance (Fintype.card ι) ≤ d) :
    a ^ 2 * (1 + √(Fintype.card ι)) ^ 2 + a ^ 2 / Fintype.card ι ≤ d ^ 2 := by
  have h := pow_le_pow_left₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) hd 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h
  exact le_of_eq_of_le (by ring) h

/-- Each sphere of radius `a / √n` has area at most `64π n a²`. -/
theorem conformalSphereArea_equal_le (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a * equalDistance (Fintype.card ι) ≤ dist (c i) (c j)) (i : ι) :
    conformalSphereArea (brillLindquist (fun _ => a) c) (c i) (a / √(Fintype.card ι))
      ≤ 64 * π * (Fintype.card ι * a ^ 2) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hcard : ((univ.erase i).card : ℝ) = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by exact_mod_cast hn),
      Nat.cast_one]
  have hd : ∀ j, j ≠ i → a ^ 2 * (1 + √(Fintype.card ι)) ^ 2 + a ^ 2 / Fintype.card ι
      ≤ dist (c i) (c j) ^ 2 := fun j hj => equal_sq_le_dist_sq ha (hsep i j hj.symm)
  generalize (Fintype.card ι : ℝ) = n at *
  have hq : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hq1 : 1 ≤ √n := Real.one_le_sqrt.2 hn
  have hr2 : (a / √n) ^ 2 = a ^ 2 / n := by rw [div_pow, hq]
  have hr0 : 0 < a / √n := by positivity
  have hE : 0 < a * (1 + √n) := by positivity
  have hlt : ∀ j, j ≠ i → a / √n < dist (c i) (c j) := fun j hj => by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    have h1 := hd j hj
    have h2 : 0 < a ^ 2 * (1 + √n) ^ 2 := by positivity
    linarith
  refine (conformalSphereArea_brillLindquist_le (fun _ => ha.le) i hr0 hlt).trans ?_
  have hterm : ∑ j ∈ univ.erase i, a / √(dist (c i) (c j) ^ 2 - (a / √n) ^ 2) ≤ √n - 1 := by
    have h1 : ∀ j ∈ univ.erase i, a / √(dist (c i) (c j) ^ 2 - (a / √n) ^ 2)
        ≤ a / (a * (1 + √n)) := fun j hj => by
      refine div_le_div_of_nonneg_left ha.le hE (Real.le_sqrt_of_sq_le ?_)
      have := hd j (ne_of_mem_erase hj)
      rw [hr2, mul_pow]
      linarith
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, hcard]
    field_simp
    linarith
  have hnn : 0 ≤ ∑ j ∈ univ.erase i, a / √(dist (c i) (c j) ^ 2 - (a / √n) ^ 2) :=
    sum_nonneg fun j _ => div_nonneg ha.le (Real.sqrt_nonneg _)
  have har : a / (a / √n) = √n := by field_simp
  rw [har]
  calc _ ≤ 4 * π * ((a / √n) ^ 2 * (2 * √n) ^ 4) := by
        gcongr
        linarith
    _ = 64 * π * (√n ^ 2 * a ^ 2) := by
        field_simp
        ring
    _ = _ := by rw [hq]

/-- **Sharp Penrose inequality for `n` equal holes**, for any number `A` that is at most the
area of each family of disjoint spheres about the punctures. -/
theorem brillLindquist_penrose_equal (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a * equalDistance (Fintype.card ι) ≤ dist (c i) (c j)) {A : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist (fun _ => a) c) c A) :
    penroseMass A ≤ 2 * (Fintype.card ι * a) := by
  rw [penroseMass_le_iff (by positivity)]
  refine (hA (fun _ => a / √(Fintype.card ι)) (fun i => ?_) fun i j hij =>
    closedBall_disjoint_closedBall ?_).trans
      ((sum_le_sum fun i _ => conformalSphereArea_equal_le ha hsep i).trans (le_of_eq ?_))
  · have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    positivity
  · have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    have h := equal_sq_le_dist_sq (ι := ι) ha (hsep i j hij)
    generalize (Fintype.card ι : ℝ) = n at *
    have hq1 : 1 ≤ √n := Real.one_le_sqrt.2 hn
    have h1 : a / √n ≤ a := div_le_self ha.le hq1
    have h2 : 0 < a ^ 2 / n := by positivity
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    have h3 : (a / √n + a / √n) ^ 2 ≤ a ^ 2 * (1 + √n) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith
    linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    ring

/-- **Equal holes, for the least enclosing area itself:** `√(A / 16π) ≤ M = 2na` if all
distances are at least `a √((1 + √n)² + 1 / n)`. -/
theorem area_penrose_equal (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a * equalDistance (Fintype.card ι) ≤ dist (c i) (c j)) :
    penroseMass (Area.leastEnclosingArea (brillLindquist (fun _ => a) c) c).toReal
      ≤ 2 * (Fintype.card ι * a) :=
  brillLindquist_penrose_equal ha hsep (Area.isCoareaFloor_area fun _ => ha).isEnclosingAreaFloor

/-- The same for the least perimeter over open sets. -/
theorem perimeter_penrose_equal [Nonempty ι] (ha : 0 < a)
    (hsep : ∀ i j, i ≠ j → a * equalDistance (Fintype.card ι) ≤ dist (c i) (c j)) :
    penroseMass (enclosingPerimeter (brillLindquist (fun _ => a) c) c).toReal
      ≤ 2 * (Fintype.card ι * a) :=
  (penroseMass_perimeter_le fun _ => ha).trans
    (brillLindquist_penrose_equal ha hsep (isCoareaFloor_capacity _ c).isEnclosingAreaFloor)

end Penrose

end
