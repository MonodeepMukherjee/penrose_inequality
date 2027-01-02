/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CloserHoles
public import PenroseInequality.Capacity

/-!
# Brill–Lindquist data at distance between `M / 2` and `M / √2`

`PenroseInequality.CloserHoles` proves the sharp bound `A ≤ 16π M²` when the punctures are at
mutual distance at least `√2 S`, where `S = ∑ α = M / 2`. Here the distance is at least `D S`
with `1 ≤ D ≤ √2`, and the bound is `A ≤ G(D) 16π M²` with the explicit constant

`G(D) = 1 + (11 / 40) (2 - D²)`.

It equals `1` at `D = √2` and `51 / 40 = 1.275` at `D = 1`, so on the whole interval it is
better than the constant `1.3117` of `SharperConstant`. The constant `27 √7 / 64 < 1.1163` of
`FluxConstant` holds at any distance and is smaller than `G(D)` for `D ≤ 1.25`.
The proof has three steps:

* the spheres of `CloserHoles`, with `√2` replaced by `D`, have total area at most `64π S²`
  times `∑ x² (1 + (1 - x) / √(D² - x²))²`, where `x = α / S`;
* each summand is a convex function of `D²`, so it lies below its chord between `D² = 1` and
  `D² = 2` (`near_chord`);
* at `D = 1` the substitution `s = √((1 - x) / (1 + x))` turns the bound into a polynomial
  inequality (`near_endpoint`); at `D = √2` it is `closer_one_variable`.

This concerns time-symmetric data, where Bray's theorem gives the constant `1`. It is not the
general Penrose inequality, and `G` is not claimed to be optimal. The area `A` enters through
`IsEnclosingAreaFloor`; `capacity_le_nearConstant` is the version without such a hypothesis.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric

/-- The constant `G(D) = 1 + (11 / 40) (2 - D²)`. -/
noncomputable def nearConstant (D : ℝ) : ℝ := 1 + 11 / 40 * (2 - D ^ 2)

theorem nearConstant_sqrt_two : nearConstant √2 = 1 := by
  rw [nearConstant, Real.sq_sqrt zero_le_two]
  norm_num

theorem continuous_nearConstant : Continuous nearConstant := by
  unfold nearConstant
  fun_prop

theorem nearConstant_le {D : ℝ} (h1 : 1 ≤ D) : nearConstant D ≤ 51 / 40 := by
  unfold nearConstant
  nlinarith

/-- For `D ≥ 1` the constant is better than the one of `SharperConstant` for any distance. -/
theorem nearConstant_lt_any_distance {D : ℝ} (h1 : 1 ≤ D) :
    nearConstant D < 18 / (128 * Real.log 2 - 75) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  refine (nearConstant_le h1).trans_lt ?_
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- The polynomial inequality behind `near_endpoint`. -/
theorem near_polynomial {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ 22 - 160 * s + 326 * s ^ 2 - 424 * s ^ 4 + 160 * s ^ 5 + 80 * s ^ 6 := by
  have hQ : 0 ≤ 80 * s ^ 4 + 2720 / 13 * s ^ 3 - 51176 / 169 * s ^ 2 - 452928 / 2197 * s
      + 6506278 / 28561 := by
    nlinarith [mul_nonneg h0 (sq_nonneg (s - 9 / 10)), sq_nonneg (s ^ 2 - 81 / 100),
      sq_nonneg (s - 9 / 10), mul_nonneg h0 (sub_nonneg.2 h1)]
  have hr : 0 ≤ 2089350 / 4826809 - 109808 / 371293 * s := by linarith
  have := mul_nonneg (sq_nonneg (s - 4 / 13)) hQ
  linarith

/-- The one-variable inequality at `D = 1`. -/
theorem near_endpoint {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 * (1 + (1 - x) / √(1 - x ^ 2)) ^ 2
      ≤ 101 / 80 * (3 * x ^ 2 - 2 * x ^ 3) + 1 / 80 * x := by
  rcases h1.eq_or_lt with rfl | hx
  · norm_num
  have hp : 0 < 1 - x ^ 2 := by nlinarith
  have he0 : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hp
  set s := (1 - x) / √(1 - x ^ 2) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) he0.le
  have hss : s ^ 2 * (1 + x) = 1 - x := by
    rw [hs, div_pow, Real.sq_sqrt hp.le, div_mul_eq_mul_div, div_eq_iff hp.ne']
    ring
  have hs1 : s ≤ 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hxs : x = (1 - s ^ 2) / (1 + s ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have key : x * (1 + s) ^ 2 ≤ 101 / 80 * (3 * x - 2 * x ^ 2) + 1 / 80 := by
    have h2 : 101 / 80 * (3 * x - 2 * x ^ 2) + 1 / 80 - x * (1 + s) ^ 2
        = (22 - 160 * s + 326 * s ^ 2 - 424 * s ^ 4 + 160 * s ^ 5 + 80 * s ^ 6)
          / (80 * (1 + s ^ 2) ^ 2) := by
      rw [hxs]
      field_simp
      ring
    have h3 := div_nonneg (near_polynomial hs0 hs1)
      (by positivity : 0 ≤ 80 * (1 + s ^ 2) ^ 2)
    linarith
  have := mul_le_mul_of_nonneg_left key h0
  linarith

/-- The tangent line of `u ↦ 1 / √u` lies below the graph. -/
theorem inv_tangent_le {e f : ℝ} (he : 0 < e) (hf : 0 < f) :
    1 / e - (f ^ 2 - e ^ 2) / (2 * e ^ 3) ≤ 1 / f := by
  have h : 1 / f - (1 / e - (f ^ 2 - e ^ 2) / (2 * e ^ 3))
      = (e - f) ^ 2 * (2 * e + f) / (2 * e ^ 3 * f) := by
    field_simp
    ring
  have : 0 ≤ (e - f) ^ 2 * (2 * e + f) / (2 * e ^ 3 * f) := by positivity
  linarith

/-- The summand is a convex function of `w = D²`, so it lies below its chord on `[1, 2]`. -/
theorem near_chord {x w : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hw1 : 1 ≤ w) (hw2 : w ≤ 2) :
    x ^ 2 * (1 + (1 - x) / √(w - x ^ 2)) ^ 2
      ≤ (2 - w) * (x ^ 2 * (1 + (1 - x) / √(1 - x ^ 2)) ^ 2)
        + (w - 1) * (x ^ 2 * (1 + (1 - x) / √(2 - x ^ 2)) ^ 2) := by
  rcases h1.eq_or_lt with rfl | hx
  · norm_num
  have hp : 0 < 1 - x ^ 2 := by nlinarith
  have hl : 0 ≤ 2 - w := by linarith
  have hm : 0 ≤ w - 1 := by linarith
  have he : 0 < √(w - x ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hf : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 hp
  have hg : 0 < √(2 - x ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hee : √(w - x ^ 2) ^ 2 = w - x ^ 2 := Real.sq_sqrt (by linarith)
  have hff : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hp.le
  have hgg : √(2 - x ^ 2) ^ 2 = 2 - x ^ 2 := Real.sq_sqrt (by linarith)
  have t1 := mul_le_mul_of_nonneg_left (inv_tangent_le he hf) hl
  have t2 := mul_le_mul_of_nonneg_left (inv_tangent_le he hg) hm
  rw [hee, hff] at t1
  rw [hee, hgg] at t2
  set e := √(w - x ^ 2)
  set f := √(1 - x ^ 2)
  set g := √(2 - x ^ 2)
  have ht : 1 / e ≤ (2 - w) * (1 / f) + (w - 1) * (1 / g) := by
    have h3 : (2 - w) * (1 / e - (1 - x ^ 2 - (w - x ^ 2)) / (2 * e ^ 3))
        + (w - 1) * (1 / e - (2 - x ^ 2 - (w - x ^ 2)) / (2 * e ^ 3)) = 1 / e := by
      ring
    linarith
  have hx0 : 0 ≤ 1 - x := by linarith
  have h4 : 1 + (1 - x) / e
      ≤ (2 - w) * (1 + (1 - x) / f) + (w - 1) * (1 + (1 - x) / g) := by
    have := mul_le_mul_of_nonneg_left ht hx0
    rw [div_eq_mul_one_div _ e, div_eq_mul_one_div _ f, div_eq_mul_one_div _ g]
    linarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  have h6 : ((2 - w) * (1 + (1 - x) / f) + (w - 1) * (1 + (1 - x) / g)) ^ 2
      ≤ (2 - w) * (1 + (1 - x) / f) ^ 2 + (w - 1) * (1 + (1 - x) / g) ^ 2 := by
    have := mul_nonneg (mul_nonneg hl hm)
      (sq_nonneg ((1 + (1 - x) / f) - (1 + (1 - x) / g)))
    linarith
  have := mul_le_mul_of_nonneg_left (h5.trans h6) (sq_nonneg x)
  linarith

variable {ι : Type*} [Fintype ι]

/-- The scalar bound for any number of masses: `∑ x² (1 + (1 - x) / √(D² - x²))² ≤ G(D)`. -/
theorem sum_near_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) {D : ℝ}
    (hD1 : 1 ≤ D) (hD2 : D ≤ √2) :
    ∑ i, x i ^ 2 * (1 + (1 - x i) / √(D ^ 2 - x i ^ 2)) ^ 2 ≤ nearConstant D := by
  have hw1 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
  have hw2 : D ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by linarith) hD2 2
    rwa [Real.sq_sqrt zero_le_two] at this
  have hl : 0 ≤ 2 - D ^ 2 := by linarith
  have hm : 0 ≤ D ^ 2 - 1 := by linarith
  have hi : ∀ i, x i ^ 2 * (1 + (1 - x i) / √(D ^ 2 - x i ^ 2)) ^ 2
      ≤ (1 + 21 / 80 * (2 - D ^ 2)) * (3 * x i ^ 2 - 2 * x i ^ 3)
        + (2 - D ^ 2) / 80 * x i := by
    intro i
    have hxi : x i ≤ 1 := h1 ▸ single_le_sum (fun k _ => hx k) (mem_univ i)
    have a1 := near_chord (hx i) hxi hw1 hw2
    have a2 := mul_le_mul_of_nonneg_left (near_endpoint (hx i) hxi) hl
    have a3 := mul_le_mul_of_nonneg_left (closer_one_variable (hx i) hxi) hm
    linarith
  have h3 := mul_le_mul_of_nonneg_left (sum_three_sq_sub_two_cube_le hx h1)
    (by positivity : 0 ≤ 1 + 21 / 80 * (2 - D ^ 2))
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, nearConstant]
  linarith

/-- The radius used around a puncture of parameter `a` when `∑ α = S` and the distance is at
least `D S`. For `D = √2` it is `closerRadius S a`. -/
noncomputable def nearRadius (D S a : ℝ) : ℝ :=
  a / (1 + (S - a) / √(D ^ 2 * S ^ 2 - a ^ 2))

theorem nearRadius_pos {D S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : 0 < nearRadius D S a := by
  have := sub_nonneg.2 haS
  unfold nearRadius
  positivity

theorem nearRadius_le {D S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : nearRadius D S a ≤ a := by
  have := sub_nonneg.2 haS
  refine div_le_self ha.le ?_
  have : 0 ≤ (S - a) / √(D ^ 2 * S ^ 2 - a ^ 2) := by positivity
  linarith

theorem nearRadius_lt {D S a : ℝ} (hD : 1 ≤ D) (ha : 0 < a) (haS : a < S) :
    nearRadius D S a < a := by
  have h1 := sub_pos.2 haS
  have hE : 0 < D ^ 2 * S ^ 2 - a ^ 2 := by
    have := one_le_pow₀ (n := 2) hD
    nlinarith [sq_nonneg S]
  have h2 := Real.sqrt_pos.2 hE
  refine div_lt_self ha ?_
  have : 0 < (S - a) / √(D ^ 2 * S ^ 2 - a ^ 2) := by positivity
  linarith

theorem lt_sum_alpha {α : ι → ℝ} (hα : ∀ i, 0 < α i) {i j : ι} (hij : i ≠ j) :
    α i < ∑ k, α k := by
  linarith [add_le_sum_of_ne (fun k => (hα k).le) hij, hα j]

/-- Area of the chosen sphere about the puncture `c i`. -/
theorem conformalSphereArea_near_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {D : ℝ}
    (hD : 1 ≤ D) (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) (i : ι) :
    conformalSphereArea (brillLindquist α c) (c i) (nearRadius D (∑ k, α k) (α i))
      ≤ 64 * π * (α i ^ 2 *
        (1 + (∑ k, α k - α i) / √(D ^ 2 * (∑ k, α k) ^ 2 - α i ^ 2)) ^ 2) := by
  classical
  have hiS := le_sum_alpha hα i
  have hstrict : ∀ j, j ≠ i → α i < ∑ k, α k := fun j hj => lt_sum_alpha hα hj.symm
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  set S := ∑ k, α k
  have hai := hα i
  have hS : 0 < S := hai.trans_le hiS
  have hr0 := nearRadius_pos (D := D) hai hiS
  have hra := nearRadius_le (D := D) hai hiS
  have hrdef : nearRadius D S (α i)
      = α i / (1 + (S - α i) / √(D ^ 2 * S ^ 2 - α i ^ 2)) := rfl
  set r := nearRadius D S (α i)
  have hDD : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hh : 0 ≤ (S - α i) / √(D ^ 2 * S ^ 2 - α i ^ 2) :=
    div_nonneg (sub_nonneg.2 hiS) (Real.sqrt_nonneg _)
  set h := (S - α i) / √(D ^ 2 * S ^ 2 - α i ^ 2) with hhdef
  have hd : ∀ j, j ≠ i → D ^ 2 * S ^ 2 ≤ dist (c i) (c j) ^ 2 := fun j hj => by
    have h1 := pow_le_pow_left₀ (by positivity) (hsep i j hj.symm) 2
    rwa [mul_pow] at h1
  have hlt : ∀ j, j ≠ i → r < dist (c i) (c j) := fun j hj => by
    have h1 := hsep i j hj.symm
    have h2 := hstrict j hj
    nlinarith
  refine (conformalSphereArea_brillLindquist_le (fun j => (hα j).le) i hr0 hlt).trans ?_
  have hterm : ∑ j ∈ univ.erase i, α j / √(dist (c i) (c j) ^ 2 - r ^ 2) ≤ h := by
    rw [hhdef, ← hsum, sum_div]
    refine sum_le_sum fun j hj => ?_
    have h1 := hd j (ne_of_mem_erase hj)
    have h2 := hstrict j (ne_of_mem_erase hj)
    have hE : 0 < D ^ 2 * S ^ 2 - α i ^ 2 := by nlinarith [sq_nonneg S]
    refine div_le_div_of_nonneg_left (hα j).le (Real.sqrt_pos.2 hE) (Real.sqrt_le_sqrt ?_)
    nlinarith
  have har : α i / r = 1 + h := by
    rw [hrdef]
    field_simp
  have hnn : 0 ≤ ∑ j ∈ univ.erase i, α j / √(dist (c i) (c j) ^ 2 - r ^ 2) :=
    sum_nonneg fun j _ => div_nonneg (hα j).le (Real.sqrt_nonneg _)
  rw [har]
  calc _ ≤ 4 * π * (r ^ 2 * (2 * (1 + h)) ^ 4) := by
        gcongr
        linarith
    _ = 64 * π * (α i ^ 2 * (1 + h) ^ 2) := by
        rw [hrdef]
        field_simp
        ring

/-- The chosen spheres have total area at most `G(D) 16π M²`, where `M = 2 ∑ α`. -/
theorem sum_conformalSphereArea_near_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {D : ℝ}
    (hD1 : 1 ≤ D) (hD2 : D ≤ √2)
    (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (brillLindquist α c) (c i) (nearRadius D (∑ k, α k) (α i))
      ≤ nearConstant D * (16 * π * (2 * ∑ k, α k) ^ 2) := by
  have hS0 : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rcases hS0.eq_or_lt with hS | hS
  · have : IsEmpty ι := ⟨fun i => by linarith [hα i, le_sum_alpha hα i]⟩
    simp
  have key : ∀ i, conformalSphereArea (brillLindquist α c) (c i)
      (nearRadius D (∑ k, α k) (α i)) ≤ 64 * π * (∑ k, α k) ^ 2 *
        ((α i / ∑ k, α k) ^ 2 *
          (1 + (1 - α i / ∑ k, α k) / √(D ^ 2 - (α i / ∑ k, α k) ^ 2)) ^ 2) := by
    intro i
    refine (conformalSphereArea_near_le hα hD1 hsep i).trans_eq ?_
    set S := ∑ k, α k
    have h2 : √(D ^ 2 * S ^ 2 - α i ^ 2) = S * √(D ^ 2 - (α i / S) ^ 2) := by
      have : D ^ 2 * S ^ 2 - α i ^ 2 = S ^ 2 * (D ^ 2 - (α i / S) ^ 2) := by
        field_simp
      rw [this, Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
    have h3 : (S - α i) / (S * √(D ^ 2 - (α i / S) ^ 2))
        = (1 - α i / S) / √(D ^ 2 - (α i / S) ^ 2) := by
      rw [← div_div, sub_div, div_self hS.ne']
    have h4 : α i ^ 2 = S ^ 2 * (α i / S) ^ 2 := by field_simp
    rw [h2, h3, h4]
    ring
  have h5 := sum_near_le (x := fun i => α i / ∑ k, α k)
    (fun i => div_nonneg (hα i).le hS0) (by rw [← sum_div, div_self hS.ne']) hD1 hD2
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  ring

/-- **Area bound with a distance-dependent constant.** For Brill–Lindquist data whose punctures
are at mutual distance at least `D ∑ α = D M / 2`, with `1 ≤ D ≤ √2`, the least enclosing area
is at most `(1 + (11 / 40) (2 - D²)) 16π M²`. This concerns time-symmetric data, where Bray's
theorem gives the constant `1`. For the least enclosing area itself see
`area_le_nearConstant` in `PenroseInequality.Sandwich`. -/
theorem brillLindquist_area_le_nearConstant {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {D : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ √2)
    (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    A ≤ nearConstant D * (16 * π * M ^ 2) := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [hM']
  refine (hA (fun i => nearRadius D (∑ k, α k) (α i))
    (fun i => nearRadius_pos (hα i) (le_sum_alpha hα i))
    fun i j hij => closedBall_disjoint_closedBall ?_).trans
    (sum_conformalSphereArea_near_le hα hD1 hD2 hsep)
  have h1 := hsep i j hij
  have h2 := add_le_sum_of_ne (fun k => (hα k).le) hij
  have h3 := nearRadius_lt hD1 (hα i) (lt_sum_alpha hα hij)
  have h4 := nearRadius_lt hD1 (hα j) (lt_sum_alpha hα hij.symm)
  have h5 := le_mul_of_one_le_left hS hD1
  linarith

/-- The same bound for the enclosing capacity, with no hypothesis about an area. -/
theorem capacity_le_nearConstant {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {D : ℝ}
    (hD1 : 1 ≤ D) (hD2 : D ≤ √2)
    (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) :
    (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ nearConstant D * (16 * π * (2 * ∑ i, α i) ^ 2) :=
  brillLindquist_area_le_nearConstant hα hD1 hD2 hsep
    (isCoareaFloor_capacity _ c).isEnclosingAreaFloor (brillLindquist_mass α c)

/-- Penrose form: `√(A / 16π) ≤ √(G(D)) M`. -/
theorem brillLindquist_penrose_near {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {D : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ √2)
    (hsep : ∀ i j, i ≠ j → D * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(nearConstant D) * M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  have hG : 0 ≤ nearConstant D := by
    have := pow_le_pow_left₀ (by linarith) hD2 2
    rw [Real.sq_sqrt zero_le_two] at this
    unfold nearConstant
    linarith
  have hM0 : 0 ≤ M := by rw [hM']; positivity
  rw [penroseMass_le_iff (by positivity), mul_pow, Real.sq_sqrt hG]
  refine (brillLindquist_area_le_nearConstant hα hD1 hD2 hsep hA hM).trans_eq ?_
  ring

end Penrose

end
