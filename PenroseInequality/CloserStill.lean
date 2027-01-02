/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity
public import PenroseInequality.SphericalMean

/-!
# Sharp inequality at distance `0.61 M`

`PenroseInequality.CloserHoles` proves the sharp inequality for Brill–Lindquist data whose
punctures are at mutual distance at least `M / √2 ≈ 0.707 M`. Here `0.61 M` is enough, for any
number of punctures and any positive masses.

The `L⁴` estimate used there fails below `M / √2` when the masses are very unequal, because it
is not exact to first order in the small mass. `conformalSphereArea_le_meanBound` is. With
`S = ∑ α`, `x = αᵢ / S` and the radius `αᵢ / (1 + 4 / 5 (1 - x))`, the area of the sphere about
`cᵢ` is at most `64 π S² g(x)` with an explicit rational function `g` (`separationArea`). The
polynomial `h(y) = y² (3.315 - 2.95 y + 0.64 y²)` satisfies `g(y) ≤ h(y)` and
`g(1 - y) ≤ 1 - h(y)` on `[0, 1 / 2]`, so the areas add up to at most `64 π S² = 16 π M²`.

This is a special case of Bray's theorem on time-symmetric data, not the general Penrose
inequality. Numerically, spheres centred at the punctures stop working near `0.6075 M` for two
equal masses, so this method is almost exhausted. As before, the area `A` enters through a
hypothesis; `Area.area_penrose_separation` in `PenroseInequality.EnclosingSphere` is the version
for the least enclosing area, without it.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric

/-! ### One-variable inequalities -/

/-- Area bound, over `64 π S²`, for the sphere about a puncture with share `x` of the mass. -/
noncomputable def separationArea (x : ℝ) : ℝ :=
  x ^ 2 / (16 * ((9 - 4 * x) / 5) ^ 2) * meanBound (1 + (9 - 4 * x) / 5) (1 - x) (50 / 61)
    (((9 - 4 * x) / 5) ^ 2 / ((61 / 50) ^ 2 * ((9 - 4 * x) / 5) ^ 2 - x ^ 2))

/-- The polynomial that separates the small masses from the large one. -/
noncomputable def separationPoly (y : ℝ) : ℝ :=
  y ^ 2 * (663 / 200 - 59 / 20 * y + 16 / 25 * y ^ 2)

theorem separation_denom_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < (61 / 50) ^ 2 * ((9 - 4 * x) / 5) ^ 2 - x ^ 2 := by
  nlinarith

theorem separationArea_le_poly {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    separationArea y ≤ separationPoly y := by
  have hw : 0 < 9 - 4 * y := by linarith
  have hW := separation_denom_pos h0 (by linarith)
  have hz : 0 ≤ 1 / 2 - y := by linarith
  have key : separationPoly y - separationArea y = y ^ 2 * (
        31521838835831832 / 19073486328125 * (1 / 2 - y) ^ 8
        + 1783669127042799144 / 95367431640625 * y ^ 1 * (1 / 2 - y) ^ 7
        + 5842615684139498376 / 95367431640625 * y ^ 2 * (1 / 2 - y) ^ 6
        + 9198225677600601912 / 95367431640625 * y ^ 3 * (1 / 2 - y) ^ 5
        + 324021254991914252 / 3814697265625 * y ^ 4 * (1 / 2 - y) ^ 4
        + 167151935789313904 / 3814697265625 * y ^ 5 * (1 / 2 - y) ^ 3
        + 1241740616540485512 / 95367431640625 * y ^ 6 * (1 / 2 - y) ^ 2
        + 193896609328897648 / 95367431640625 * y ^ 7 * (1 / 2 - y) ^ 1
        + 12055384147525916 / 95367431640625 * y ^ 8)
      / (16 * ((9 - 4 * y) / 5) ^ 2 * (61 / 50) ^ 2 *
        ((61 / 50) ^ 2 * ((9 - 4 * y) / 5) ^ 2 - y ^ 2) ^ 2) := by
    rw [separationPoly, separationArea, meanBound]
    have h2 := hW.ne'
    set W := (61 / 50) ^ 2 * ((9 - 4 * y) / 5) ^ 2 - y ^ 2 with hWd
    have h3 := hw.ne'
    set w := 9 - 4 * y with hwd
    field_simp
    rw [hWd, hwd]
    ring
  have h3 : 0 ≤ separationPoly y - separationArea y := by
    rw [key]
    positivity
  linarith

theorem separationArea_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    separationArea (1 - y) ≤ 1 - separationPoly y := by
  have hw : 0 < 9 - 4 * (1 - y) := by linarith
  have hW := separation_denom_pos (x := 1 - y) (by linarith) (by linarith)
  have hz : 0 ≤ 1 / 2 - y := by linarith
  have key : 1 - separationPoly y - separationArea (1 - y) = y * (
        256090703616 / 244140625 * (1 / 2 - y) ^ 9
        + 95856263733384 / 6103515625 * y ^ 1 * (1 / 2 - y) ^ 8
        + 2732686142199672 / 30517578125 * y ^ 2 * (1 / 2 - y) ^ 7
        + 38467858157179784 / 152587890625 * y ^ 3 * (1 / 2 - y) ^ 6
        + 294371162001591672 / 762939453125 * y ^ 4 * (1 / 2 - y) ^ 5
        + 1241351769138732396 / 3814697265625 * y ^ 5 * (1 / 2 - y) ^ 4
        + 2691296846801328976 / 19073486328125 * y ^ 6 * (1 / 2 - y) ^ 3
        + 2353713362382191448 / 95367431640625 * y ^ 7 * (1 / 2 - y) ^ 2
        + 47211073621620672 / 95367431640625 * y ^ 8 * (1 / 2 - y) ^ 1
        + 12055384147525916 / 95367431640625 * y ^ 9)
      / (16 * ((9 - 4 * (1 - y)) / 5) ^ 2 * (61 / 50) ^ 2 *
        ((61 / 50) ^ 2 * ((9 - 4 * (1 - y)) / 5) ^ 2 - (1 - y) ^ 2) ^ 2) := by
    rw [separationPoly, separationArea, meanBound]
    have h2 := hW.ne'
    set W := (61 / 50) ^ 2 * ((9 - 4 * (1 - y)) / 5) ^ 2 - (1 - y) ^ 2 with hWd
    have h3 := hw.ne'
    set w := 9 - 4 * (1 - y) with hwd
    field_simp
    rw [hWd, hwd]
    ring
  have h3 : 0 ≤ 1 - separationPoly y - separationArea (1 - y) := by
    rw [key]
    positivity
  linarith

/-- `separationPoly x / x` increases on `[0, 1 / 2]`. -/
theorem separationPoly_le_mul {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    separationPoly x ≤ x * (y * (663 / 200 - 59 / 20 * y + 16 / 25 * y ^ 2)) := by
  have h1 : 0 ≤ x * (y - x) := mul_nonneg h0 (sub_nonneg.2 hxy)
  have h2 : 0 ≤ 663 / 200 - 59 / 20 * (x + y) + 16 / 25 * (x ^ 2 + x * y + y ^ 2) := by
    have := mul_nonneg h0 (h0.trans hxy)
    nlinarith [sq_nonneg x, sq_nonneg y]
  have h3 : x * (y * (663 / 200 - 59 / 20 * y + 16 / 25 * y ^ 2)) - separationPoly x
      = x * (y - x) * (663 / 200 - 59 / 20 * (x + y) + 16 / 25 * (x ^ 2 + x * y + y ^ 2)) := by
    rw [separationPoly]
    ring
  have := mul_nonneg h1 h2
  linarith

variable {ι : Type*} [Fintype ι]

/-- The area bounds of all the spheres add up to at most `1`. -/
theorem sum_separationArea_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∑ i, separationArea (x i) ≤ 1 := by
  classical
  by_cases h : ∀ i, x i ≤ 1 / 2
  · calc ∑ i, separationArea (x i) ≤ ∑ i, x i := by
          refine sum_le_sum fun i _ => (separationArea_le_poly (hx i) (h i)).trans ?_
          refine (separationPoly_le_mul (hx i) (h i) le_rfl).trans ?_
          have := hx i
          linarith
      _ = 1 := h1
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hsum : ∑ j ∈ univ.erase i, x j = 1 - x i := by
      rw [← h1, ← add_sum_erase univ x (mem_univ i)]
      ring
    have hle : ∀ j ∈ univ.erase i, x j ≤ 1 - x i := fun j hj => by
      rw [← hsum]
      exact single_le_sum (fun k _ => hx k) hj
    have hy : 0 ≤ 1 - x i := by
      rw [← hsum]
      exact sum_nonneg fun k _ => hx k
    have h2 : ∑ j ∈ univ.erase i, separationArea (x j) ≤ separationPoly (1 - x i) := by
      calc _ ≤ ∑ j ∈ univ.erase i, x j * ((1 - x i) *
            (663 / 200 - 59 / 20 * (1 - x i) + 16 / 25 * (1 - x i) ^ 2)) := by
            refine sum_le_sum fun j hj => ?_
            have h3 := hle j hj
            exact (separationArea_le_poly (hx j) (by linarith)).trans
              (separationPoly_le_mul (hx j) h3 (by linarith))
        _ = _ := by
            rw [← sum_mul, hsum, separationPoly]
            ring
    have h4 := separationArea_one_sub_le hy (by linarith)
    rw [sub_sub_cancel] at h4
    rw [← add_sum_erase univ _ (mem_univ i)]
    linarith

/-! ### The spheres -/

/-- The radius about a puncture of parameter `a` when `∑ α = S`. -/
noncomputable def separationRadius (S a : ℝ) : ℝ := a / ((9 - 4 * (a / S)) / 5)

theorem separationRadius_pos {S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : 0 < separationRadius S a := by
  have h : a / S ≤ 1 := (div_le_one (ha.trans_le haS)).2 haS
  exact div_pos ha (by linarith)

theorem separationRadius_le {S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : separationRadius S a ≤ a := by
  have h : a / S ≤ 1 := (div_le_one (ha.trans_le haS)).2 haS
  exact div_le_self ha.le (by linarith)

theorem conformalSphereArea_separation_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) (i : ι) :
    conformalSphereArea (brillLindquist α c) (c i) (separationRadius (∑ k, α k) (α i))
      ≤ 64 * π * (∑ k, α k) ^ 2 * separationArea (α i / ∑ k, α k) := by
  classical
  have hiS := le_sum_alpha hα i
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  set S := ∑ k, α k
  have hai := hα i
  have hS : 0 < S := hai.trans_le hiS
  have hr0 := separationRadius_pos hai hiS
  have hra := separationRadius_le hai hiS
  have hx0 : 0 < α i / S := div_pos hai hS
  have hx1 : α i / S ≤ 1 := (div_le_one hS).2 hiS
  have hrdef : separationRadius S (α i) = S * (α i / S / ((9 - 4 * (α i / S)) / 5)) := by
    rw [separationRadius]
    field_simp
  have hax : α i = S * (α i / S) := by field_simp
  have hW := separation_denom_pos hx0.le hx1
  have hw : 0 < (9 - 4 * (α i / S)) / 5 := by linarith
  set r := separationRadius S (α i)
  have hψ : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (c i + r • (ω : E3))
      = (1 + α i / r) + ∑ j ∈ univ.erase i, α j / ‖c i + r • (ω : E3) - c j‖ := fun ω => by
    rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i), ← add_assoc, add_sub_cancel_left,
      norm_smul, norm_eq_of_mem_sphere ω, mul_one, norm_of_nonneg hr0.le]
  have h := conformalSphereArea_le_meanBound (univ.erase i) (ψ := brillLindquist α c)
    (p := c i) (b := α) (c := c) (r := r) (A := 1 + α i / r) (e := 1 / (61 / 50 * S))
    (q := 1 / ((61 / 50 * S) ^ 2 - r ^ 2)) hr0 (by positivity) (by positivity)
    (fun j _ => (hα j).le) hψ fun j hj => ?_
  · refine h.trans_eq ?_
    rw [hsum]
    set x := α i / S
    set w := (9 - 4 * x) / 5 with hwdef
    have h1 : α i / r = w := by
      rw [hrdef, hax]
      field_simp
    have h2 : (61 / 50 * S) ^ 2 - r ^ 2 = S ^ 2 * (((61 / 50) ^ 2 * w ^ 2 - x ^ 2) / w ^ 2) := by
      rw [hrdef]
      field_simp
    rw [h1, h2, separationArea, ← hwdef, hrdef, hax, meanBound, meanBound]
    have h3 := hW.ne'
    set W := (61 / 50) ^ 2 * w ^ 2 - x ^ 2
    field_simp
    ring
  · have h1 := hsep i j (ne_of_mem_erase hj).symm
    have h2 : r < 61 / 50 * S := by linarith
    have h3 : 0 < (61 / 50 * S) ^ 2 - r ^ 2 := by nlinarith
    refine ⟨r, dist (c i) (c j), hr0.le, by linarith, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · gcongr
    · gcongr

/-- The chosen spheres have total area at most `16π M²`, where `M = 2 ∑ α`. -/
theorem sum_conformalSphereArea_separation_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (brillLindquist α c) (c i) (separationRadius (∑ k, α k) (α i))
      ≤ 16 * π * (2 * ∑ k, α k) ^ 2 := by
  have hS0 : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rcases hS0.eq_or_lt with hS | hS
  · have : IsEmpty ι := ⟨fun i => by linarith [hα i, le_sum_alpha hα i]⟩
    simp
  have h := sum_separationArea_le (x := fun i => α i / ∑ k, α k)
    (fun i => div_nonneg (hα i).le hS0) (by rw [← sum_div, div_self hS.ne'])
  calc _ ≤ ∑ i, 64 * π * (∑ k, α k) ^ 2 * separationArea (α i / ∑ k, α k) :=
        sum_le_sum fun i _ => conformalSphereArea_separation_le hα hsep i
    _ ≤ 64 * π * (∑ k, α k) ^ 2 * 1 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = 16 * π * (2 * ∑ k, α k) ^ 2 := by ring

/-- **Sharp Penrose inequality at distance `0.61 M`.** For Brill–Lindquist data with any number
of punctures and any positive masses, at mutual distance at least `1.22 ∑ α = 0.61 M`, the least
enclosing area `A` satisfies `√(A / 16π) ≤ M`. This is a special case of Bray's theorem on
time-symmetric data, not the general Penrose inequality. That the least enclosing area
satisfies `hA` is on paper only. -/
theorem brillLindquist_penrose_separation {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [hM', penroseMass_le_iff (by positivity)]
  refine (hA (fun i => separationRadius (∑ k, α k) (α i))
    (fun i => separationRadius_pos (hα i) (le_sum_alpha hα i))
    fun i j hij => closedBall_disjoint_closedBall ?_).trans
    (sum_conformalSphereArea_separation_le hα hsep)
  have h1 := hsep i j hij
  have h2 := add_le_sum_of_ne (fun k => (hα k).le) hij
  have h3 := separationRadius_le (hα i) (le_sum_alpha hα i)
  have h4 := separationRadius_le (hα j) (le_sum_alpha hα j)
  linarith [hα i, hα j]

/-- The same for the capacity, with no hypothesis about an area. -/
theorem capacity_penrose_separation {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  brillLindquist_penrose_separation hα hsep (isCoareaFloor_capacity _ c).isEnclosingAreaFloor
    (brillLindquist_mass α c)

end Penrose

end
