/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EggNear
public import PenroseInequality.EggFar

/-!
# Two black holes, each with at least 20% of the mass: the sharp inequality at every distance

* `egg_holes_capacity`: `√(C / 16π) ≤ M` for two Brill–Lindquist holes at any distance, when
  each has at least 20% of the total mass;
* `egg_holes_perimeter`, `Area.egg_holes_area`: the same for the least enclosing perimeter and
  area.

From 30% on this is `unequal_holes_capacity`, and from distance `61 M / 100` on it is
`capacity_penrose_separation`. In the remaining cases one egg-shaped surface around both holes
has area at most `16 π M²`. This is a special case of Bray's theorem. For close holes the area of
their common horizon is not bounded here.
-/

@[expose] public section

namespace Penrose

open Real Set Finset PolyCheck

/-- A coarea floor of two holes at distance at most `1.22 S`, the lighter one with 20% to 30% of
`S = α i + α j`, is at most `64 π S²`. -/
theorem IsCoareaFloor.egg_holes_le {α : Fin 2 → ℝ} {c : Fin 2 → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) {i j : Fin 2} (hij : i ≠ j)
    (hS : 0 < α i + α j) (h2 : 1 / 5 * (α i + α j) ≤ α i) (h3 : α i ≤ 3 / 10 * (α i + α j))
    (hd : dist (c i) (c j) ≤ 61 / 50 * (α i + α j)) : A ≤ 64 * π * (α i + α j) ^ 2 := by
  set S := α i + α j with hSdef
  set Y := 10 * (α i / S) - 2 with hY
  set d := dist (c i) (c j) / S with hdS
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 61 / 50 := (div_le_iff₀ hS).2 hd
  have hq0 : 1 / 5 ≤ α i / S := (le_div_iff₀ hS).2 h2
  have hq1 : α i / S ≤ 3 / 10 := (div_le_iff₀ hS).2 h3
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : Y ≤ 1 := by linarith
  have hi : α i = S * ((2 + Y) / 10) := by rw [hY]; field_simp; ring
  have hj : α j = S * (1 - (2 + Y) / 10) := by rw [mul_sub, ← hi, mul_one, hSdef]; ring
  have hdd : dist (c i) (c j) = S * d := by rw [hdS]; field_simp
  rcases le_total d (4 / 5) with h | h
  · have ha : EggNear.box.aR (5 / 4 * d) = d / 2 := by
      simp [EggBox.aR, EggNear.box, eval1]; ring
    have hb : EggNear.box.bR (5 / 4 * d) = d / 2 := by
      simp [EggBox.bR, EggNear.box, eval1]; ring
    have hq : EggNear.box.qR Y = (2 + Y) / 10 := by
      simp [EggBox.qR, EggNear.box, eval1]; ring
    exact EggNear.valid.le (X := 5 / 4 * d) (by positivity) (by linarith) hY0 hY1
      (by rw [ha]; positivity) (by rw [hb]; positivity) (by rw [hq]; positivity)
      (by rw [hq]; linarith) hA hij hS (by rw [hq, hi]) (by rw [hq, hj])
      (by rw [ha, hb, hdd]; ring)
  · have ha : EggFar.box.aR (50 / 21 * (d - 4 / 5)) = 2 / 5 * d := by
      simp [EggBox.aR, EggFar.box, eval1]; ring
    have hb : EggFar.box.bR (50 / 21 * (d - 4 / 5)) = 3 / 5 * d := by
      simp [EggBox.bR, EggFar.box, eval1]; ring
    have hq : EggFar.box.qR Y = (2 + Y) / 10 := by
      simp [EggBox.qR, EggFar.box, eval1]; ring
    exact EggFar.valid.le (X := 50 / 21 * (d - 4 / 5)) (by linarith) (by linarith) hY0 hY1
      (by rw [ha]; positivity) (by rw [hb]; positivity) (by rw [hq]; positivity)
      (by rw [hq]; linarith) hA hij hS (by rw [hq, hi]) (by rw [hq, hj])
      (by rw [ha, hb, hdd]; ring)

/-- **Two black holes, any distance, each with at least 20% of the total mass `2 ∑ α`: the sharp
Penrose bound for the capacity.** -/
theorem egg_holes_capacity {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h2 : ∀ i, 1 / 5 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  rcases le_total (61 / 50 * ∑ k, α k) (dist (c 0) (c 1)) with h | h
  · refine capacity_penrose_separation hα fun i j hij => ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.trans_eq (dist_comm _ _)
    · exact absurd rfl hij
  by_cases h3 : ∀ i, 3 / 10 * ∑ k, α k ≤ α i
  · exact unequal_holes_capacity hα h3 c
  have hA := isCoareaFloor_capacity (brillLindquist α c) c
  have h0 := h2 0
  have h1 := h2 1
  have hp0 := hα 0
  have hp1 := hα 1
  rw [penroseMass_le_iff (mul_nonneg zero_le_two (sum_nonneg fun i _ => (hα i).le))]
  rw [Fin.forall_fin_two] at h3
  rw [Fin.sum_univ_two] at h h0 h1 h3 ⊢
  rcases not_and_or.1 h3 with h3 | h3
  · have := hA.egg_holes_le (i := 0) (j := 1) (by decide) (by positivity) h0 (not_le.1 h3).le h
    linarith
  · have := hA.egg_holes_le (i := 1) (j := 0) (by decide) (by positivity)
      (by rwa [add_comm (α 1)]) (by rw [add_comm (α 1)]; exact (not_le.1 h3).le)
      (by rwa [add_comm (α 1), dist_comm])
    rw [add_comm (α 1)] at this
    linarith

/-- The same for the least enclosing perimeter over open sets. -/
theorem egg_holes_perimeter {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h2 : ∀ i, 1 / 5 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (egg_holes_capacity hα h2 c)

/-- **The same for the least enclosing area.** -/
theorem Area.egg_holes_area {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h2 : ∀ i, 1 / 5 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (egg_holes_capacity hα h2 c)

end Penrose

end
