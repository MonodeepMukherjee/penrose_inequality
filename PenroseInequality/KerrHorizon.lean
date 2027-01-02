/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AreaMomentum
public import PenroseInequality.Schwarzschild

/-!
# The Kerr horizon and the Penrose inequality with angular momentum

For mass `M > 0` and spin parameter `a = J / M`, `|a| ≤ M`, the outer horizon of Kerr has radius
`r₊ = M + √(M² - a²)` and area `8π M r₊ = 4π (r₊² + a²)`. These two formulas are taken here as
definitions: the Kerr metric is not formalized, so that they describe its horizon is on paper.

* `kerr_penrose_equality`: `M² = A / 16π + 4π J² / A`;
* `kerr_penrose_strict`: `√(A / 16π) < M` when `J ≠ 0`, and `kerrArea_zero`: `A = 16π M²` when
  `J = 0`, which is the Schwarzschild value of `schwarzschild_area`;
* `spin_bound_iff`: for `A ≥ 8π |J|`, the bound `A / 16π + 4π J² / A ≤ M²` says exactly that
  `|J| ≤ M²` and that `A` is at most the Kerr area with the same `M` and `J`;
* `boosted_kerr_le_momentum_bound`: a Kerr hole of energy `E` and momentum `P`, so of mass
  `√(E² - P²)`, lies below the bound of `Area.puncture_area_penrose_momentum`;
* `Area.puncture_spin_bound_of_momentum`: for puncture data the momentum bound gives the bound
  with the spin term, if the momentum is large enough for the given `J`.

Only the last one is about initial data, and `J` is any real number there: it is not derived
from `K`. The inequality with the spin term is not proved for general data here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

/-! ### Radius and area -/

/-- Outer horizon radius (Boyer–Lindquist) of Kerr with mass `M` and spin parameter `a`. -/
noncomputable def kerrRadius (M a : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2)

/-- Horizon area of Kerr with mass `M` and spin parameter `a`. -/
noncomputable def kerrArea (M a : ℝ) : ℝ := 8 * π * M * kerrRadius M a

variable {M a J A : ℝ}

theorem kerrRadius_ge : M ≤ kerrRadius M a := le_add_of_nonneg_right (sqrt_nonneg _)

theorem kerrRadius_pos (hM : 0 < M) : 0 < kerrRadius M a := hM.trans_le kerrRadius_ge

theorem kerrArea_pos (hM : 0 < M) : 0 < kerrArea M a := by
  have := kerrRadius_pos (a := a) hM
  unfold kerrArea
  positivity

/-- `r₊` is a root of `r² - 2 M r + a²`. -/
theorem kerrRadius_sq_add (ha : |a| ≤ M) :
    kerrRadius M a ^ 2 + a ^ 2 = 2 * M * kerrRadius M a := by
  have h : a ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
  have h1 := sq_sqrt (sub_nonneg.2 h)
  rw [kerrRadius]
  linear_combination h1

/-- The area is `4π (r₊² + a²)`. -/
theorem kerrArea_eq (ha : |a| ≤ M) : kerrArea M a = 4 * π * (kerrRadius M a ^ 2 + a ^ 2) := by
  rw [kerrRadius_sq_add ha, kerrArea]
  ring

theorem kerrRadius_zero (hM : 0 ≤ M) : kerrRadius M 0 = 2 * M := by
  rw [kerrRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hM]
  ring

/-- No spin: the sphere of the Schwarzschild radius `2 M`. -/
theorem kerrArea_zero (hM : 0 ≤ M) :
    kerrArea M 0 = 4 * π * (2 * M) ^ 2 ∧ kerrArea M 0 = 16 * π * M ^ 2 := by
  rw [kerrArea, kerrRadius_zero hM]
  constructor <;> ring

/-- Without spin this is the horizon area of the Schwarzschild slice of milestone M2. -/
theorem kerrArea_zero_eq_schwarzschild (hM : 0 < M) :
    kerrArea M 0 = (schwarzschild M hM).area (M / 2) := by
  rw [schwarzschild_area, (kerrArea_zero hM.le).2]

/-- At maximal spin the area is half the Schwarzschild area. -/
theorem kerrArea_extremal : kerrArea M M = 8 * π * M ^ 2 := by
  rw [kerrArea, kerrRadius, sub_self, sqrt_zero]
  ring

/-- Spin lowers the area. -/
theorem kerrArea_lt_of_abs_lt {b : ℝ} (hM : 0 < M) (hab : |a| < |b|) (hb : |b| ≤ M) :
    kerrArea M b < kerrArea M a := by
  have h1 : a ^ 2 < b ^ 2 := sq_lt_sq.2 hab
  have h2 : b ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
  have h3 : √(M ^ 2 - b ^ 2) < √(M ^ 2 - a ^ 2) := sqrt_lt_sqrt (by linarith) (by linarith)
  unfold kerrArea kerrRadius
  have : 0 < 8 * π * M := by positivity
  exact mul_lt_mul_of_pos_left (by linarith) this

/-! ### The Penrose inequality with the spin term -/

/-- **Kerr gives equality**: `M² = A / 16π + 4π J² / A`, with `J = a M`. -/
theorem kerr_penrose_equality (hM : 0 < M) (ha : |a| ≤ M) :
    M ^ 2 = kerrArea M a / (16 * π) + 4 * π * (a * M) ^ 2 / kerrArea M a := by
  have hr := kerrRadius_pos (a := a) hM
  have h := kerrRadius_sq_add ha
  rw [kerrArea]
  field_simp
  linear_combination -64 * h

/-- The same in terms of `J`, for `|J| ≤ M²`. -/
theorem kerr_penrose_equality_J (hM : 0 < M) (hJ : |J| ≤ M ^ 2) :
    M ^ 2 = kerrArea M (J / M) / (16 * π) + 4 * π * J ^ 2 / kerrArea M (J / M) := by
  have h : |J / M| ≤ M := by
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    linarith
  have h1 := kerr_penrose_equality hM h
  rwa [div_mul_cancel₀ _ hM.ne'] at h1

/-- **Kerr with spin**: equality with the spin term, and so strict inequality without it. -/
theorem kerr_penrose_strict (hM : 0 < M) (h0 : 0 < |J|) (hJ : |J| ≤ M ^ 2) :
    M = √(kerrArea M (J / M) / (16 * π) + 4 * π * J ^ 2 / kerrArea M (J / M)) ∧
      penroseMass (kerrArea M (J / M))
        < √(kerrArea M (J / M) / (16 * π) + 4 * π * J ^ 2 / kerrArea M (J / M)) := by
  have hA := kerrArea_pos (a := J / M) hM
  have hJ0 : 0 < J ^ 2 := by rw [← sq_abs]; positivity
  refine ⟨?_, sqrt_lt_sqrt (by positivity) (lt_add_of_pos_right _ (by positivity))⟩
  rw [← kerr_penrose_equality_J hM hJ, sqrt_sq hM.le]

/-- The Penrose inequality for Kerr, strict exactly when `J ≠ 0`. -/
theorem kerr_penrose_lt_iff (hM : 0 < M) (hJ : |J| ≤ M ^ 2) :
    penroseMass (kerrArea M (J / M)) < M ↔ J ≠ 0 := by
  constructor
  · rintro h rfl
    rw [zero_div, (kerrArea_zero hM.le).1, penroseMass_sphere (by positivity)] at h
    linarith
  · intro h
    obtain ⟨h1, h2⟩ := kerr_penrose_strict hM (abs_pos.2 h) hJ
    rwa [← h1] at h2

/-- Kerr area over the Schwarzschild area: `(1 + √(1 - χ²)) / 2`, with `χ = J / M²`. -/
theorem kerrArea_ratio (hM : 0 < M) (χ : ℝ) :
    kerrArea M (χ * M) / (16 * π * M ^ 2) = (1 + √(1 - χ ^ 2)) / 2 := by
  have h : √(M ^ 2 - (χ * M) ^ 2) = M * √(1 - χ ^ 2) := by
    rw [show M ^ 2 - (χ * M) ^ 2 = M ^ 2 * (1 - χ ^ 2) by ring, sqrt_mul (sq_nonneg M),
      sqrt_sq hM.le]
  rw [kerrArea, kerrRadius, h]
  field_simp
  ring

/-- **The bound with the spin term says: no larger than Kerr.** For `A ≥ 8π |J|`, it holds exactly
when `|J| ≤ M²` and `A` is at most the Kerr area with the same mass and angular momentum. -/
theorem spin_bound_iff (hM : 0 < M) (hA : 0 < A) (hAJ : 8 * π * |J| ≤ A) :
    A / (16 * π) + 4 * π * J ^ 2 / A ≤ M ^ 2 ↔ |J| ≤ M ^ 2 ∧ A ≤ kerrArea M (J / M) := by
  have hpi := pi_pos
  set x := A / (8 * π) with hx
  have hx0 : 0 < x := by positivity
  have hAx : A = 8 * π * x := by rw [hx]; field_simp
  have hJx : |J| ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have hJ2 : J ^ 2 = |J| ^ 2 := (sq_abs J).symm
  have hk : kerrArea M (J / M) = 8 * π * (M ^ 2 + √(M ^ 4 - J ^ 2)) := by
    have h : M * √(M ^ 2 - (J / M) ^ 2) = √(M ^ 4 - J ^ 2) := by
      rw [show M ^ 4 - J ^ 2 = M ^ 2 * (M ^ 2 - (J / M) ^ 2) by field_simp,
        sqrt_mul (sq_nonneg M), sqrt_sq hM.le]
    rw [kerrArea, kerrRadius, ← h]
    ring
  have h1 : A / (16 * π) + 4 * π * J ^ 2 / A = (x ^ 2 + J ^ 2) / (2 * x) := by
    rw [hAx]
    field_simp
    ring
  have h2 : A ≤ kerrArea M (J / M) ↔ x - M ^ 2 ≤ √(M ^ 4 - J ^ 2) := by
    rw [hk, hAx, mul_le_mul_iff_right₀ (by positivity), sub_le_iff_le_add']
  rw [h1, h2, div_le_iff₀ (by positivity)]
  have hJ0 := abs_nonneg J
  constructor
  · intro h
    have h3 : |J| ≤ M ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 * x)
      nlinarith [sq_nonneg (x - |J|)]
    exact ⟨h3, le_sqrt_of_sq_le (by nlinarith)⟩
  · rintro ⟨h3, h4⟩
    have h5 : 0 ≤ M ^ 4 - J ^ 2 := by nlinarith
    rcases le_total x (M ^ 2) with h6 | h6
    · nlinarith [mul_nonneg hx0.le (sub_nonneg.2 h6), pow_le_pow_left₀ hJ0 hJx 2]
    · have h7 := pow_le_pow_left₀ (sub_nonneg.2 h6) h4 2
      rw [sq_sqrt h5] at h7
      nlinarith

/-! ### Comparison with the momentum bound M12 -/

/-- The bound of `Area.puncture_area_penrose_momentum` on `√(A / 16π) ^ 8`, at energy `E` and
momentum `p`. -/
noncomputable def momentumCeiling (E p : ℝ) : ℝ :=
  (49 / 48) ^ 8 * (E ^ 6 * (E ^ 2 - boostShare * p ^ 2))

/-- **A boosted Kerr hole obeys the momentum bound**, with room to spare. Its energy is `E`, its
momentum `p`, its rest mass `√(E² - p²)`, and its area does not change under the boost. -/
theorem boosted_kerr_le_momentum_bound {E p : ℝ} (hp : |p| < E) (ha : |a| ≤ √(E ^ 2 - p ^ 2)) :
    penroseMass (kerrArea √(E ^ 2 - p ^ 2) a) ^ 8 ≤ E ^ 6 * (E ^ 2 - p ^ 2) ∧
      E ^ 6 * (E ^ 2 - p ^ 2) < momentumCeiling E p := by
  have hE : 0 < E := (abs_nonneg p).trans_lt hp
  have h0 : 0 < E ^ 2 - p ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 hp).1 (abs_lt.1 hp).2
    linarith
  set m := √(E ^ 2 - p ^ 2)
  have hm : 0 < m := sqrt_pos.2 h0
  have hm2 : m ^ 2 = E ^ 2 - p ^ 2 := sq_sqrt h0.le
  have h1 : penroseMass (kerrArea m a) ≤ m := by
    rw [penroseMass_le_iff hm.le, ← (kerrArea_zero hm.le).2]
    rcases eq_or_ne a 0 with rfl | h
    · exact le_rfl
    · exact (kerrArea_lt_of_abs_lt hm (by simpa using h) ha).le
  constructor
  · calc penroseMass (kerrArea m a) ^ 8 ≤ m ^ 8 := pow_le_pow_left₀ (sqrt_nonneg _) h1 8
      _ = (m ^ 2) ^ 3 * m ^ 2 := by ring
      _ ≤ (E ^ 2) ^ 3 * (E ^ 2 - p ^ 2) := by
          rw [hm2]
          have : E ^ 2 - p ^ 2 ≤ E ^ 2 := by linarith [sq_nonneg p]
          gcongr
      _ = E ^ 6 * (E ^ 2 - p ^ 2) := by ring
  · have h2 : E ^ 2 - p ^ 2 < (49 / 48) ^ 8 * (E ^ 2 - boostShare * p ^ 2) := by
      rw [boostShare]
      nlinarith [sq_nonneg p]
    rw [momentumCeiling, mul_left_comm]
    exact mul_lt_mul_of_pos_left h2 (by positivity)

/-- At rest the momentum bound lies strictly above the Kerr area, for every spin. -/
theorem kerr_lt_momentumCeiling_zero (hM : 0 < M) (ha : |a| ≤ M) :
    penroseMass (kerrArea M a) ^ 8 < momentumCeiling M 0 := by
  have h := boosted_kerr_le_momentum_bound (E := M) (p := 0) (a := a) (by simpa using hM)
    (by simpa [sqrt_sq hM.le] using ha)
  simp only [zero_pow two_ne_zero, sub_zero, sqrt_sq hM.le] at h
  exact h.1.trans_lt h.2

/-- At momentum at least `0.991 E` the momentum bound is below the area `8π E²` of extremal Kerr
with mass `E`, and so below the Kerr area of mass `E` at every spin. -/
theorem momentumCeiling_le_extremal {E p : ℝ} (hE : 0 < E) (hp : 991 / 1000 * E ≤ |p|) :
    momentumCeiling E p ≤ penroseMass (kerrArea E E) ^ 8 := by
  have h1 : (991 / 1000 * E) ^ 2 ≤ p ^ 2 := by
    rw [← sq_abs p]
    exact pow_le_pow_left₀ (by positivity) hp 2
  have h2 : penroseMass (kerrArea E E) ^ 8 = E ^ 6 * (1 / 16 * E ^ 2) := by
    have h3 : penroseMass (kerrArea E E) ^ 2 = E ^ 2 / 2 := by
      rw [penroseMass, kerrArea_extremal, sq_sqrt (by positivity)]
      field_simp
      norm_num
    calc _ = (penroseMass (kerrArea E E) ^ 2) ^ 4 := by ring
      _ = _ := by rw [h3]; ring
  rw [h2, momentumCeiling, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [boostShare]
  nlinarith [sq_nonneg E]

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B : ℝ}
  {Ab : E3 → Matrix (Fin 3) (Fin 3) ℝ} {P : E3}

/-- **From momentum to the spin term.** For the puncture data of M12 let `J` be a number with
`|J| ≤ M²` and `8π |J| ≤ A`. If the momentum bound is at most the Kerr value for `(M, J)`, then the
least enclosing area satisfies `A / 16π + 4π J² / A ≤ M²`. Nothing here relates `J` to `K`. -/
theorem Area.puncture_spin_bound_of_momentum [Nonempty ι] (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    (hsym : ∀ x, (Ab x).IsSymm) (htr : ∀ x, (Ab x).trace = 0)
    (hH : ∀ x, (∀ i, x ≠ c i) → frobSq (Ab x) ≤ 8 * ρ x * punctureFactor α c ρ x ^ 7)
    (hP : HasMomentum Ab c P) (hM : HasConformalMass (punctureFactor α c ρ) M) (hM0 : 0 < M)
    (hJ : |J| ≤ M ^ 2)
    (hA : 0 < (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal)
    (hAJ : 8 * π * |J| ≤ (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal)
    (hlarge : momentumCeiling M ‖P‖ ≤ penroseMass (kerrArea M (J / M)) ^ 8) :
    (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal / (16 * π)
      + 4 * π * J ^ 2 / (Area.leastEnclosingArea (punctureFactor α c ρ) c).toReal ≤ M ^ 2 := by
  refine (spin_bound_iff hM0 hA hAJ).2 ⟨hJ, ?_⟩
  have h := (Area.puncture_area_penrose_momentum hα h0 hB hi hsym htr hH hP hM).trans hlarge
  have h1 := le_of_pow_le_pow_left₀ (by norm_num) (sqrt_nonneg _) h
  have h2 := (sqrt_le_sqrt_iff (div_nonneg (kerrArea_pos hM0).le (by positivity))).1 h1
  exact (div_le_div_iff_of_pos_right (by positivity)).1 h2

end Penrose

end
