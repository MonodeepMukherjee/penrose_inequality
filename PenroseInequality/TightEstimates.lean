/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Estimates for a tight cluster of black holes on a line

For one unit source at height `ζ` and a point at distance `1 + v` in the direction of cosine `x`,
with `y = ζ x` and `s = |ζ|`, the potential is `1 / √(R² - 2 R y + s²)`. We compare it with the
potential at distance `1`, up to errors that stay small after summing over the sources.
The bound for the area integrand is in `TightIntegrand`.
-/

@[expose] public section

namespace Penrose

open Real

theorem le_of_sq_le_sq' {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (le_abs_self a).trans ((sq_le_sq.1 h).trans_eq (abs_of_nonneg hb))

theorem abs_mono_le {y s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 40) (hy : |y| ≤ s) (a b n : ℕ)
    (h : a + b = 4 + n) : |y ^ a * s ^ b| ≤ s ^ 4 * (1 / 40) ^ n := by
  rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hs]
  calc |y| ^ a * s ^ b ≤ s ^ a * s ^ b := by gcongr
    _ = s ^ 4 * s ^ n := by rw [← pow_add, h, pow_add]
    _ ≤ s ^ 4 * (1 / 40) ^ n := by gcongr

/-- Taylor polynomial of degree 3 of `1 / √(1 - 2 y + s²)`. -/
noncomputable def tay (y s : ℝ) : ℝ :=
  1 + y + (3 * y ^ 2 - s ^ 2) / 2 + (5 * y ^ 3 - 3 * y * s ^ 2) / 2

/-- Taylor polynomial of degree 3 of `(1 - y) / (1 - 2 y + s²)^(3/2)`. -/
noncomputable def tay' (y s : ℝ) : ℝ :=
  1 + 2 * y + 3 * ((3 * y ^ 2 - s ^ 2) / 2) + 4 * ((5 * y ^ 3 - 3 * y * s ^ 2) / 2)

variable {y s g v : ℝ}

theorem tay_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1 / 40) (hy : |y| ≤ s) (hg : 0 < g)
    (hD : g ^ 2 * (1 - 2 * y + s ^ 2) = 1) :
    tay y s - 2 * s ^ 4 ≤ g ∧ g ≤ tay y s + 2 * s ^ 4 := by
  have m := fun a b n h => abs_le.1 (abs_mono_le hs hs1 hy a b n h)
  have hy1 := abs_le.1 (hy.trans hs1)
  have hy2 : y ^ 2 ≤ s ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hs])
  have hs2 : s ^ 2 ≤ 1 / 1600 := by nlinarith
  have hDp : 0 < 1 - 2 * y + s ^ 2 := by nlinarith
  have e1 : 0 ≤ s ^ 4 := by positivity
  have hy3 : |y ^ 3| ≤ 1 / 1600 := by
    rw [abs_pow]
    calc |y| ^ 3 ≤ (1 / 40) ^ 3 := by gcongr; exact hy.trans hs1
      _ ≤ 1 / 1600 := by norm_num
  have hys : |y * s ^ 2| ≤ 1 / 1600 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    nlinarith [abs_nonneg y, hy.trans hs1]
  have hy3' := abs_le.1 hy3
  have hys' := abs_le.1 hys
  have hs4 : s ^ 4 ≤ 1 / 1600 := by nlinarith
  have h10 : 0 ≤ (s ^ 2 - y ^ 2) * y ^ 2 := mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg y)
  have h7 := m 2 2 0 rfl
  have h12 : 0 ≤ (y ^ 2 - 3 / 7 * s ^ 2) ^ 2 := sq_nonneg _
  have hT : 1 / 2 < tay y s - 2 * s ^ 4 := by
    rw [tay]
    nlinarith [sq_nonneg y]
  have up : 1 ≤ (tay y s + 2 * s ^ 4) ^ 2 * (1 - 2 * y + s ^ 2) := by
    rw [tay]
    linarith [h10, h7.1, e1, (m 3 2 1 rfl).1, (m 3 2 1 rfl).2, (m 1 4 1 rfl).1, (m 1 4 1 rfl).2,
      (m 0 6 2 rfl).1, (m 0 6 2 rfl).2, (m 5 0 1 rfl).1, (m 5 0 1 rfl).2, (m 4 2 2 rfl).1,
      (m 4 2 2 rfl).2, (m 2 4 2 rfl).1, (m 2 4 2 rfl).2, (m 1 6 3 rfl).1, (m 1 6 3 rfl).2,
      (m 6 0 2 rfl).1, (m 6 0 2 rfl).2, (m 5 2 3 rfl).1, (m 5 2 3 rfl).2, (m 3 4 3 rfl).1,
      (m 3 4 3 rfl).2, (m 2 6 4 rfl).1, (m 2 6 4 rfl).2, (m 0 8 4 rfl).1, (m 0 8 4 rfl).2,
      (m 7 0 3 rfl).1, (m 7 0 3 rfl).2, (m 6 2 4 rfl).1, (m 6 2 4 rfl).2, (m 4 4 4 rfl).1,
      (m 4 4 4 rfl).2, (m 3 6 5 rfl).1, (m 3 6 5 rfl).2, (m 1 8 5 rfl).1, (m 1 8 5 rfl).2,
      (m 0 10 6 rfl).1, (m 0 10 6 rfl).2]
  have lo : (tay y s - 2 * s ^ 4) ^ 2 * (1 - 2 * y + s ^ 2) ≤ 1 := by
    rw [tay]
    linarith [h10, h12, h7.1, e1, (m 3 2 1 rfl).1, (m 3 2 1 rfl).2, (m 1 4 1 rfl).1,
      (m 1 4 1 rfl).2,
      (m 0 6 2 rfl).1, (m 0 6 2 rfl).2, (m 5 0 1 rfl).1, (m 5 0 1 rfl).2, (m 4 2 2 rfl).1,
      (m 4 2 2 rfl).2, (m 2 4 2 rfl).1, (m 2 4 2 rfl).2, (m 1 6 3 rfl).1, (m 1 6 3 rfl).2,
      (m 6 0 2 rfl).1, (m 6 0 2 rfl).2, (m 5 2 3 rfl).1, (m 5 2 3 rfl).2, (m 3 4 3 rfl).1,
      (m 3 4 3 rfl).2, (m 2 6 4 rfl).1, (m 2 6 4 rfl).2, (m 0 8 4 rfl).1, (m 0 8 4 rfl).2,
      (m 7 0 3 rfl).1, (m 7 0 3 rfl).2, (m 6 2 4 rfl).1, (m 6 2 4 rfl).2, (m 4 4 4 rfl).1,
      (m 4 4 4 rfl).2, (m 3 6 5 rfl).1, (m 3 6 5 rfl).2, (m 1 8 5 rfl).1, (m 1 8 5 rfl).2,
      (m 0 10 6 rfl).1, (m 0 10 6 rfl).2]
  constructor
  · refine le_of_sq_le_sq' ?_ hg.le
    exact le_of_mul_le_mul_right (lo.trans hD.ge) hDp
  · refine le_of_sq_le_sq' ?_ (by linarith)
    exact le_of_mul_le_mul_right (hD.le.trans up) hDp

/-- The radial derivative of the potential at distance `1`. -/
theorem cube_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1 / 40) (hy : |y| ≤ s) (hg : 0 < g)
    (hD : g ^ 2 * (1 - 2 * y + s ^ 2) = 1) :
    |g ^ 3 * (1 - y) - tay' y s| ≤ 8 * s ^ 4 := by
  obtain ⟨h1, h2⟩ := tay_bounds hs hs1 hy hg hD
  have m := fun a b n h => abs_le.1 (abs_mono_le hs hs1 hy a b n h)
  have hy1 := abs_le.1 (hy.trans hs1)
  have hs2 : s ^ 2 ≤ 1 / 1600 := by nlinarith
  have hDp : 19 / 20 ≤ 1 - 2 * y + s ^ 2 := by nlinarith
  have e1 : 0 ≤ s ^ 4 := by positivity
  have hid : (g ^ 3 * (1 - y) - tay' y s) * (1 - 2 * y + s ^ 2)
      = g * (1 - y) - tay' y s * (1 - 2 * y + s ^ 2) := by linear_combination g * (1 - y) * hD
  have h3 : |g * (1 - y) - tay' y s * (1 - 2 * y + s ^ 2)| ≤ 15 / 2 * s ^ 4 := by
    have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - y)
    have h5 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 1 - y)
    have h6 := m 4 0 0 rfl
    have h7 := m 2 2 0 rfl
    have h8 := m 0 4 0 rfl
    have h9 := m 1 4 1 rfl
    have h10 : 0 ≤ (s ^ 2 - y ^ 2) * y ^ 2 := mul_nonneg
      (sub_nonneg.2 (sq_le_sq.2 (by rwa [abs_of_nonneg hs]))) (sq_nonneg y)
    have h11 := m 3 2 1 rfl
    have h12 : 0 ≤ (y ^ 2 - 3 / 7 * s ^ 2) ^ 2 := sq_nonneg _
    rw [tay] at h4 h5
    rw [tay', abs_le]
    constructor
    · linarith [h9.1, h9.2, h11.1, h11.2]
    · linarith [h9.1, h9.2, h11.1, h11.2]
  rw [← hid, abs_mul, abs_of_pos (by linarith : 0 < 1 - 2 * y + s ^ 2)] at h3
  nlinarith [abs_nonneg (g ^ 3 * (1 - y) - tay' y s)]

/-- `1 / √(1 + h)` against its Taylor polynomial. -/
theorem inv_sqrt_le_tight {h : ℝ} (hh : |h| ≤ 1 / 10) :
    (√(1 + h))⁻¹ ≤ 1 - h / 2 + 3 / 8 * h ^ 2 + |h| ^ 3 := by
  have h1 := abs_le.1 hh
  have hp : 0 < 1 + h := by linarith
  have hr : 0 < 1 - h / 2 + 3 / 8 * h ^ 2 + |h| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg h) 3]
  rw [← sqrt_inv, sqrt_le_left hr.le, inv_le_iff_one_le_mul₀ hp]
  rcases le_total 0 h with h0 | h0
  · rw [abs_of_nonneg h0]
    have h3 : 0 ≤ h ^ 3 := by positivity
    have : (1 - h / 2 + 3 / 8 * h ^ 2 + h ^ 3) ^ 2 * (1 + h) - 1 = h ^ 3 * (21 / 8
      + 49 / 64 * h - 7 / 64 * h ^ 2 + 7 / 4 * h ^ 3 + h ^ 4) := by ring
    have h5 : 0 ≤ 21 / 8 + 49 / 64 * h - 7 / 64 * h ^ 2 + 7 / 4 * h ^ 3 + h ^ 4 := by
      have := pow_le_pow_left₀ h0 h1.2 2
      have := pow_nonneg h0 4
      linarith
    linarith [mul_nonneg h3 h5]
  · rw [abs_of_nonpos h0]
    obtain ⟨k, rfl⟩ : ∃ k, h = -k := ⟨-h, by ring⟩
    have hk : 0 ≤ k := by linarith
    have hk1 : k ≤ 1 / 10 := by linarith
    have h3 : 0 ≤ k ^ 3 := by positivity
    have : (1 - -k / 2 + 3 / 8 * (-k) ^ 2 + (- -k) ^ 3) ^ 2 * (1 + -k) - 1 = k ^ 3 * (11 / 8
      - 79 / 64 * k - 25 / 64 * k ^ 2 + 1 / 4 * k ^ 3 - k ^ 4) := by ring
    have h5 : 0 ≤ 11 / 8 - 79 / 64 * k - 25 / 64 * k ^ 2 + 1 / 4 * k ^ 3 - k ^ 4 := by
      have := pow_le_pow_left₀ hk hk1 2
      have := pow_le_pow_left₀ hk hk1 4
      linarith
    linarith [mul_nonneg h3 h5]

/-- Crude bounds for powers of `g = 1 / √(1 - 2 y + s²)`. -/
theorem power_bounds (hs : 0 ≤ s) (hs1 : s ≤ 1 / 40) (hy : |y| ≤ s) (hg : 0 < g)
    (hD : g ^ 2 * (1 - 2 * y + s ^ 2) = 1) :
    g ≤ 21 / 20 ∧ 1 + 3 * y - 2 * s ^ 2 ≤ g ^ 3 ∧
      g ^ 5 * (1 - y) ^ 2 ≤ 1 + 3 * y + 7 * s ^ 2 := by
  obtain ⟨h1, h2⟩ := tay_bounds hs hs1 hy hg hD
  have hy1 := abs_le.1 (hy.trans hs1)
  have hy2 : y ^ 2 ≤ s ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hs])
  have hs2 : s ^ 2 ≤ 1 / 1600 := by nlinarith
  have hs0 := sq_nonneg s
  have hy0 := sq_nonneg y
  have hys := abs_le.1 (show |y * s ^ 2| ≤ s ^ 2 / 40 by
    rw [abs_mul, abs_of_nonneg hs0]
    linarith [mul_le_mul_of_nonneg_right (hy.trans hs1) hs0])
  have hy3 := abs_le.1 (show |y * y ^ 2| ≤ s ^ 2 / 40 by
    rw [abs_mul, abs_of_nonneg hy0]
    linarith [mul_le_mul_of_nonneg_right (hy.trans hs1) hy0])
  have hs4 : s ^ 4 ≤ s ^ 2 / 1600 := by linarith [mul_le_mul_of_nonneg_right hs2 hs0]
  have hs4' : 0 ≤ s ^ 4 := by positivity
  have hy3' : y ^ 3 = y * y ^ 2 := by ring
  have hDp : 0 < 1 - 2 * y + s ^ 2 := by nlinarith
  rw [tay, hy3'] at h1 h2
  have g1 : 1 + y - 2 / 3 * s ^ 2 ≤ g := by linarith
  have g2 : g ≤ 1 + y + 6 / 5 * s ^ 2 := by linarith
  have g3 : 1 + 2 * y - 6 / 5 * s ^ 2 ≤ g ^ 2 := by
    refine le_of_mul_le_mul_right (le_trans ?_ hD.ge) hDp
    nlinarith
  have g4 : g ^ 2 * (1 - y) ≤ 1 + y + 6 / 5 * s ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hDp
    have : g ^ 2 * (1 - y) * (1 - 2 * y + s ^ 2) = 1 - y := by linear_combination (1 - y) * hD
    rw [this]
    nlinarith
  have hb : 0 ≤ 1 + y + 6 / 5 * s ^ 2 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · calc 1 + 3 * y - 2 * s ^ 2 ≤ (1 + y - 2 / 3 * s ^ 2) * (1 + 2 * y - 6 / 5 * s ^ 2) := by
          nlinarith
      _ ≤ g * g ^ 2 := mul_le_mul g1 g3 (by linarith) hg.le
      _ = g ^ 3 := by ring
  · calc g ^ 5 * (1 - y) ^ 2 = g * (g ^ 2 * (1 - y)) ^ 2 := by ring
      _ ≤ (1 + y + 6 / 5 * s ^ 2) * (1 + y + 6 / 5 * s ^ 2) ^ 2 := by
          have : 0 ≤ g ^ 2 * (1 - y) := mul_nonneg (sq_nonneg g) (by linarith)
          gcongr
      _ ≤ (1 + y + 6 / 5 * s ^ 2) * (1 + 2 * y + 7 / 2 * s ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hb
          nlinarith
      _ ≤ 1 + 3 * y + 7 * s ^ 2 := by nlinarith

/-- **One source.** The potential at distance `1 + v` against the potential at distance `1`. -/
theorem source_le (hs : 0 ≤ s) (hs1 : s ≤ 1 / 40) (hy : |y| ≤ s) (hv : |v| ≤ 1 / 1000) :
    (√((1 + v) ^ 2 - 2 * (1 + v) * y + s ^ 2))⁻¹ ≤ (√(1 - 2 * y + s ^ 2))⁻¹ - v * tay' y s
      + v ^ 2 * (1 + 3 * y) + 8 * |v| * s ^ 4 + 12 * v ^ 2 * s ^ 2 + 16 * |v| ^ 3 := by
  have hy1 := abs_le.1 (hy.trans hs1)
  have hDp : 0 < 1 - 2 * y + s ^ 2 := by nlinarith
  set g := (√(1 - 2 * y + s ^ 2))⁻¹ with hgdef
  have hg : 0 < g := inv_pos.2 (sqrt_pos.2 hDp)
  have hD : g ^ 2 * (1 - 2 * y + s ^ 2) = 1 := by
    rw [hgdef, inv_pow, sq_sqrt hDp.le, inv_mul_cancel₀ hDp.ne']
  obtain ⟨p1, p2, p3⟩ := power_bounds hs hs1 hy hg hD
  have c1 := abs_le.1 (cube_bounds hs hs1 hy hg hD)
  have hv0 := abs_nonneg v
  have hv1 := abs_le.1 hv
  have hvv : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  have gg : g ^ 2 ≤ 27 / 25 := by nlinarith
  set e := 2 * (1 - y) + v with he
  have e0 : 0 ≤ e := by linarith
  have e1 : e ≤ 41 / 20 + 1 / 1000 := by linarith
  have hh : |g ^ 2 * (v * e)| ≤ 9 / 4 * |v| := by
    rw [abs_mul, abs_mul, abs_of_nonneg e0, abs_of_nonneg (sq_nonneg g)]
    have := mul_le_mul gg e1 e0 (by norm_num)
    nlinarith
  have hfac : (1 + v) ^ 2 - 2 * (1 + v) * y + s ^ 2
      = (1 - 2 * y + s ^ 2) * (1 + g ^ 2 * (v * e)) := by
    rw [he]
    linear_combination -(v * (2 * (1 - y) + v)) * hD
  have hi := inv_sqrt_le_tight (h := g ^ 2 * (v * e)) (by linarith)
  have h3 : |g ^ 2 * (v * e)| ^ 3 ≤ 12 * |v| ^ 3 := by
    calc |g ^ 2 * (v * e)| ^ 3 ≤ (9 / 4 * |v|) ^ 3 := by gcongr
      _ ≤ 12 * |v| ^ 3 := by nlinarith [pow_nonneg hv0 3]
  have k1 : -(v * (g ^ 3 * (1 - y))) ≤ -(v * tay' y s) + 8 * |v| * s ^ 4 := by
    have : |v * (g ^ 3 * (1 - y) - tay' y s)| ≤ |v| * (8 * s ^ 4) := by
      rw [abs_mul]
      gcongr
      exact abs_le.2 c1
    have := (abs_le.1 this).1
    linarith
  have k2 := mul_le_mul_of_nonneg_left p2 (sq_nonneg v)
  have k3 := mul_le_mul_of_nonneg_left p3 (sq_nonneg v)
  have g5 : g ^ 5 ≤ 13 / 10 := by
    calc g ^ 5 ≤ (21 / 20) ^ 5 := by gcongr
      _ ≤ 13 / 10 := by norm_num
  have k4 : 3 / 8 * (g ^ 5 * (v ^ 3 * (4 * (1 - y) + v))) ≤ 3 * |v| ^ 3 := by
    have a1 : v ^ 3 * (4 * (1 - y) + v) ≤ |v| ^ 3 * (21 / 5) := by
      have b1 : v ^ 3 ≤ |v| ^ 3 := (le_abs_self _).trans (abs_pow v 3).le
      have b2 : 0 ≤ 4 * (1 - y) + v := by linarith
      calc v ^ 3 * (4 * (1 - y) + v) ≤ |v| ^ 3 * (4 * (1 - y) + v) := by gcongr
        _ ≤ |v| ^ 3 * (21 / 5) := by
            gcongr
            linarith
    have a2 : 0 ≤ |v| ^ 3 * (21 / 5) := by positivity
    have a3 : g ^ 5 * (v ^ 3 * (4 * (1 - y) + v)) ≤ 13 / 10 * (|v| ^ 3 * (21 / 5)) :=
      (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (mul_le_mul_of_nonneg_right g5 a2)
    linarith
  have k5 : g * |g ^ 2 * (v * e)| ^ 3 ≤ 13 * |v| ^ 3 := by
    have := mul_le_mul p1 h3 (by positivity) (by norm_num)
    linarith [pow_nonneg hv0 3]
  rw [hfac, sqrt_mul hDp.le, mul_inv, ← hgdef]
  refine (mul_le_mul_of_nonneg_left hi hg.le).trans ?_
  have hx : g * (1 - g ^ 2 * (v * e) / 2 + 3 / 8 * (g ^ 2 * (v * e)) ^ 2
      + |g ^ 2 * (v * e)| ^ 3) = g - v * (g ^ 3 * (1 - y)) - v ^ 2 * g ^ 3 / 2
      + 3 / 2 * (v ^ 2 * (g ^ 5 * (1 - y) ^ 2))
      + 3 / 8 * (g ^ 5 * (v ^ 3 * (4 * (1 - y) + v))) + g * |g ^ 2 * (v * e)| ^ 3 := by
    rw [he]
    ring
  rw [hx]
  have : 0 ≤ v ^ 2 * s ^ 2 := by positivity
  linarith

end Penrose

end
