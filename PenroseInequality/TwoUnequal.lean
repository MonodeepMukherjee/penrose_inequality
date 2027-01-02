/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.TwoUnequalCertificate
public import PenroseInequality.TwoHoles
public import PenroseInequality.EnclosingSphere
public import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Two unequal black holes: the sharp inequality at every distance, mass ratio up to `2`

`capacity_penrose_two_unequal`: `√(C / 16π) ≤ M` for two Brill–Lindquist holes at any distance, if
neither mass parameter is more than twice the other; `C = enclosingCapacity`. The same follows for
the least enclosing area and the least enclosing perimeter.

At distance at least `0.61 M` this is `capacity_penrose_separation`. Closer than that, one
ellipsoid around both holes has small enough area. With `S = M / 2`, the centre of mass at the
origin, the holes at `S z₁` and `-S z₂` on an axis, and `v = z₁ z₂`, its half-axes are
`S (1 + 7v/10)` and `S (1 - 37v/100)`. The area is bounded with `TwoUnequalCertificate`.

This is a special case of Bray's theorem on time-symmetric data, not the general Penrose
inequality. For close holes the least enclosing area can be smaller than the area of their common
horizon, which is not bounded here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace Unequal

open PolyCheck PolyCheck.PolyExpr3

/-! ### Reading the certificate -/

/-- A point of `[a / k, b / k)` in the form used by the certificate. -/
theorem exists_param {a b k : ℤ} {s : ℝ} (hk : 0 < k) (h0 : (a : ℝ) ≤ k * s)
    (h1 : (k : ℝ) * s < b) :
    ∃ u : ℝ, 0 ≤ u ∧ 0 < (k : ℝ) * (1 + u) ∧ (a : ℝ) + b * u = s * (k * (1 + u)) := by
  have h2 : 0 < (b : ℝ) - k * s := by linarith
  have hu : 0 ≤ (k * s - a) / (b - k * s) := div_nonneg (by linarith) h2.le
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨_, hu, by positivity, ?_⟩
  field_simp
  ring

theorem val_num (a b : ℤ) (u : PolyExpr3) (W X Y : ℝ) :
    (num a b u).val W X Y = a + b * u.val W X Y := rfl

theorem val_den (k : ℤ) (u : PolyExpr3) (W X Y : ℝ) :
    (den k u).val W X Y = k * (1 + u.val W X Y) := by
  simp [den, PolyExpr3.val]

theorem val_distExpr {rn rd zn zd tn td : PolyExpr3} {W X Y ρ z t : ℝ}
    (hr : rn.val W X Y = ρ * rd.val W X Y) (hz : zn.val W X Y = z * zd.val W X Y)
    (ht : tn.val W X Y = t * td.val W X Y) :
    (distExpr rn rd zn zd tn td).val W X Y = 10000 * (rd.val W X Y ^ 2 * (zd.val W X Y ^ 8
      * td.val W X Y ^ 8)) * distPoly (ρ * z ^ 2) z t := by
  simp only [distExpr, dTerm, PolyExpr3.sum, PolyExpr3.val, val_pow, hr, hz, ht, distPoly]
  generalize rd.val W X Y = R
  generalize zd.val W X Y = Z
  generalize td.val W X Y = T
  push_cast
  ring

theorem val_sqExpr {rn rd zn zd tn td : PolyExpr3} {W X Y ρ z t : ℝ}
    (hr : rn.val W X Y = ρ * rd.val W X Y) (hz : zn.val W X Y = z * zd.val W X Y)
    (ht : tn.val W X Y = t * td.val W X Y) :
    (sqExpr rn rd zn zd tn td).val W X Y = (100 * (rd.val W X Y * (zd.val W X Y ^ 2
      * td.val W X Y))) ^ 2 * distSq (ρ * z ^ 2) z t := by
  simp only [sqExpr, PolyExpr3.val, val_pow, hr, hz, ht, distSq]
  push_cast
  ring

theorem box_cert {r r' a a' b b' : ℤ} (h : boxCheck r r' a a' b b' = true) {ρ z t : ℝ}
    (hr0 : (r : ℝ) ≤ (20 : ℤ) * ρ) (hr1 : ((20 : ℤ) : ℝ) * ρ < r')
    (hz0 : (a : ℝ) ≤ (1000 : ℤ) * z) (hz1 : ((1000 : ℤ) : ℝ) * z < a')
    (ht0 : (b : ℝ) ≤ (1000 : ℤ) * t) (ht1 : ((1000 : ℤ) : ℝ) * t < b') :
    0 ≤ distPoly (ρ * z ^ 2) z t ∧
      1 ≤ distPoly (ρ * z ^ 2) z t ^ 2 * distSq (ρ * z ^ 2) z t := by
  obtain ⟨W, hW, hW', hWe⟩ := exists_param (by norm_num) hr0 hr1
  obtain ⟨X, hX, hX', hXe⟩ := exists_param (by norm_num) hz0 hz1
  obtain ⟨Y, hY, hY', hYe⟩ := exists_param (by norm_num) ht0 ht1
  simp only [boxCheck, Bool.and_eq_true] at h
  have h1 := PolyExpr3.nonneg_of_packed h.1 hW hX hY
  have h2 := PolyExpr3.nonneg_of_packed h.2 hW hX hY
  have er : (num r r' w).val W X Y = ρ * (den 20 w).val W X Y := by
    rw [val_num, val_den]; exact hWe
  have ez : (num a a' x).val W X Y = z * (den 1000 x).val W X Y := by
    rw [val_num, val_den]; exact hXe
  have et : (num b b' y).val W X Y = t * (den 1000 y).val W X Y := by
    rw [val_num, val_den]; exact hYe
  have pr : 0 < (den 20 w).val W X Y := by rw [val_den]; exact hW'
  have pz : 0 < (den 1000 x).val W X Y := by rw [val_den]; exact hX'
  have pt : 0 < (den 1000 y).val W X Y := by rw [val_den]; exact hY'
  rw [val_distExpr er ez et] at h1
  simp only [distCert, PolyExpr3.val, val_pow, val_distExpr er ez et, val_sqExpr er ez et] at h2
  generalize (den 20 w).val W X Y = R at *
  generalize (den 1000 x).val W X Y = Z at *
  generalize (den 1000 y).val W X Y = T at *
  refine ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h1, ?_⟩
  set N := (10000 * (R ^ 2 * (Z ^ 8 * T ^ 8))) ^ 2 * (100 * (R * (Z ^ 2 * T))) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have h3 : 0 ≤ N * (distPoly (ρ * z ^ 2) z t ^ 2 * distSq (ρ * z ^ 2) z t - 1) := by
    refine h2.trans_eq ?_
    rw [hN]
    push_cast
    ring
  linarith [(mul_nonneg_iff_of_pos_left hN0).1 h3]

/-- The certificate covers all ratios `ρ` in `[1 / 2, 2]` and distances `z (1 + ρ) ≤ 1.22`. -/
theorem dist_cert_ratio {ρ z t : ℝ} (hρ0 : 1 / 2 ≤ ρ) (hρ1 : ρ ≤ 2) (hz0 : 0 ≤ z)
    (hzρ : z * (1 + ρ) ≤ 61 / 50) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ distPoly (ρ * z ^ 2) z t ∧
      1 ≤ distPoly (ρ * z ^ 2) z t ^ 2 * distSq (ρ * z ^ 2) z t := by
  obtain ⟨ht0, ht1⟩ := ht
  have hr0 : 10 ≤ 20 * ρ := by linarith
  have hr1 : 20 * ρ < 41 := by linarith
  rcases lt_or_ge (20 * ρ) 11 with h0 | h0
  · have hz : 1000 * z < 814 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box0 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * z) 407 with a1 | a1
      · refine box_cert check_box1 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · rcases lt_or_ge (1000 * t) 500 with a2 | a2
        · refine box_cert check_box2 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
        · rcases lt_or_ge (1000 * t) 750 with a3 | a3
          · refine box_cert check_box3 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
          · refine box_cert check_box4 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 12 with h1 | h1
  · have hz : 1000 * z < 788 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box5 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box6 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box7 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 14 with h2 | h2
  · have hz : 1000 * z < 763 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box8 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box9 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box10 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 17 with h3 | h3
  · have hz : 1000 * z < 718 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box11 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box12 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box13 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 20 with h4 | h4
  · have hz : 1000 * z < 660 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box14 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box15 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box16 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 25 with h5 | h5
  · have hz : 1000 * z < 611 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box17 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box18 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box19 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (20 * ρ) 32 with h6 | h6
  · have hz : 1000 * z < 543 := by nlinarith
    rcases lt_or_ge (1000 * t) 0 with a0 | a0
    · refine box_cert check_box20 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a1 | a1
      · refine box_cert check_box21 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · refine box_cert check_box22 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  have hz : 1000 * z < 470 := by nlinarith
  rcases lt_or_ge (1000 * z) 235 with a0 | a0
  · refine box_cert check_box23 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  · rcases lt_or_ge (1000 * t) 0 with a1 | a1
    · refine box_cert check_box24 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · rcases lt_or_ge (1000 * t) 500 with a2 | a2
      · refine box_cert check_box25 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
      · rcases lt_or_ge (1000 * t) 750 with a3 | a3
        · refine box_cert check_box26 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
        · refine box_cert check_box27 ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> linarith

theorem dist_cert {z z' t : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') (h1 : z ≤ 2 * z') (h2 : z' ≤ 2 * z)
    (h3 : z + z' ≤ 61 / 50) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ distPoly (z * z') z t ∧ 1 ≤ distPoly (z * z') z t ^ 2 * distSq (z * z') z t := by
  rcases hz.eq_or_lt with rfl | hz
  · obtain rfl : z' = 0 := by linarith
    norm_num [distPoly, distSq]
  · have h := dist_cert_ratio (ρ := z' / z) (z := z) (t := t)
      (by rw [le_div_iff₀ hz]; linarith) (by rw [div_le_iff₀ hz]; linarith) hz.le
      (by rw [mul_add, mul_div_cancel₀ _ hz.ne']; linarith) ht
    rwa [show z' / z * z ^ 2 = z * z' by field_simp] at h

/-- The inverse distance from the ellipsoid to a hole is at most `distPoly`. -/
theorem inv_sqrt_distSq_le {z z' t : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') (h1 : z ≤ 2 * z')
    (h2 : z' ≤ 2 * z) (h3 : z + z' ≤ 61 / 50) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < distSq (z * z') z t ∧ 1 / √(distSq (z * z') z t) ≤ distPoly (z * z') z t := by
  obtain ⟨h4, h5⟩ := dist_cert hz hz' h1 h2 h3 ht
  have h6 : 0 < distSq (z * z') z t := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (distPoly (z * z') z t)) h
    linarith
  refine ⟨h6, (div_le_iff₀ (sqrt_pos.2 h6)).2 ?_⟩
  refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
  rwa [one_pow, mul_pow, sq_sqrt h6.le]

theorem val_vn (W X Y v : ℝ) (h : (0 : ℤ) + (149 : ℤ) * X = v * ((400 : ℤ) * (1 + X))) :
    vn.val W X Y = v * vd.val W X Y := by
  rw [vn, vd, val_num, val_den]
  exact h

theorem val_stretchE {a b : ℤ} {W X Y τ v : ℝ}
    (hv : vn.val W X Y = v * vd.val W X Y)
    (hτ : (num a b w).val W X Y = τ * (den 1000 w).val W X Y) :
    (stretchE a b).val W X Y
      = 10000 * (vd.val W X Y ^ 3 * (den 1000 w).val W X Y ^ 3) * stretchPoly v τ := by
  simp only [stretchE, stretchList, horner, PolyExpr3.sum, PolyExpr3.val, val_pow, hv, hτ,
    stretchPoly, List.length_cons, List.length_nil]
  push_cast
  ring

theorem stretch_box {a b : ℤ} (h : stretchCheck a b = true) {v τ : ℝ} (hv0 : 0 ≤ v)
    (hv1 : 400 * v < 149) (h0 : (a : ℝ) ≤ (1000 : ℤ) * τ) (h1 : ((1000 : ℤ) : ℝ) * τ < b) :
    0 ≤ stretchPoly v τ ∧ (1 - 37 / 100 * v) ^ 2 * ((1 + 7 / 10 * v) ^ 2 * (1 - τ)
      + (1 - 37 / 100 * v) ^ 2 * τ) ≤ stretchPoly v τ ^ 2 := by
  obtain ⟨W, hW, hW', hWe⟩ := exists_param (by norm_num) h0 h1
  obtain ⟨X, hX, hX', hXe⟩ := exists_param (a := 0) (b := 149) (k := 400) (s := v) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith)
  simp only [stretchCheck, Bool.and_eq_true] at h
  have h2 := PolyExpr3.nonneg_of_packed h.1 hW hX le_rfl
  have h3 := PolyExpr3.nonneg_of_packed h.2 hW hX le_rfl
  have ev := val_vn W X 0 v hXe
  have et : (num a b w).val W X 0 = τ * (den 1000 w).val W X 0 := by
    rw [val_num, val_den]; exact hWe
  have pv : 0 < vd.val W X 0 := by rw [vd, val_den]; exact hX'
  have pt : 0 < (den 1000 w).val W X 0 := by rw [val_den]; exact hW'
  rw [val_stretchE ev et] at h2
  simp only [stretchCert, PolyExpr3.val, val_pow, val_stretchE ev et, ev, et] at h3
  generalize vd.val W X 0 = V at *
  generalize (den 1000 w).val W X 0 = T at *
  refine ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h2, ?_⟩
  have hN0 : 0 < 100 ^ 4 * (10000 * (V ^ 3 * T ^ 3)) ^ 2 := by positivity
  have h4 : 0 ≤ 100 ^ 4 * (10000 * (V ^ 3 * T ^ 3)) ^ 2 * (stretchPoly v τ ^ 2
      - (1 - 37 / 100 * v) ^ 2 * ((1 + 7 / 10 * v) ^ 2 * (1 - τ)
      + (1 - 37 / 100 * v) ^ 2 * τ)) := by
    refine h3.trans_eq ?_
    push_cast
    ring
  linarith [(mul_nonneg_iff_of_pos_left hN0).1 h4]

/-- The area factor is at most `stretchPoly`. -/
theorem stretch_le {v τ : ℝ} (hv0 : 0 ≤ v) (hv1 : 400 * v < 149) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ stretchPoly v τ ∧ (1 - 37 / 100 * v) ^ 2 * ((1 + 7 / 10 * v) ^ 2 * (1 - τ)
      + (1 - 37 / 100 * v) ^ 2 * τ) ≤ stretchPoly v τ ^ 2 := by
  rcases lt_or_ge (1000 * τ) 250 with a | a
  · refine stretch_box check_stretch0 hv0 hv1 ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (1000 * τ) 500 with b | b
  · refine stretch_box check_stretch1 hv0 hv1 ?_ ?_ <;> push_cast <;> linarith
  rcases lt_or_ge (1000 * τ) 750 with d | d
  · refine stretch_box check_stretch2 hv0 hv1 ?_ ?_ <;> push_cast <;> linarith
  · refine stretch_box check_stretch3 hv0 hv1 ?_ ?_ <;> push_cast <;> linarith

/-- The two weighted bounds add up to the even and the odd part. -/
theorem weighted_distPoly (q q' d t : ℝ) (h : q + q' = 1) :
    1 + q * distPoly (q' * d * (q * d)) (q' * d) t
      + q' * distPoly (q' * d * (q * d)) (q * d) (-t)
      = evenPoly (t ^ 2) (q' * d * (q * d)) ((q' * d - q * d) ^ 2)
        + t * ((q' * d - q * d) * oddPoly (t ^ 2) (q' * d * (q * d)) ((q' * d - q * d) ^ 2)) := by
  obtain rfl : q' = 1 - q := by linarith
  simp only [distPoly, evenPoly, oddPoly]
  ring

/-! ### The mean over the sphere -/

/-- Value of a list as a polynomial in `τ`. -/
def lval (W X Y τ : ℝ) : List PolyExpr3 → ℝ
  | [] => 0
  | e :: p => e.val W X Y + τ * lval W X Y τ p

theorem lval_addL (W X Y τ : ℝ) (p q : List PolyExpr3) :
    lval W X Y τ (addL p q) = lval W X Y τ p + lval W X Y τ q := by
  induction p generalizing q with
  | nil => simp [addL, lval]
  | cons e p ih =>
    cases q with
    | nil => simp [addL, lval]
    | cons f q => simp only [addL, lval, ih, PolyExpr3.val]; ring

theorem lval_map_mul (W X Y τ : ℝ) (e : PolyExpr3) (q : List PolyExpr3) :
    lval W X Y τ (q.map (PolyExpr3.mul e)) = e.val W X Y * lval W X Y τ q := by
  induction q with
  | nil => simp [lval]
  | cons f q ih => simp only [List.map_cons, lval, ih, PolyExpr3.val]; ring

theorem lval_mulL (W X Y τ : ℝ) (p q : List PolyExpr3) :
    lval W X Y τ (mulL p q) = lval W X Y τ p * lval W X Y τ q := by
  induction p with
  | nil => simp [mulL, lval]
  | cons e p ih =>
    simp only [mulL, lval_addL, lval_map_mul, lval, ih, PolyExpr3.val, Int.cast_zero]
    ring

theorem continuous_lval {T : Type*} [TopologicalSpace T] (W X Y : ℝ) (p : List PolyExpr3)
    {f : T → ℝ} (hf : Continuous f) : Continuous fun a => lval W X Y (f a) p := by
  induction p with
  | nil => exact continuous_const
  | cons e p ih => exact continuous_const.add (hf.mul ih)

theorem integral_lval {L : ℤ} {e : E3} (he : ‖e‖ = 1) (W X Y : ℝ) (p : List PolyExpr3) (k : ℕ)
    (h : ∀ j < p.length, L / (2 * (k + j : ℕ) + 1) * (2 * (k + j : ℕ) + 1) = L) :
    (L : ℝ) * ∫ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * k)
      * lval W X Y (⟪e, (ω : E3)⟫ ^ 2) p ∂(volume : Measure E3).toSphere
      = 4 * π * (meanL L k p).val W X Y := by
  induction p generalizing k with
  | nil => simp [lval, meanL, PolyExpr3.val]
  | cons f p ih =>
    have hi : ∀ g : sphere (0 : E3) 1 → ℝ, Continuous g →
        Integrable g (volume : Measure E3).toSphere := fun g hg =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * k) *
        lval W X Y (⟪e, (ω : E3)⟫ ^ 2) (f :: p) = f.val W X Y * ⟪e, (ω : E3)⟫ ^ (2 * k)
        + ⟪e, (ω : E3)⟫ ^ (2 * (k + 1)) * lval W X Y (⟪e, (ω : E3)⟫ ^ 2) p := fun ω => by
      rw [lval]
      ring
    have hc : Continuous fun ω : sphere (0 : E3) 1 =>
        ⟪e, (ω : E3)⟫ ^ (2 * (k + 1)) * lval W X Y (⟪e, (ω : E3)⟫ ^ 2) p :=
      Continuous.mul (by fun_prop) (continuous_lval W X Y p (by fun_prop))
    simp_rw [hsplit]
    have h0 := h 0 (by simp)
    have h1 := ih (k + 1) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by ring]
    rw [integral_add (hi _ (by fun_prop)) (hi _ hc), integral_const_mul, sphere_even_moment he,
      mul_add, h1, meanL]
    simp only [PolyExpr3.val]
    have h3 : ((L / (2 * k + 1) : ℤ) : ℝ) * (2 * k + 1) = L := by
      rw [add_zero] at h0
      exact_mod_cast h0
    have h4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [← h3]
    field_simp

/-- The surface measure of the sphere is invariant under `ω ↦ -ω`. -/
theorem integral_sphere_neg (f : sphere (0 : E3) 1 → ℝ) :
    ∫ ω, f (-ω) ∂(volume : Measure E3).toSphere = ∫ ω, f ω ∂(volume : Measure E3).toSphere := by
  have hm : Measure.map (fun ω : sphere (0 : E3) 1 => -ω) (volume : Measure E3).toSphere
      = (volume : Measure E3).toSphere := by
    ext s hs
    have hmeas : Measurable fun ω : sphere (0 : E3) 1 => -ω := continuous_neg.measurable
    rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' _ (hmeas hs),
      Measure.toSphere_apply' _ hs]
    congr 1
    rw [← Measure.measure_neg (volume : Measure E3)]
    congr 1
    ext z
    simp only [Set.mem_neg, Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨-ω, hω, rfl⟩, ?_⟩
      rw [coe_neg_sphere, smul_neg, h, neg_neg]
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨-ω, by simpa using hω, rfl⟩, ?_⟩
      rw [coe_neg_sphere, smul_neg, h]
  have he : MeasurableEmbedding fun ω : sphere (0 : E3) 1 => -ω :=
    (Homeomorph.neg (sphere (0 : E3) 1)).measurableEmbedding
  conv_rhs => rw [← hm]
  rw [he.integral_map]

theorem integral_odd_eq_zero (e : E3) (g : ℝ → ℝ) :
    ∫ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ * g (⟪e, (ω : E3)⟫ ^ 2)
      ∂(volume : Measure E3).toSphere = 0 := by
  have h := integral_sphere_neg fun ω => ⟪e, (ω : E3)⟫ * g (⟪e, (ω : E3)⟫ ^ 2)
  simp only [coe_neg_sphere, inner_neg_right, neg_sq, neg_mul, integral_neg] at h
  linarith

theorem lval_stretchList {W X Y τ v : ℝ} (hv : vn.val W X Y = v * vd.val W X Y) :
    lval W X Y τ (stretchList vn vd) = 10000 * vd.val W X Y ^ 3 * stretchPoly v τ := by
  simp only [stretchList, lval, PolyExpr3.sum, PolyExpr3.val, val_pow, hv, stretchPoly]
  push_cast
  ring

theorem lval_evenList {W X Y τ v h : ℝ} (hv : vn.val W X Y = v * vd.val W X Y)
    (hh : hn.val W X Y = h * hd.val W X Y) :
    lval W X Y τ (evenList vn vd hn hd)
      = 10000 * (vd.val W X Y ^ 4 * hd.val W X Y ^ 3) * evenPoly τ v (v * h) := by
  simp only [evenList, mTerm, lval, PolyExpr3.sum, PolyExpr3.val, val_pow, hv, hh, evenPoly]
  push_cast
  ring

theorem lval_oddList {W X Y τ v h : ℝ} (hv : vn.val W X Y = v * vd.val W X Y)
    (hh : hn.val W X Y = h * hd.val W X Y) :
    lval W X Y τ (oddList vn vd hn hd)
      = 10000 * (vd.val W X Y ^ 3 * hd.val W X Y ^ 2) * oddPoly τ v (v * h) := by
  simp only [oddList, mTerm, lval, PolyExpr3.sum, PolyExpr3.val, val_pow, hv, hh, oddPoly]
  push_cast
  ring

/-- `E⁴ + 6 E² o² + o⁴` times the area factor, with `o² = τ G O²`. -/
noncomputable def evenIntegrand (v G τ : ℝ) : ℝ :=
  stretchPoly v τ * (evenPoly τ v G ^ 4 + 6 * evenPoly τ v G ^ 2 * (τ * G * oddPoly τ v G ^ 2)
    + (τ * G * oddPoly τ v G ^ 2) ^ 2)

theorem dvd_oddLcm : ∀ j < meanList.length,
    oddLcm / (2 * (0 + j : ℕ) + 1) * (2 * (0 + j : ℕ) + 1) = oddLcm := by
  have h : meanList.length = 20 := by decide +kernel
  rw [h]
  decide +kernel

/-- The mean of the even part is at most `16`. -/
theorem integral_even_le {e : E3} (he : ‖e‖ = 1) {v h : ℝ} (hv0 : 0 ≤ v) (hv1 : 400 * v < 149)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 2) :
    ∫ ω : sphere (0 : E3) 1, evenIntegrand v (v * h) (⟪e, (ω : E3)⟫ ^ 2)
      ∂(volume : Measure E3).toSphere ≤ 64 * π := by
  obtain ⟨X, hX, hX', hXe⟩ := exists_param (a := 0) (b := 149) (k := 400) (s := v) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨Y, hY, hY', hYe⟩ := exists_param (a := 0) (b := 51) (k := 100) (s := h) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith)
  have ev := val_vn 0 X Y v hXe
  have eh : hn.val 0 X Y = h * hd.val 0 X Y := by rw [hn, hd, val_num, val_den]; exact hYe
  have pv : 0 < vd.val 0 X Y := by rw [vd, val_den]; exact hX'
  have ph : 0 < hd.val 0 X Y := by rw [hd, val_den]; exact hY'
  have h1 := PolyExpr3.nonneg_of_packed check_mean (W := 0) le_rfl hX hY
  have h2 := integral_lval he 0 X Y meanList 0 dvd_oddLcm
  have hval : ∀ τ, lval 0 X Y τ meanList
      = 10000 ^ 5 * (vd.val 0 X Y ^ 19 * hd.val 0 X Y ^ 12) * evenIntegrand v (v * h) τ :=
    fun τ => by
    simp only [meanList, evenSq, oddSq, lval_mulL, lval_addL, lval_map_mul, lval,
      lval_stretchList ev, lval_evenList ev eh, lval_oddList ev eh, PolyExpr3.val, ev, eh,
      evenIntegrand]
    push_cast
    ring
  simp only [mul_zero, pow_zero, one_mul, hval] at h2
  rw [integral_const_mul] at h2
  simp only [meanCert, PolyExpr3.val, val_pow] at h1
  generalize vd.val 0 X Y = V at *
  generalize hd.val 0 X Y = H at *
  have hL : (0 : ℝ) < oddLcm := by
    have : (0 : ℤ) < oddLcm := by decide
    exact_mod_cast this
  have h3 : (meanL oddLcm 0 meanList).val 0 X Y
      ≤ 16 * 10000 ^ 5 * oddLcm * (V ^ 19 * H ^ 12) := by
    push_cast at h1
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * π)
  rw [← h2] at h4
  refine le_of_mul_le_mul_left ?_ (by positivity :
    (0 : ℝ) < oddLcm * (10000 ^ 5 * (V ^ 19 * H ^ 12)))
  linarith

/-- The mean of the whole bound is at most `16`; `g ^ 2 = v h`. -/
theorem integral_bound_le {e : E3} (he : ‖e‖ = 1) {v g : ℝ} (hv0 : 0 ≤ v) (hv1 : 400 * v < 149)
    (hg : 2 * g ^ 2 ≤ v) :
    ∫ ω : sphere (0 : E3) 1, stretchPoly v (⟪e, (ω : E3)⟫ ^ 2)
      * (evenPoly (⟪e, (ω : E3)⟫ ^ 2) v (g ^ 2)
        + ⟪e, (ω : E3)⟫ * (g * oddPoly (⟪e, (ω : E3)⟫ ^ 2) v (g ^ 2))) ^ 4
      ∂(volume : Measure E3).toSphere ≤ 64 * π := by
  obtain ⟨h, hh0, hh1, hgh⟩ : ∃ h, 0 ≤ h ∧ h ≤ 1 / 2 ∧ g ^ 2 = v * h := by
    rcases hv0.eq_or_lt with rfl | hv
    · exact ⟨0, le_rfl, by norm_num, by nlinarith [sq_nonneg g]⟩
    · exact ⟨g ^ 2 / v, by positivity, by rw [div_le_iff₀ hv]; linarith, by field_simp⟩
  set K : ℝ → ℝ := fun τ => stretchPoly v τ * (4 * evenPoly τ v (g ^ 2) ^ 3
    * (g * oddPoly τ v (g ^ 2)) + 4 * evenPoly τ v (g ^ 2) * τ
    * (g * oddPoly τ v (g ^ 2)) ^ 3) with hK
  have hsplit : ∀ t : ℝ, stretchPoly v (t ^ 2) * (evenPoly (t ^ 2) v (g ^ 2)
      + t * (g * oddPoly (t ^ 2) v (g ^ 2))) ^ 4
      = evenIntegrand v (g ^ 2) (t ^ 2) + t * K (t ^ 2) := fun t => by
    simp only [hK, evenIntegrand]
    ring
  simp_rw [hsplit]
  have hi : ∀ f : sphere (0 : E3) 1 → ℝ, Continuous f →
      Integrable f (volume : Measure E3).toSphere := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hi _ (by unfold evenIntegrand stretchPoly evenPoly oddPoly; fun_prop))
    (hi _ (by simp only [hK, stretchPoly, evenPoly, oddPoly]; fun_prop)),
    integral_odd_eq_zero, add_zero, hgh]
  exact integral_even_le he hv0 hv1 hh0 hh1

end Unequal

open Unequal
open TwoHoles (axial axial_apply axial_axial axial_symm norm_axial_sq det_axial)

/-! ### The ellipsoid -/

theorem norm_ellipsoid_sub {e : E3} (he : ‖e‖ = 1) {S : ℝ} (hS : 0 < S) (v b : ℝ) (m : E3)
    (ω : sphere (0 : E3) 1) :
    ‖m + axial e (S * (1 - 37 / 100 * v)) (S * (1 + 7 / 10 * v) - S * (1 - 37 / 100 * v)) ω
      - (m + (S * b) • e)‖ = S * √(distSq v b ⟪e, (ω : E3)⟫) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set L := axial e (S * (1 - 37 / 100 * v)) (S * (1 + 7 / 10 * v) - S * (1 - 37 / 100 * v))
  have h1 : m + L ω - (m + (S * b) • e) = L ω - (S * b) • e := by abel
  have h2 : ⟪L ω, e⟫ = S * (1 + 7 / 10 * v) * ⟪e, (ω : E3)⟫ := by
    rw [real_inner_comm]
    simp only [L, axial_apply, inner_add_right, real_inner_smul_right, hee]
    ring
  have h3 : ‖L ω - (S * b) • e‖ ^ 2 = S ^ 2 * distSq v b ⟪e, (ω : E3)⟫ := by
    rw [norm_sub_sq_real, norm_axial_sq he, norm_eq_of_mem_sphere ω, real_inner_smul_right, h2,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, distSq]
    ring
  rw [h1, ← sqrt_sq (norm_nonneg (L ω - (S * b) • e)), h3, sqrt_mul (sq_nonneg S), sqrt_sq hS.le]

/-- The area factor of the ellipsoid is at most `S² stretchPoly`. -/
theorem area_factor_le {e : E3} (he : ‖e‖ = 1) {S v P B : ℝ} (hS : 0 < S) (hv0 : 0 ≤ v)
    (hv1 : 400 * v < 149) (hP : P = 1 + 7 / 10 * v) (hB : B = 1 - 37 / 100 * v)
    (ω : sphere (0 : E3) 1) (ht : ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1) :
    S ^ 3 * B ^ 2 * P * ‖axial e (1 / (S * B)) (1 / (S * P) - 1 / (S * B)) ω‖
      ≤ S ^ 2 * stretchPoly v (⟪e, (ω : E3)⟫ ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith
  have hτ1 : ⟪e, (ω : E3)⟫ ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  obtain ⟨hQ0, hQ⟩ := stretch_le hv0 hv1 (sq_nonneg ⟪e, (ω : E3)⟫) hτ1
  refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
  have h2 : (S ^ 3 * B ^ 2 * P * ‖axial e (1 / (S * B)) (1 / (S * P) - 1 / (S * B)) ω‖) ^ 2
      = S ^ 4 * (B ^ 2 * (P ^ 2 * (1 - ⟪e, (ω : E3)⟫ ^ 2) + B ^ 2 * ⟪e, (ω : E3)⟫ ^ 2)) := by
    rw [mul_pow, norm_axial_sq he, norm_eq_of_mem_sphere ω]
    field_simp
    ring
  have h5 : (S ^ 2 * stretchPoly v (⟪e, (ω : E3)⟫ ^ 2)) ^ 2
      = S ^ 4 * stretchPoly v (⟪e, (ω : E3)⟫ ^ 2) ^ 2 := by ring
  rw [h2, h5, hP, hB]
  exact mul_le_mul_of_nonneg_left hQ (by positivity)

/-- The conformal factor, in units `S = 1`, is at most the even part plus the odd part. -/
theorem factor_le {q q' d z z' v t : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : q + q' = 1)
    (hz : z = q' * d) (hz' : z' = q * d) (hv : v = z * z') {r r' : ℝ}
    (hr : r ≤ distPoly v z t) (hr' : r' ≤ distPoly v z' (-t)) :
    1 + (q * r + q' * r') ≤ evenPoly (t ^ 2) v ((z - z') ^ 2)
      + t * ((z - z') * oddPoly (t ^ 2) v ((z - z') ^ 2)) := by
  have h8 := weighted_distPoly q q' d t h
  rw [← hz, ← hz', ← hv] at h8
  rw [← h8]
  linarith [mul_le_mul_of_nonneg_left hr hq, mul_le_mul_of_nonneg_left hr' hq']

/-- Close holes: a coarea floor of two holes at distance at most `1.22 S` is at most `64 π S²`,
where `S = α₀ + α₁`, if neither of `α₀`, `α₁` is more than twice the other. -/
theorem IsCoareaFloor.two_unequal_le {α : Fin 2 → ℝ} {A : ℝ} (hα : ∀ i, 0 < α i)
    (h01 : α 0 ≤ 2 * α 1) (h10 : α 1 ≤ 2 * α 0) {c : Fin 2 → E3}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hdist : dist (c 0) (c 1) ≤ 61 / 50 * (α 0 + α 1)) :
    A ≤ 64 * π * (α 0 + α 1) ^ 2 := by
  have hα0 := hα 0
  have hα1 := hα 1
  set S := α 0 + α 1 with hSdef
  have hS : 0 < S := by positivity
  obtain ⟨e, he, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ c 0 - c 1 = dist (c 0) (c 1) • e := by
    rcases eq_or_ne (c 0) (c 1) with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have h1 : ‖c 0 - c 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      refine ⟨‖c 0 - c 1‖⁻¹ • (c 0 - c 1), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set q := α 0 / S with hq
  set q' := α 1 / S with hq'
  have hqq : q + q' = 1 := by rw [hq, hq', ← add_div, div_self hS.ne']
  have hq0 : 0 < q := by positivity
  have hq0' : 0 < q' := by positivity
  have hq1 : q ≤ 2 * q' := by rw [hq, hq', ← mul_div_assoc]; gcongr
  have hq1' : q' ≤ 2 * q := by rw [hq, hq', ← mul_div_assoc]; gcongr
  have hα0' : α 0 = S * q := by rw [hq]; field_simp
  have hα1' : α 1 = S * q' := by rw [hq']; field_simp
  set d := dist (c 0) (c 1) / S with hd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 61 / 50 := by rwa [hd, div_le_iff₀ hS]
  have hdS : dist (c 0) (c 1) = S * d := by rw [hd]; field_simp
  rw [hdS] at hce
  set z := q' * d with hz
  set z' := q * d with hz'
  have hz0 : 0 ≤ z := by positivity
  have hz0' : 0 ≤ z' := by positivity
  have hzz : z + z' = d := by rw [hz, hz', ← add_mul, add_comm q', hqq, one_mul]
  have hzz1 : z ≤ 2 * z' := by rw [hz, hz', ← mul_assoc]; gcongr
  have hzz2 : z' ≤ 2 * z := by rw [hz, hz', ← mul_assoc]; gcongr
  have hzd : z + z' ≤ 61 / 50 := hzz ▸ hd1
  set v := z * z' with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : 400 * v < 149 := by nlinarith [sq_nonneg (z - z')]
  have hg : 2 * (z - z') ^ 2 ≤ v := by
    nlinarith [mul_nonneg (sub_nonneg.2 hzz1) (sub_nonneg.2 hzz2)]
  set P := 1 + 7 / 10 * v with hP
  set B := 1 - 37 / 100 * v with hB
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith
  set m := c 0 - (S * z) • e with hm
  have hc0 : c 0 = m + (S * z) • e := by rw [hm, sub_add_cancel]
  have hc1 : c 1 = m + (-(S * z')) • e := by
    have h1 : c 1 = c 0 - (S * d) • e := by rw [← hce, sub_sub_cancel]
    rw [h1, hm, ← hzz]
    module
  set L := axial e (S * B) (S * P - S * B)
  set M := axial e (1 / (S * B)) (1 / (S * P) - 1 / (S * B))
  have hSB : S * B ≠ 0 := by positivity
  have hSP : S * P ≠ 0 := by positivity
  have hLM : ∀ x, L (M x) = x := axial_axial he (by field_simp) (by
    rw [add_sub_cancel, add_sub_cancel]; field_simp)
  have hdetM : LinearMap.det (M : E3 →ₗ[ℝ] E3) = (1 / (S * B)) ^ 2 * (1 / (S * P)) := by
    rw [det_axial he (by positivity), add_sub_cancel]
  have hdet0 : 0 < (1 / (S * B)) ^ 2 * (1 / (S * P)) := by positivity
  have hJ : |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| = S ^ 3 * B ^ 2 * P := by
    rw [hdetM, abs_of_pos (inv_pos.2 hdet0)]
    field_simp
  have hz9 : z ≤ 9 / 10 := by linarith
  have hz9' : z' ≤ 9 / 10 := by linarith
  have hMe : ∀ b : ℝ, |b| ≤ S * (9 / 10) → ‖M (b • e)‖ < 1 := fun b hb => by
    have h1 : M (b • e) = (b / (S * P)) • e := by
      simp only [M, axial_apply, real_inner_smul_right, hee, smul_smul, ← add_smul]
      congr 1
      ring
    rw [h1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < S * P), div_lt_one (by positivity)]
    refine hb.trans_lt ?_
    gcongr
    linarith
  have hcM : ∀ i, ‖M (c i - m)‖ < 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hc0, add_sub_cancel_left]
      refine hMe _ ?_
      rw [abs_of_nonneg (by positivity)]
      gcongr
    · simp only [Fin.mk_one, hc1, add_sub_cancel_left]
      refine hMe _ ?_
      rw [abs_neg, abs_of_nonneg (by positivity)]
      gcongr
  have ht : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω => by
    have := abs_real_inner_le_norm e (ω : E3)
    rw [he, norm_eq_of_mem_sphere ω, one_mul] at this
    exact abs_le.1 this
  have ht' : ∀ ω : sphere (0 : E3) 1, -⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω =>
    ⟨by linarith [(ht ω).2], by linarith [(ht ω).1]⟩
  have hnorm : ∀ (ω : sphere (0 : E3) 1) (b : ℝ),
      ‖m + L ω - (m + (S * b) • e)‖ = S * √(distSq v b ⟪e, (ω : E3)⟫) := fun ω b =>
    norm_ellipsoid_sub he hS v b m ω
  have hd0 : ∀ ω : sphere (0 : E3) 1,
      ‖m + L ω - c 0‖ = S * √(distSq v z ⟪e, (ω : E3)⟫) := fun ω => by
    rw [hc0]
    exact hnorm ω z
  have hd1 : ∀ ω : sphere (0 : E3) 1,
      ‖m + L ω - c 1‖ = S * √(distSq (z' * z) z' (-⟪e, (ω : E3)⟫)) := fun ω => by
    have h1 := hnorm ω (-z')
    rw [mul_neg, ← hc1] at h1
    rw [h1, mul_comm z' z, ← hv]
    congr 2
    rw [distSq, distSq]
    ring
  have hb0 := fun ω => inv_sqrt_distSq_le hz0 hz0' hzz1 hzz2 hzd (ht ω)
  have hb1 := fun ω => inv_sqrt_distSq_le hz0' hz0 hzz2 hzz1 (by linarith) (ht' ω)
  have hcont : ∀ ω : sphere (0 : E3) 1, ContinuousAt (brillLindquist α c) (m + L ω) := by
    intro ω
    refine brillLindquist_continuousAt fun i => ?_
    fin_cases i
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.zero_eta, hd0]
      exact (mul_pos hS (sqrt_pos.2 (hb0 ω).1)).ne'
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.mk_one, hd1]
      exact (mul_pos hS (sqrt_pos.2 (hb1 ω).1)).ne'
  refine (hA.le_linear (brillLindquist_measurable _ c) hLM (axial_symm e _ _)
    (hdetM ▸ hdet0.ne') m hcM hcont).trans ?_
  have hψ0 : ∀ x, 0 ≤ brillLindquist α c x := fun x =>
    add_nonneg zero_le_one (sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _))
  set F : ℝ → ℝ := fun t => stretchPoly v (t ^ 2) * (evenPoly (t ^ 2) v ((z - z') ^ 2)
    + t * ((z - z') * oddPoly (t ^ 2) v ((z - z') ^ 2))) ^ 4 with hF
  have hpt : ∀ ω : sphere (0 : E3) 1, |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| * ‖M ω‖
      * brillLindquist α c (m + L ω) ^ 4 ≤ S ^ 2 * F ⟪e, (ω : E3)⟫ := by
    intro ω
    have h1 := area_factor_le he hS hv0 hv1 hP hB ω (ht ω)
    have h7 : ∀ p r : ℝ, S * p / (S * r) = p * (1 / r) := fun p r => by
      rw [mul_div_mul_left _ _ hS.ne', mul_one_div]
    have hb1' := (hb1 ω).2
    rw [mul_comm z' z, ← hv] at hb1'
    have h4 := factor_le hq0.le hq0'.le hqq hz hz' hv (hb0 ω).2 hb1'
    have h5 : brillLindquist α c (m + L ω) = 1 + (q * (1 / √(distSq v z ⟪e, (ω : E3)⟫))
        + q' * (1 / √(distSq v z' (-⟪e, (ω : E3)⟫)))) := by
      rw [brillLindquist, Fin.sum_univ_two, hd0, hd1, hα0', hα1', h7, h7, mul_comm z' z, ← hv]
    rw [← h5] at h4
    rw [hJ, hF, ← mul_assoc]
    exact mul_le_mul h1 (pow_le_pow_left₀ (hψ0 _) h4 4) (pow_nonneg (hψ0 _) 4)
      (le_trans (by positivity) h1)
  have hup : Integrable (fun ω : sphere (0 : E3) 1 => S ^ 2 * F ⟪e, (ω : E3)⟫)
      (volume : Measure E3).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp only [hF, stretchPoly, evenPoly, oddPoly]
    fun_prop
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hup
    (Eventually.of_forall hpt)).trans ?_
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (pow_nonneg (hψ0 _) 4)
  · rw [integral_const_mul, mul_comm (64 * π)]
    exact mul_le_mul_of_nonneg_left (integral_bound_le he hv0 hv1 hg) (sq_nonneg S)

/-! ### The theorems -/

variable {α : Fin 2 → ℝ} {c : Fin 2 → E3}

/-- **Two black holes with mass ratio at most `2`, any distance: the sharp Penrose bound for the
capacity.** -/
theorem capacity_penrose_two_unequal (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 2 * α 1)
    (h10 : α 1 ≤ 2 * α 0) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  rcases le_total (61 / 50 * ∑ i, α i) (dist (c 0) (c 1)) with h | h
  · refine capacity_penrose_separation hα fun i j hij => ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.trans_eq (dist_comm _ _)
    · exact absurd rfl hij
  · have h0 := hα 0
    have h1 := hα 1
    rw [Fin.sum_univ_two] at h ⊢
    have h2 := (isCoareaFloor_capacity (brillLindquist α c) c).two_unequal_le hα h01 h10 h
    rw [penroseMass_le_iff (by positivity)]
    linarith

/-- **The same for the least enclosing area.** -/
theorem Area.area_penrose_two_unequal (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 2 * α 1)
    (h10 : α 1 ≤ 2 * α 0) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_two_unequal hα h01 h10)

/-- The same for the least perimeter over open sets. -/
theorem perimeter_penrose_two_unequal (hα : ∀ i, 0 < α i) (h01 : α 0 ≤ 2 * α 1)
    (h10 : α 1 ≤ 2 * α 0) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_two_unequal hα h01 h10)

end Penrose

end
