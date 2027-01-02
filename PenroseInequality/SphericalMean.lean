/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CloserHoles
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Means over a sphere of powers of the distance to a point

On the unit sphere of `ℝ³` the cosine `⟪u, ω⟫` is uniformly distributed on `[-1, 1]`
(`sphere_integral_comp_inner`). So for a sphere of radius `r` about `p` and a point at distance
`d ≠ r` from `p`, with `m < N` the smaller and the larger of `r` and `d`,

* the mean of `|x - c|⁻¹` is `1 / N` (Newton's theorem),
* the mean of `|x - c|⁻³` is `1 / (N (N² - m²))`,
* the mean of `|x - c|⁻⁴` is `1 / (N² - m²)²`.

`conformalSphereArea_le_meanBound` turns these into a bound for the area of a sphere in
Brill–Lindquist data. The punctures may lie outside the sphere or inside it. Compared with the
`L⁴` estimate of `PenroseInequality.CloserHoles`, the term linear in the other masses is exact.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric Polynomial
open scoped RealInnerProductSpace

/-! ### The cosine is uniformly distributed -/

theorem sphere_integrable {g : sphere (0 : E3) 1 → ℝ} (hg : Continuous g) :
    Integrable g (volume : Measure E3).toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sphere_integral_pow_inner {u : E3} (hu : ‖u‖ = 1) (n : ℕ) :
    ∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ n ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, t ^ n := by
  rw [integral_pow]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [sphere_even_moment hu, Odd.neg_one_pow ⟨k, rfl⟩]
    push_cast
    field_simp
    ring
  · rw [sphere_odd_moment hu, Even.neg_one_pow ⟨k + 1, by ring⟩]
    simp

theorem sphere_integral_polynomial {u : E3} (hu : ‖u‖ = 1) (p : ℝ[X]) :
    ∫ ω : sphere (0 : E3) 1, p.eval ⟪u, (ω : E3)⟫ ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, p.eval t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [integral_add (sphere_integrable (by fun_prop)) (sphere_integrable (by fun_prop)),
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _), hp, hq, mul_add]
  | monomial n a =>
    simp only [eval_monomial]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, sphere_integral_pow_inner hu]
    ring

/-- **The cosine is uniformly distributed**: `∫ g(⟪u, ω⟫) dω = 2π ∫₋₁¹ g`. -/
theorem sphere_integral_comp_inner {u : E3} (hu : ‖u‖ = 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ ω : sphere (0 : E3) 1, g ⟪u, (ω : E3)⟫ ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, g t := by
  have hmem : ∀ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω =>
    abs_le.1 (abs_inner_sphere_le hu ω)
  have hgi : Integrable (fun ω : sphere (0 : E3) 1 => g ⟪u, (ω : E3)⟫)
      (volume : Measure E3).toSphere :=
    sphere_integrable (hg.comp_continuous (by fun_prop) hmem)
  have hgj : IntervalIntegrable g volume (-1) 1 :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le (by norm_num)])
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  have hη : 0 < ε / (8 * π) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g hg _ hη
  have h1 : |∫ ω : sphere (0 : E3) 1, (g ⟪u, (ω : E3)⟫ - p.eval ⟪u, (ω : E3)⟫)
      ∂(volume : Measure E3).toSphere| ≤ ε / (8 * π) * (4 * π) := by
    rw [← sphere_measure_univ, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp _ (hmem ω)).le
  have h2 : |∫ t in (-1 : ℝ)..1, (g t - p.eval t)| ≤ ε / (8 * π) * |1 - (-1)| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp t (Ioc_subset_Icc_self ht)).le
  rw [integral_sub hgi (sphere_integrable (by fun_prop)), sphere_integral_polynomial hu] at h1
  rw [intervalIntegral.integral_sub hgj (p.continuous.intervalIntegrable _ _)] at h2
  have h3 : ε / (8 * π) * (4 * π) = ε / 2 := by field_simp; norm_num
  have h4 : 2 * π * (ε / (8 * π) * |1 - (-1)|) = ε / 2 := by
    norm_num
    field_simp
    norm_num
  rw [h3] at h1
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * π)
  have h7 : ∀ z : ℝ, 2 * π * |z| = |2 * π * z| := fun z => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  rw [h4, h7, mul_sub] at h5
  have h6 := abs_add_le
    (∫ ω : sphere (0 : E3) 1, g ⟪u, (ω : E3)⟫ ∂(volume : Measure E3).toSphere
      - 2 * π * ∫ t in (-1 : ℝ)..1, p.eval t)
    (-(2 * π * (∫ t in (-1 : ℝ)..1, g t) - 2 * π * ∫ t in (-1 : ℝ)..1, p.eval t))
  rw [abs_neg] at h6
  refine le_trans (le_of_eq ?_) (h6.trans (by linarith))
  congr 1
  ring

/-! ### Three integrals over `[-1, 1]` -/

section

variable {m N : ℝ}

theorem chord_pos (hm : 0 < m) (hmN : m < N) {t : ℝ} (ht : t ≤ 1) :
    0 < N ^ 2 + m ^ 2 - 2 * m * N * t := by
  have h1 : 0 < (N - m) ^ 2 := pow_pos (sub_pos.2 hmN) 2
  have h2 : 0 ≤ 2 * m * N * (1 - t) :=
    mul_nonneg (by have := hm.trans hmN; positivity) (by linarith)
  nlinarith

theorem sqrt_chord_one (hmN : m < N) : √(N ^ 2 + m ^ 2 - 2 * m * N * 1) = N - m := by
  rw [show N ^ 2 + m ^ 2 - 2 * m * N * 1 = (N - m) ^ 2 by ring, sqrt_sq (by linarith)]

theorem sqrt_chord_neg_one (hm : 0 < m) (hmN : m < N) :
    √(N ^ 2 + m ^ 2 - 2 * m * N * (-1)) = N + m := by
  rw [show N ^ 2 + m ^ 2 - 2 * m * N * (-1) = (N + m) ^ 2 by ring, sqrt_sq (by linarith)]

theorem hasDerivAt_sqrt_chord (hm : 0 < m) (hmN : m < N) {t : ℝ} (ht : t ≤ 1) :
    HasDerivAt (fun t => √(N ^ 2 + m ^ 2 - 2 * m * N * t))
      (-(m * N) / √(N ^ 2 + m ^ 2 - 2 * m * N * t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (2 * m * N)).const_sub (N ^ 2 + m ^ 2)).sqrt
    (chord_pos hm hmN ht).ne'
  refine h.congr_deriv ?_
  have := (sqrt_pos.2 (chord_pos hm hmN ht)).ne'
  field_simp

theorem continuousOn_chord_pow (hm : 0 < m) (hmN : m < N) (k : ℕ) :
    ContinuousOn (fun t => 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ k) (Icc (-1) 1) := by
  refine continuousOn_const.div (by fun_prop) fun t ht => ?_
  exact (pow_pos (sqrt_pos.2 (chord_pos hm hmN ht.2)) k).ne'

theorem integral_chord_of_hasDerivAt (hm : 0 < m) (hmN : m < N) {k : ℕ} {G : ℝ → ℝ}
    (hG : ∀ t, t ≤ 1 → HasDerivAt G (1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ k) t) :
    ∫ t in (-1 : ℝ)..1, 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ k = G 1 - G (-1) := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hG t ?_)
    (ContinuousOn.intervalIntegrable ?_)
  · rw [hI] at ht
    exact ht.2
  · rw [hI]
    exact continuousOn_chord_pow hm hmN k

theorem integral_chord_one (hm : 0 < m) (hmN : m < N) :
    ∫ t in (-1 : ℝ)..1, 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 1 = 2 / N := by
  have hN := hm.trans hmN
  have hG : ∀ t, t ≤ 1 → HasDerivAt
      (fun t => -(1 / (m * N)) * √(N ^ 2 + m ^ 2 - 2 * m * N * t))
      (1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 1) t := fun t ht => by
    refine ((hasDerivAt_sqrt_chord hm hmN ht).const_mul _).congr_deriv ?_
    have := (sqrt_pos.2 (chord_pos hm hmN ht)).ne'
    field_simp
  rw [integral_chord_of_hasDerivAt hm hmN hG]
  rw [sqrt_chord_one hmN, sqrt_chord_neg_one hm hmN]
  field_simp
  ring

theorem integral_chord_three (hm : 0 < m) (hmN : m < N) :
    ∫ t in (-1 : ℝ)..1, 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 3
      = 2 / (N * (N ^ 2 - m ^ 2)) := by
  have hN := hm.trans hmN
  have h1 : N - m ≠ 0 := (sub_pos.2 hmN).ne'
  have h2 : N + m ≠ 0 := by positivity
  have h3 : N ^ 2 - m ^ 2 ≠ 0 := by
    rw [show N ^ 2 - m ^ 2 = (N - m) * (N + m) by ring]
    exact mul_ne_zero h1 h2
  have hG : ∀ t, t ≤ 1 → HasDerivAt
      (fun t => 1 / (m * N) * (√(N ^ 2 + m ^ 2 - 2 * m * N * t))⁻¹)
      (1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 3) t := fun t ht => by
    have h4 := (sqrt_pos.2 (chord_pos hm hmN ht)).ne'
    refine (((hasDerivAt_sqrt_chord hm hmN ht).fun_inv h4).const_mul _).congr_deriv ?_
    field_simp
  rw [integral_chord_of_hasDerivAt hm hmN hG]
  rw [sqrt_chord_one hmN, sqrt_chord_neg_one hm hmN]
  field_simp
  ring

theorem integral_chord_four (hm : 0 < m) (hmN : m < N) :
    ∫ t in (-1 : ℝ)..1, 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 4
      = 2 / (N ^ 2 - m ^ 2) ^ 2 := by
  have hN := hm.trans hmN
  have h1 : N - m ≠ 0 := (sub_pos.2 hmN).ne'
  have h2 : N + m ≠ 0 := by positivity
  have h3 : N ^ 2 - m ^ 2 ≠ 0 := by
    rw [show N ^ 2 - m ^ 2 = (N - m) * (N + m) by ring]
    exact mul_ne_zero h1 h2
  have hG : ∀ t, t ≤ 1 → HasDerivAt
      (fun t => 1 / (2 * (m * N)) * ((√(N ^ 2 + m ^ 2 - 2 * m * N * t))⁻¹) ^ 2)
      (1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ 4) t := fun t ht => by
    have h4 := (sqrt_pos.2 (chord_pos hm hmN ht)).ne'
    refine ((((hasDerivAt_sqrt_chord hm hmN ht).fun_inv h4).fun_pow 2).const_mul _).congr_deriv ?_
    push_cast
    field_simp
  rw [integral_chord_of_hasDerivAt hm hmN hG]
  rw [sqrt_chord_one hmN, sqrt_chord_neg_one hm hmN]
  field_simp
  ring

end

/-! ### Means over a sphere -/

/-- `m < N` are the radius `r` and the distance `d`, in some order. -/
def RadiusDistance (r d m N : ℝ) : Prop := r = m ∧ d = N ∨ r = N ∧ d = m

theorem norm_sphere_sub {p c u : E3} {r d : ℝ} (hu : ‖u‖ = 1) (hc : c - p = d • u)
    (ω : sphere (0 : E3) 1) :
    ‖p + r • (ω : E3) - c‖ = √(d ^ 2 + r ^ 2 - 2 * r * d * ⟪u, (ω : E3)⟫) := by
  have h : p + r • (ω : E3) - c = r • (ω : E3) - d • u := by rw [← hc]; abel
  rw [h, ← sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, norm_smul, hu,
    norm_eq_of_mem_sphere ω, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
    Real.norm_eq_abs, Real.norm_eq_abs]
  congr 1
  simp only [mul_one, sq_abs]
  ring

theorem sphere_integral_inv_norm_pow {p c : E3} {r m N : ℝ} (hm : 0 < m)
    (hmN : m < N) (h : RadiusDistance r (dist p c) m N) (k : ℕ) :
    ∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ k ∂(volume : Measure E3).toSphere
      = 2 * π * ∫ t in (-1 : ℝ)..1, 1 / √(N ^ 2 + m ^ 2 - 2 * m * N * t) ^ k := by
  have hd : 0 < dist p c := by
    rcases h with h | h <;> rw [h.2]
    exacts [hm.trans hmN, hm]
  have hn : ‖c - p‖ = dist p c := by rw [dist_comm, dist_eq_norm]
  have hu : ‖(dist p c)⁻¹ • (c - p)‖ = 1 := by
    rw [norm_smul, hn, norm_of_nonneg (by positivity), inv_mul_cancel₀ hd.ne']
  rw [← sphere_integral_comp_inner hu (continuousOn_chord_pow hm hmN k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [norm_sphere_sub hu (by rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul])]
  rcases h with h | h <;> rw [h.1, h.2]
  congr 3
  ring

/-- The three means, as bounds. Here `m = 0` is allowed: the point may be the centre. -/
theorem sphere_mean_bounds {p c : E3} {r m N e q : ℝ} (hr : 0 < r) (hm : 0 ≤ m) (hmN : m < N)
    (h : RadiusDistance r (dist p c) m N) (he : 1 / N ≤ e) (hq : 1 / (N ^ 2 - m ^ 2) ≤ q) :
    (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 1 ∂(volume : Measure E3).toSphere)
        ≤ 4 * π * e ∧
      (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 3
        ∂(volume : Measure E3).toSphere) ≤ 4 * π * (e * q) ∧
      (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 4
        ∂(volume : Measure E3).toSphere) ≤ 4 * π * q ^ 2 := by
  have hN : 0 < N := hm.trans_lt hmN
  have hp : 0 < N ^ 2 - m ^ 2 := by nlinarith
  have he0 : 0 < 1 / N := by positivity
  have hq0 : 0 < 1 / (N ^ 2 - m ^ 2) := by positivity
  have he1 := he0.trans_le he
  have key : (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 1
        ∂(volume : Measure E3).toSphere) = 4 * π * (1 / N) ∧
      (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 3
        ∂(volume : Measure E3).toSphere) = 4 * π * (1 / N * (1 / (N ^ 2 - m ^ 2))) ∧
      (∫ ω : sphere (0 : E3) 1, 1 / ‖p + r • (ω : E3) - c‖ ^ 4
        ∂(volume : Measure E3).toSphere) = 4 * π * (1 / (N ^ 2 - m ^ 2)) ^ 2 := by
    rcases hm.eq_or_lt with rfl | hm'
    · have h1 : r = N ∧ dist p c = 0 := h.resolve_left fun h => hr.ne' h.1
      have h2 : p = c := dist_eq_zero.1 h1.2
      have h3 : ∀ ω : sphere (0 : E3) 1, ‖p + r • (ω : E3) - c‖ = N := fun ω => by
        rw [h2, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one, h1.1,
          norm_of_nonneg hN.le]
      simp only [h3, integral_const, sphere_measure_univ, smul_eq_mul]
      refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring
    · rw [sphere_integral_inv_norm_pow hm' hmN h, sphere_integral_inv_norm_pow hm' hmN h,
        sphere_integral_inv_norm_pow hm' hmN h, integral_chord_one hm' hmN,
        integral_chord_three hm' hmN, integral_chord_four hm' hmN]
      refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring
  rw [key.1, key.2.1, key.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> gcongr

/-! ### The area of a sphere in Brill–Lindquist data -/

/-- The bound for the mean of `(A + B)⁴`, where `B` is the potential of total mass `b`, `e` bounds
the mean of `1 / |x - c|` and `q²` that of its fourth power. -/
def meanBound (A b e q : ℝ) : ℝ :=
  A ^ 4 + 4 * A ^ 3 * b * e + 3 * A ^ 2 * b ^ 2 * (e ^ 2 + q) + 4 * A * b ^ 3 * (e * q)
    + b ^ 4 * q ^ 2

/-- Weighted Jensen for `t ^ (k + 1)`, in homogeneous form. -/
theorem sum_mul_pow_succ_le {ι : Type*} (s : Finset ι) {b z : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hz : ∀ i ∈ s, 0 ≤ z i) (k : ℕ) :
    (∑ i ∈ s, b i * z i) ^ (k + 1) ≤ (∑ i ∈ s, b i) ^ k * ∑ i ∈ s, b i * z i ^ (k + 1) := by
  have hB0 : 0 ≤ ∑ i ∈ s, b i := sum_nonneg hb
  rcases hB0.eq_or_lt with hB | hB
  · have h := (sum_eq_zero_iff_of_nonneg hb).1 hB.symm
    rw [sum_eq_zero fun i hi => by rw [h i hi, zero_mul],
      sum_eq_zero (f := fun i => b i * z i ^ (k + 1)) fun i hi => by rw [h i hi, zero_mul]]
    simp
  · have h := Real.pow_arith_mean_le_arith_mean_pow s (fun i => b i / ∑ k ∈ s, b k) z
      (fun i hi => div_nonneg (hb i hi) hB0) (by rw [← sum_div, div_self hB.ne']) hz (k + 1)
    simp only [div_mul_eq_mul_div, ← sum_div] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) hB] at h
    refine le_of_mul_le_mul_right (h.trans_eq ?_) hB
    ring

/-- The pointwise estimate behind `meanBound`. It uses `w² ≤ (e w + w³ / e) / 2`. -/
theorem add_sum_pow_four_le {ι : Type*} (s : Finset ι) {b w : ι → ℝ} {A e : ℝ} (hA : 0 ≤ A)
    (he : 0 < e) (hb : ∀ i ∈ s, 0 ≤ b i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (A + ∑ i ∈ s, b i * w i) ^ 4 ≤ A ^ 4 + ∑ i ∈ s, b i *
      ((4 * A ^ 3 + 3 * A ^ 2 * (∑ i ∈ s, b i) * e) * w i ^ 1
        + (3 * A ^ 2 * (∑ i ∈ s, b i) / e + 4 * A * (∑ i ∈ s, b i) ^ 2) * w i ^ 3
        + (∑ i ∈ s, b i) ^ 3 * w i ^ 4) := by
  have hB0 : 0 ≤ ∑ i ∈ s, b i := sum_nonneg hb
  have h2 := sum_mul_pow_succ_le s hb hw 1
  have h3 := sum_mul_pow_succ_le s hb hw 2
  have h4 := sum_mul_pow_succ_le s hb hw 3
  have h5 : ∑ i ∈ s, b i * w i ^ 2
      ≤ 1 / 2 * (e * ∑ i ∈ s, b i * w i ^ 1 + 1 / e * ∑ i ∈ s, b i * w i ^ 3) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h6 : 0 ≤ b i * (w i * (w i - e) ^ 2 / (2 * e)) :=
      mul_nonneg (hb i hi) (div_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (by positivity))
    have h7 : b i * (w i * (w i - e) ^ 2 / (2 * e))
        = 1 / 2 * (e * (b i * w i ^ 1) + 1 / e * (b i * w i ^ 3)) - b i * w i ^ 2 := by
      field_simp
      ring
    linarith
  set B := ∑ i ∈ s, b i
  have hR : ∀ C1 C3 C4 : ℝ, ∑ i ∈ s, b i * (C1 * w i ^ 1 + C3 * w i ^ 3 + C4 * w i ^ 4)
      = C1 * ∑ i ∈ s, b i * w i ^ 1 + C3 * ∑ i ∈ s, b i * w i ^ 3
        + C4 * ∑ i ∈ s, b i * w i ^ 4 := fun C1 C3 C4 => by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h1 : ∑ i ∈ s, b i * w i = ∑ i ∈ s, b i * w i ^ 1 := by simp only [pow_one]
  rw [hR]
  simp only [Nat.reduceAdd, pow_one] at h2 h3 h4 h5 ⊢
  set W := ∑ i ∈ s, b i * w i
  have h8 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h5 hB0))
    (by positivity : 0 ≤ 6 * A ^ 2)
  have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * A)
  have h10 : (A + W) ^ 4 = A ^ 4 + 4 * A ^ 3 * W + 6 * A ^ 2 * W ^ 2 + 4 * A * W ^ 3 + W ^ 4 := by
    ring
  have h11 : ∀ X Y : ℝ, 6 * A ^ 2 * (B * (1 / 2 * (e * X + 1 / e * Y)))
      = 3 * A ^ 2 * B * e * X + 3 * A ^ 2 * B / e * Y := fun X Y => by field_simp; ring
  rw [h11] at h8
  rw [h10]
  linarith

/-- **Area of a sphere.** On the sphere of radius `r` about `p` let `ψ = A + ∑ⱼ bⱼ / |x - cⱼ|`.
Then the area is at most `4π r² meanBound A (∑ b) e q`. Each `cⱼ` may be inside or outside. -/
theorem conformalSphereArea_le_meanBound {ι : Type*} (s : Finset ι) {ψ : E3 → ℝ} {p : E3}
    {b : ι → ℝ} {c : ι → E3} {r A e q : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (he : 0 < e)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hψ : ∀ ω : sphere (0 : E3) 1,
      ψ (p + r • (ω : E3)) = A + ∑ i ∈ s, b i / ‖p + r • (ω : E3) - c i‖)
    (hpos : ∀ i ∈ s, ∃ m N, 0 ≤ m ∧ m < N ∧ RadiusDistance r (dist p (c i)) m N ∧
      1 / N ≤ e ∧ 1 / (N ^ 2 - m ^ 2) ≤ q) :
    conformalSphereArea ψ p r ≤ 4 * π * (r ^ 2 * meanBound A (∑ i ∈ s, b i) e q) := by
  have hne : ∀ i ∈ s, ∀ ω : sphere (0 : E3) 1, ‖p + r • (ω : E3) - c i‖ ≠ 0 := by
    intro i hi ω h0
    obtain ⟨m, N, -, hmN, h, -, -⟩ := hpos i hi
    have h1 : c i = p + r • (ω : E3) := (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    have h2 : dist p (c i) = r := by
      rw [h1, dist_self_add_right, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
        norm_of_nonneg hr.le]
    rcases h with h | h <;> linarith [h.1, h.2]
  set B := ∑ i ∈ s, b i with hB
  have hB0 : 0 ≤ B := sum_nonneg hb
  have hc : ∀ i ∈ s, ∀ k : ℕ, Integrable (fun ω : sphere (0 : E3) 1 =>
      1 / ‖p + r • (ω : E3) - c i‖ ^ k) (volume : Measure E3).toSphere := fun i hi k =>
    sphere_integrable (continuous_const.div (by fun_prop) fun ω => pow_ne_zero k (hne i hi ω))
  set C1 := 4 * A ^ 3 + 3 * A ^ 2 * B * e
  set C3 := 3 * A ^ 2 * B / e + 4 * A * B ^ 2
  set T : ι → sphere (0 : E3) 1 → ℝ := fun i ω => b i * (C1 * (1 / ‖p + r • (ω : E3) - c i‖ ^ 1)
    + C3 * (1 / ‖p + r • (ω : E3) - c i‖ ^ 3) + B ^ 3 * (1 / ‖p + r • (ω : E3) - c i‖ ^ 4))
    with hT
  have hTi : ∀ i ∈ s, Integrable (T i) (volume : Measure E3).toSphere := fun i hi =>
    ((((hc i hi 1).const_mul C1).add ((hc i hi 3).const_mul C3)).add
      ((hc i hi 4).const_mul (B ^ 3))).const_mul _
  have hTv : ∀ i ∈ s, ∫ ω, T i ω ∂(volume : Measure E3).toSphere
      ≤ b i * (4 * π * (C1 * e + C3 * (e * q) + B ^ 3 * q ^ 2)) := by
    intro i hi
    obtain ⟨m, N, hm, hmN, h, h1, h2⟩ := hpos i hi
    obtain ⟨k1, k3, k4⟩ := sphere_mean_bounds hr hm hmN h h1 h2
    have hi12 : Integrable (fun ω : sphere (0 : E3) 1 =>
        C1 * (1 / ‖p + r • (ω : E3) - c i‖ ^ 1) + C3 * (1 / ‖p + r • (ω : E3) - c i‖ ^ 3))
        (volume : Measure E3).toSphere :=
      ((hc i hi 1).const_mul C1).add ((hc i hi 3).const_mul C3)
    simp only [hT]
    rw [integral_const_mul, integral_add hi12 ((hc i hi 4).const_mul (B ^ 3)),
      integral_add ((hc i hi 1).const_mul C1) ((hc i hi 3).const_mul C3),
      integral_const_mul, integral_const_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hb i hi)
    have hC1 : 0 ≤ C1 := by positivity
    have hC3 : 0 ≤ C3 := by positivity
    have j1 := mul_le_mul_of_nonneg_left k1 hC1
    have j3 := mul_le_mul_of_nonneg_left k3 hC3
    have j4 := mul_le_mul_of_nonneg_left k4 (by positivity : 0 ≤ B ^ 3)
    linarith
  calc conformalSphereArea ψ p r
      ≤ ∫ ω, r ^ 2 * (A ^ 4 + ∑ i ∈ s, T i ω) ∂(volume : Measure E3).toSphere := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
          (((integrable_const _).add (integrable_finsetSum _ hTi)).const_mul _)
          (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hψ]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
        have h := add_sum_pow_four_le s (w := fun i => 1 / ‖p + r • (ω : E3) - c i‖) hA he hb
          fun i _ => by positivity
        simpa only [mul_one_div, one_div_pow, hT] using h
    _ = r ^ 2 * (4 * π * A ^ 4 + ∑ i ∈ s, ∫ ω, T i ω ∂(volume : Measure E3).toSphere) := by
        rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ hTi),
          integral_finsetSum _ hTi, integral_const, sphere_measure_univ, smul_eq_mul]
    _ ≤ r ^ 2 * (4 * π * A ^ 4
          + ∑ i ∈ s, b i * (4 * π * (C1 * e + C3 * (e * q) + B ^ 3 * q ^ 2))) := by
        gcongr with i hi
        exact hTv i hi
    _ = 4 * π * (r ^ 2 * meanBound A B e q) := by
        rw [← sum_mul, ← hB, meanBound]
        simp only [C1, C3]
        field_simp
        ring

end Penrose

end
