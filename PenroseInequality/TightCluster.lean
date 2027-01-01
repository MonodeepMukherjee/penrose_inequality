/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrillLindquist
public import PenroseInequality.MultipoleArithmetic
public import PenroseInequality.TightIntegrand
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A tight cluster of black holes on a line: the sharp inequality

Any number of Brill–Lindquist holes with any masses, on a line through their centre of mass and
within `S / 40 = M / 80` of it, where `S = ∑ α` and `M = 2 S`. The round sphere `r = S` has too
much area here, and for some mass ratios (for example 1 : 9) so does every level set of `ψ`.
The surface of revolution `r = S (1 + (5 / 7) q P₂(cos θ))`, where
`q = ∑ αᵢ zᵢ² / S³` is the quadrupole moment, has area at most `16π M²`. The factor `5 / 7` is the
optimal shift `(2 l + 1) / (l² + l + 1)` at `l = 2`.

The area of a surface of revolution `r = r(cos θ)` is *defined* here by the classical formula.
-/

@[expose] public section

namespace Penrose

open Real Set Finset Filter Topology MeasureTheory

/-- The point at distance `r` from the origin in the direction of cosine `x` to the axis. -/
noncomputable def meridian (r x : ℝ) : E3 := !₂[r * √(1 - x ^ 2), 0, r * x]

/-- The point at height `z` on the axis. -/
noncomputable def axisPoint (z : ℝ) : E3 := !₂[0, 0, z]

/-- Area in the metric `ψ⁴ δ` of the surface of revolution `r = r(x)`, `x = cos θ`, where `r'` is
the derivative in `x`. This is the classical formula; `ψ` is assumed symmetric about the axis. -/
noncomputable def revolutionArea (ψ : E3 → ℝ) (r r' : ℝ → ℝ) : ℝ :=
  2 * π * ∫ x in (-1 : ℝ)..1,
    ψ (meridian (r x) x) ^ 4 * (r x * √(r x ^ 2 + (1 - x ^ 2) * r' x ^ 2))

theorem norm_meridian_sub {r x : ℝ} (z : ℝ) (hx : x ^ 2 ≤ 1) :
    ‖meridian r x - axisPoint z‖ = √(r ^ 2 - 2 * r * (z * x) + z ^ 2) := by
  have h := sq_sqrt (sub_nonneg.2 hx)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  simp only [meridian, axisPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination r ^ 2 * h

/-- The mean value property of `1 / |x - c|` on the unit sphere, for a source on the axis. -/
theorem integral_source {z : ℝ} (hz : |z| ≤ 1 / 40) :
    ∫ x in (-1 : ℝ)..1, (√(1 - 2 * (z * x) + z ^ 2))⁻¹ = 2 := by
  by_cases h0 : z = 0
  · simp [h0]
    norm_num
  have hz1 := abs_le.1 hz
  have hpos : ∀ x ∈ uIcc (-1 : ℝ) 1, 0 < 1 - 2 * (z * x) + z ^ 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have := abs_le.1 (abs_mul_le_of hz (abs_le.2 hx))
    nlinarith
  have hd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun x => -(√(1 - 2 * (z * x) + z ^ 2)) / z) (√(1 - 2 * (z * x) + z ^ 2))⁻¹ x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * (z * x) + z ^ 2) (-(2 * z)) x := by
      refine ((((hasDerivAt_id' x).const_mul z).const_mul 2).const_sub 1
        |>.add_const (z ^ 2)).congr_deriv ?_
      ring
    refine ((h1.sqrt (hpos x hx).ne').neg.div_const z).congr_deriv ?_
    have := (sqrt_pos.2 (hpos x hx)).ne'
    field_simp
  have hc : ContinuousOn (fun x : ℝ => (√(1 - 2 * (z * x) + z ^ 2))⁻¹) (uIcc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun x hx => (sqrt_pos.2 (hpos x hx)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e1 : 1 - 2 * (z * 1) + z ^ 2 = (1 - z) ^ 2 := by ring
  have e2 : 1 - 2 * (z * -1) + z ^ 2 = (1 + z) ^ 2 := by ring
  rw [e1, e2, sqrt_sq (by linarith), sqrt_sq (by linarith)]
  field_simp
  ring

/-- The Legendre polynomials of degree 2 and 3. -/
noncomputable def leg₂ (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2

/-- The Legendre polynomial of degree 3. -/
noncomputable def leg₃ (x : ℝ) : ℝ := (5 * x ^ 3 - 3 * x) / 2

theorem abs_leg₂_le {x : ℝ} (hx : x ^ 2 ≤ 1) : |leg₂ x| ≤ 1 := by
  rw [leg₂, abs_le]
  constructor <;> nlinarith [sq_nonneg x]

theorem abs_leg₃_le {x : ℝ} (hx : x ^ 2 ≤ 1) : |leg₃ x| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, leg₃]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (5 * x ^ 2 - 1))]

/-- The quadratic form integrates to `-64 / 35 + (48 / 7) l²`. -/
theorem integral_quadPart (l : ℝ) :
    ∫ x in (-1 : ℝ)..1, quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2))
      = -64 / 35 + 48 / 7 * l ^ 2 := by
  have hd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt
      (fun x => (-356 / 49 : ℝ) * l ^ 0 * x ^ 1
        + (-12 / 1 : ℝ) * l ^ 1 * x ^ 2
        + (1312 / 49 : ℝ) * l ^ 0 * x ^ 3
        + (18 / 1 : ℝ) * l ^ 2 * x ^ 3
        + (28 / 1 : ℝ) * l ^ 1 * x ^ 4
        + (-5004 / 245 : ℝ) * l ^ 0 * x ^ 5
        + (-36 / 1 : ℝ) * l ^ 2 * x ^ 5
        + (-20 / 1 : ℝ) * l ^ 1 * x ^ 6
        + (150 / 7 : ℝ) * l ^ 2 * x ^ 7)
      (quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2))) x := by
    intro x _
    refine (((((((((((hasDerivAt_pow 1 x).const_mul ((-356 / 49 : ℝ) * l ^ 0)).add
      ((hasDerivAt_pow 2 x).const_mul ((-12 / 1 : ℝ) * l ^ 1))).add
      ((hasDerivAt_pow 3 x).const_mul ((1312 / 49 : ℝ) * l ^ 0))).add
      ((hasDerivAt_pow 3 x).const_mul ((18 / 1 : ℝ) * l ^ 2))).add
      ((hasDerivAt_pow 4 x).const_mul ((28 / 1 : ℝ) * l ^ 1))).add
      ((hasDerivAt_pow 5 x).const_mul ((-5004 / 245 : ℝ) * l ^ 0))).add
      ((hasDerivAt_pow 5 x).const_mul ((-36 / 1 : ℝ) * l ^ 2))).add
      ((hasDerivAt_pow 6 x).const_mul ((-20 / 1 : ℝ) * l ^ 1))).add
      ((hasDerivAt_pow 7 x).const_mul ((150 / 7 : ℝ) * l ^ 2)))).congr_deriv ?_
    simp only [quadPart, leg₂, leg₃]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by unfold quadPart leg₂ leg₃; fun_prop) _ _)]
  ring

/-- A quantity bounded by `q c` is `q` times a number bounded by `c`, also when `q = 0`. -/
theorem exists_factor {a q c : ℝ} (hq : 0 ≤ q) (hc : 0 ≤ c) (h : |a| ≤ q * c) :
    ∃ b, |b| ≤ c ∧ a = q * b := by
  rcases hq.eq_or_lt with h0 | h0
  · refine ⟨0, by simpa using hc, ?_⟩
    rw [← h0, zero_mul] at h ⊢
    exact abs_nonpos_iff.1 h
  · refine ⟨a / q, ?_, by field_simp⟩
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    linarith

variable {ι : Type*} [Fintype ι]

/-- Potential minus `1` of unit total mass on the unit sphere. -/
noncomputable def sphereExcess (a ζ : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ - 1

section

variable {a ζ : ι → ℝ}

theorem source_hyp {z x : ℝ} (hx : |x| ≤ 1) : |z * x| ≤ |z| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg z) hx

theorem fourth_le {z : ℝ} (hz : |z| ≤ 1 / 40) : |z| ^ 4 ≤ z ^ 2 / 1600 := by
  have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [show |z| ^ 4 = |z| ^ 2 * |z| ^ 2 by ring, sq_abs] at *
  nlinarith [sq_nonneg z]

theorem one_sub_pos {z x : ℝ} (hz : |z| ≤ 1 / 40) (hx : |x| ≤ 1) :
    0 < 1 - 2 * (z * x) + z ^ 2 := by
  have := abs_le.1 ((source_hyp (z := z) hx).trans hz)
  nlinarith

theorem sphereExcess_bound (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1) (h0 : ∑ i, a i * ζ i = 0)
    (hζ : ∀ i, |ζ i| ≤ 1 / 40) {x : ℝ} (hx : |x| ≤ 1) :
    |sphereExcess a ζ x - (∑ i, a i * ζ i ^ 2) * leg₂ x - (∑ i, a i * ζ i ^ 3) * leg₃ x|
      ≤ (∑ i, a i * ζ i ^ 2) * (1 / 800) := by
  have e : sphereExcess a ζ x - (∑ i, a i * ζ i ^ 2) * leg₂ x - (∑ i, a i * ζ i ^ 3) * leg₃ x
      = ∑ i, a i * ((√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ - tay (ζ i * x) |ζ i|) := by
    have e1 : ∀ i, a i * ((√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ - tay (ζ i * x) |ζ i|)
        = a i * (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ - a i - a i * ζ i * x
          - a i * ζ i ^ 2 * leg₂ x - a i * ζ i ^ 3 * leg₃ x := by
      intro i
      rw [tay, sq_abs, leg₂, leg₃]
      ring
    rw [sum_congr rfl fun i _ => e1 i]
    simp only [sum_sub_distrib, ← sum_mul]
    rw [h1, h0, sphereExcess]
    ring
  rw [e, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos (ha i), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ha i).le
  have hp := one_sub_pos (hζ i) hx
  have hg : 0 < (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ := inv_pos.2 (sqrt_pos.2 hp)
  have hD : (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ ^ 2 * (1 - 2 * (ζ i * x) + |ζ i| ^ 2) = 1 := by
    rw [inv_pow, sq_sqrt hp.le, sq_abs, inv_mul_cancel₀ hp.ne']
  obtain ⟨b1, b2⟩ := tay_bounds (abs_nonneg _) (hζ i) (source_hyp hx) hg hD
  have b3 := fourth_le (hζ i)
  rw [abs_le]
  constructor <;> linarith

/-- The potential on the displaced surface. -/
theorem potential_le (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1) (h0 : ∑ i, a i * ζ i = 0)
    (hζ : ∀ i, |ζ i| ≤ 1 / 40) {x v : ℝ} (hx : |x| ≤ 1) (hv : |v| ≤ 1 / 1000) :
    ∑ i, a i * (√((1 + v) ^ 2 - 2 * (1 + v) * (ζ i * x) + ζ i ^ 2))⁻¹
      ≤ 1 + sphereExcess a ζ x - v + v ^ 2 + 16 * |v| ^ 3
        + (∑ i, a i * ζ i ^ 2) * (-3 * v * leg₂ x + |v| / 200 + 12 * v ^ 2)
        + (∑ i, a i * ζ i ^ 3) * (-4 * v * leg₃ x) := by
  have e : ∀ i, a i * (√((1 + v) ^ 2 - 2 * (1 + v) * (ζ i * x) + ζ i ^ 2))⁻¹
      ≤ a i * (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ + a i * (-v + v ^ 2 + 16 * |v| ^ 3)
        + a i * ζ i * (-2 * v * x + 3 * v ^ 2 * x)
        + a i * ζ i ^ 2 * (-3 * v * leg₂ x + |v| / 200 + 12 * v ^ 2)
        + a i * ζ i ^ 3 * (-4 * v * leg₃ x) := by
    intro i
    have b := source_le (abs_nonneg _) (hζ i) (source_hyp hx) hv
    rw [tay', sq_abs] at b
    have b4 := mul_le_mul_of_nonneg_left (fourth_le (hζ i)) (abs_nonneg v)
    refine (mul_le_mul_of_nonneg_left (b.trans ?_) (ha i).le).trans_eq (b := a i *
      ((√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹ + (-v + v ^ 2 + 16 * |v| ^ 3)
        + ζ i * (-2 * v * x + 3 * v ^ 2 * x)
        + ζ i ^ 2 * (-3 * v * leg₂ x + |v| / 200 + 12 * v ^ 2)
        + ζ i ^ 3 * (-4 * v * leg₃ x))) (by ring)
    rw [leg₂, leg₃]
    linarith
  refine (sum_le_sum fun i _ => e i).trans_eq ?_
  simp only [sum_add_distrib, ← sum_mul]
  rw [h1, h0, sphereExcess]
  ring

/-- The pointwise bound for the normalized area integrand. -/
theorem normalized_integrand_le (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (h0 : ∑ i, a i * ζ i = 0) (hζ : ∀ i, |ζ i| ≤ 1 / 40) {q l : ℝ}
    (hq : q = ∑ i, a i * ζ i ^ 2) (hl : |l| ≤ 1 / 40) (hql : ∑ i, a i * ζ i ^ 3 = q * l)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 1600) {x : ℝ} (hx : |x| ≤ 1) :
    (1 + ∑ i, a i * (√((1 + 5 / 7 * q * leg₂ x) ^ 2
        - 2 * (1 + 5 / 7 * q * leg₂ x) * (ζ i * x) + ζ i ^ 2))⁻¹) ^ 4
      * ((1 + 5 / 7 * q * leg₂ x) ^ 2 + 225 / 98 * q ^ 2 * (x ^ 2 * (1 - x ^ 2)))
      ≤ 16 + 32 * sphereExcess a ζ x
        + q ^ 2 * (quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2)) + 3 / 4) := by
  have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 hx
  have hp := abs_leg₂_le hx2
  have ht := abs_leg₃_le hx2
  have hb := sphereExcess_bound ha h1 h0 hζ hx
  rw [← hq, hql] at hb
  obtain ⟨ε, hε, hm⟩ := exists_factor hq0 (by norm_num) hb
  have hv : |5 / 7 * q * leg₂ x| ≤ 5 / 7 * q := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 5 / 7 * q)]
    exact mul_le_of_le_one_right (by positivity) hp
  have hP := potential_le ha h1 h0 hζ hx (hv.trans (by linarith))
  rw [← hq, hql] at hP
  have hm' : sphereExcess a ζ x = q * (leg₂ x + l * leg₃ x + ε) := by linarith
  rw [hm'] at hP ⊢
  set p := leg₂ x
  set t := leg₃ x
  have hw1 : x ^ 2 * (1 - x ^ 2) ≤ 1 / 4 := by nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]
  refine integrand_le hq0 hq1 hp ht hl hε (mul_nonneg (sq_nonneg x) (by linarith)) hw1 ?_ ?_
  · exact add_nonneg zero_le_one
      (sum_nonneg fun i _ => mul_nonneg (ha i).le (inv_nonneg.2 (sqrt_nonneg _)))
  have v2 : (5 / 7 * q * p) ^ 2 ≤ (5 / 7 * q) ^ 2 := sq_le_sq' (abs_le.1 hv).1 (abs_le.1 hv).2
  have v3 : |5 / 7 * q * p| ^ 3 ≤ (5 / 7 * q) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv 3
  have q3 : q ^ 3 ≤ q ^ 2 * (1 / 1600) := by
    rw [pow_succ q 2]
    gcongr
  have er : 16 * |5 / 7 * q * p| ^ 3 + q * (|5 / 7 * q * p| / 200 + 12 * (5 / 7 * q * p) ^ 2)
      ≤ q ^ 2 * (1 / 80) := by
    have c1 := mul_le_mul_of_nonneg_left hv hq0
    have c2 := mul_le_mul_of_nonneg_left v2 hq0
    linarith [sq_nonneg q]
  linarith

theorem continuousOn_sphereExcess (hζ : ∀ i, |ζ i| ≤ 1 / 40) :
    ContinuousOn (sphereExcess a ζ) (uIcc (-1) 1) := by
  unfold sphereExcess
  refine ContinuousOn.sub (continuousOn_finsetSum _ fun i _ => ?_) continuousOn_const
  refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
  rw [Set.uIcc_of_le (by norm_num)] at hx
  exact (sqrt_pos.2 (one_sub_pos (hζ i) (abs_le.2 hx))).ne'

theorem integral_sphereExcess (h1 : ∑ i, a i = 1) (hζ : ∀ i, |ζ i| ≤ 1 / 40) :
    ∫ x in (-1 : ℝ)..1, sphereExcess a ζ x = 0 := by
  have hc : ∀ i, IntervalIntegrable
      (fun x => a i * (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹) volume (-1) 1 := by
    intro i
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact (sqrt_pos.2 (one_sub_pos (hζ i) (abs_le.2 hx))).ne'
  have hs : IntervalIntegrable
      (fun x => ∑ i, a i * (√(1 - 2 * (ζ i * x) + ζ i ^ 2))⁻¹) volume (-1) 1 := by
    have : IntervalIntegrable (fun x => sphereExcess a ζ x + 1) volume (-1) 1 :=
      ((continuousOn_sphereExcess (a := a) hζ).add
      (continuousOn_const (c := (1 : ℝ)))).intervalIntegrable (μ := volume)
    simpa [sphereExcess] using this
  unfold sphereExcess
  rw [intervalIntegral.integral_sub hs intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun i _ => hc i]
  simp only [intervalIntegral.integral_const_mul, integral_source (hζ _), ← sum_mul, h1]
  norm_num

/-- The normalized area integral is at most `32`, its value for Schwarzschild. -/
theorem normalized_integral_le (ha : ∀ i, 0 < a i) (h1 : ∑ i, a i = 1)
    (h0 : ∑ i, a i * ζ i = 0) (hζ : ∀ i, |ζ i| ≤ 1 / 40) {q : ℝ}
    (hq : q = ∑ i, a i * ζ i ^ 2) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1)
    (hle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ≤
      (1 + ∑ i, a i * (√((1 + 5 / 7 * q * leg₂ x) ^ 2
        - 2 * (1 + 5 / 7 * q * leg₂ x) * (ζ i * x) + ζ i ^ 2))⁻¹) ^ 4
      * ((1 + 5 / 7 * q * leg₂ x) ^ 2 + 225 / 98 * q ^ 2 * (x ^ 2 * (1 - x ^ 2)))) :
    ∫ x in (-1 : ℝ)..1, f x ≤ 32 := by
  have hq0 : 0 ≤ q := hq ▸ sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
  have hz2 : ∀ i, ζ i ^ 2 ≤ 1 / 1600 := fun i => by
    have := pow_le_pow_left₀ (abs_nonneg _) (hζ i) 2
    rw [sq_abs] at this
    linarith
  have hq1 : q ≤ 1 / 1600 := by
    calc q ≤ ∑ i, a i * (1 / 1600) := hq ▸ sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hz2 i) (ha i).le
      _ = 1 / 1600 := by rw [← sum_mul, h1, one_mul]
  have h3 : |∑ i, a i * ζ i ^ 3| ≤ q * (1 / 40) := by
    rw [hq, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (ha i), mul_assoc, show ζ i ^ 3 = ζ i ^ 2 * ζ i by ring, abs_mul,
      abs_of_nonneg (sq_nonneg (ζ i))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hζ i) (sq_nonneg _)) (ha i).le
  obtain ⟨l, hl, hql⟩ := exists_factor hq0 (by norm_num) h3
  have hQc : Continuous fun x : ℝ =>
      quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2)) := by
    unfold quadPart leg₂ leg₃
    fun_prop
  have i1 := (continuousOn_sphereExcess (a := a) hζ).intervalIntegrable (μ := volume)
  have i2 := hQc.intervalIntegrable (μ := volume) (-1) 1
  have hE : IntervalIntegrable (fun x => 32 * sphereExcess a ζ x) volume (-1) 1 :=
    i1.const_mul 32
  have hR : IntervalIntegrable (fun x => q ^ 2
      * (quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2)) + 3 / 4)) volume (-1) 1 :=
    (i2.add intervalIntegrable_const).const_mul _
  have hL : IntervalIntegrable (fun x => 16 + 32 * sphereExcess a ζ x) volume (-1) 1 :=
    intervalIntegrable_const.add hE
  have hl2 : l ^ 2 ≤ 1 / 1600 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at this
    linarith
  calc ∫ x in (-1 : ℝ)..1, f x
      ≤ ∫ x in (-1 : ℝ)..1, (16 + 32 * sphereExcess a ζ x + q ^ 2
          * (quadPart (leg₂ x) (leg₃ x) l (x ^ 2 * (1 - x ^ 2)) + 3 / 4)) :=
        intervalIntegral.integral_mono_on (by norm_num) hf (hL.add hR) fun x hx =>
          (hle x hx).trans
            (normalized_integrand_le ha h1 h0 hζ hq hl hql hq0 hq1 (abs_le.2 hx))
    _ = 32 + q ^ 2 * (-64 / 35 + 48 / 7 * l ^ 2 + 3 / 2) := by
        rw [intervalIntegral.integral_add hL hR, intervalIntegral.integral_add
          intervalIntegrable_const hE, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_sphereExcess h1 hζ,
          intervalIntegral.integral_add i2 intervalIntegrable_const, integral_quadPart,
          intervalIntegral.integral_const, intervalIntegral.integral_const]
        norm_num
    _ ≤ 32 := by nlinarith [sq_nonneg q]

end

/-- `A` is at most the area of every surface of revolution `r = r(cos θ)` around the axis that
encloses the punctures at heights `z i`. The least enclosing area has this property. -/
def IsRevolutionFloor (ψ : E3 → ℝ) (z : ι → ℝ) (A : ℝ) : Prop :=
  ∀ r r' : ℝ → ℝ, Continuous r' → (∀ x, HasDerivAt r (r' x) x) →
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i, |z i| < r x) → A ≤ revolutionArea ψ r r'

/-- The quadrupole surface has area at most `64 π S² = 16 π M²`. -/
theorem revolutionArea_quadrupole_le [Nonempty ι] {α z : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hcm : ∑ i, α i * z i = 0) (hz : ∀ i, |z i| ≤ (∑ k, α k) / 40) {S q : ℝ}
    (hS : S = ∑ k, α k) (hq : q = ∑ i, α i / S * (z i / S) ^ 2) :
    revolutionArea (brillLindquist α fun i => axisPoint (z i))
      (fun x => S * (1 + 5 / 7 * q * leg₂ x)) (fun x => S * (15 / 7 * q * x))
      ≤ 64 * π * S ^ 2 := by
  have hS0 : 0 < S := hS ▸ sum_pos (fun i _ => hα i) univ_nonempty
  rw [← hS] at hz
  have ha : ∀ i, 0 < α i / S := fun i => div_pos (hα i) hS0
  have h1 : ∑ i, α i / S = 1 := by rw [← sum_div, ← hS, div_self hS0.ne']
  have h0 : ∑ i, α i / S * (z i / S) = 0 := by
    have : ∀ i, α i / S * (z i / S) = α i * z i * (1 / S ^ 2) := fun i => by field_simp
    rw [sum_congr rfl fun i _ => this i, ← sum_mul, hcm, zero_mul]
  have hζ : ∀ i, |z i / S| ≤ 1 / 40 := fun i => by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    linarith [hz i]
  have hq0 : 0 ≤ q := hq ▸ sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
  have hq1 : q ≤ 1 := by
    calc q ≤ ∑ i, α i / S * 1 := hq ▸ sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (ha i).le
          exact (sq_le_one_iff_abs_le_one _).2 ((hζ i).trans (by norm_num))
      _ = 1 := by rw [← sum_mul, h1, one_mul]
  have hR : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / 4 ≤ 1 + 5 / 7 * q * leg₂ x := by
    intro x _
    have : -(1 / 2) ≤ leg₂ x := by
      rw [leg₂]
      nlinarith [sq_nonneg x]
    nlinarith [mul_le_mul_of_nonneg_left this hq0]
  have hE : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 < (1 + 5 / 7 * q * leg₂ x) ^ 2
      - 2 * (1 + 5 / 7 * q * leg₂ x) * (z i / S * x) + (z i / S) ^ 2 := by
    intro x hx i
    have b := abs_le.1 ((source_hyp (z := z i / S) (abs_le.2 hx)).trans (hζ i))
    have := hR x hx
    nlinarith [sq_nonneg (z i / S)]
  have hψ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, brillLindquist α (fun i => axisPoint (z i))
      (meridian (S * (1 + 5 / 7 * q * leg₂ x)) x)
      = 1 + ∑ i, α i / S * (√((1 + 5 / 7 * q * leg₂ x) ^ 2
        - 2 * (1 + 5 / 7 * q * leg₂ x) * (z i / S * x) + (z i / S) ^ 2))⁻¹ := by
    intro x hx
    rw [brillLindquist]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [norm_meridian_sub _ ((sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx))]
    have e : (S * (1 + 5 / 7 * q * leg₂ x)) ^ 2
        - 2 * (S * (1 + 5 / 7 * q * leg₂ x)) * (z i * x) + z i ^ 2
        = S ^ 2 * ((1 + 5 / 7 * q * leg₂ x) ^ 2
          - 2 * (1 + 5 / 7 * q * leg₂ x) * (z i / S * x) + (z i / S) ^ 2) := by
      field_simp
    rw [e, sqrt_mul (sq_nonneg S), sqrt_sq hS0.le, div_mul_eq_div_div, div_eq_mul_inv (α i / S)]
  let F : ℝ → ℝ := fun x => (1 + ∑ i, α i / S * (√((1 + 5 / 7 * q * leg₂ x) ^ 2
      - 2 * (1 + 5 / 7 * q * leg₂ x) * (z i / S * x) + (z i / S) ^ 2))⁻¹) ^ 4
    * ((1 + 5 / 7 * q * leg₂ x)
      * √((1 + 5 / 7 * q * leg₂ x) ^ 2 + (1 - x ^ 2) * (15 / 7 * q * x) ^ 2))
  have hFc : ContinuousOn F (Set.uIcc (-1) 1) := by
    have hl : Continuous leg₂ := by
      unfold leg₂
      fun_prop
    refine ContinuousOn.mul (ContinuousOn.pow (continuousOn_const.add
      (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
        (ContinuousOn.inv₀ (by fun_prop) fun x hx => ?_))) 4) (by fun_prop)
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact (sqrt_pos.2 (hE x hx i)).ne'
  have hint : revolutionArea (brillLindquist α fun i => axisPoint (z i))
      (fun x => S * (1 + 5 / 7 * q * leg₂ x)) (fun x => S * (15 / 7 * q * x))
      = 2 * π * (S ^ 2 * ∫ x in (-1 : ℝ)..1, F x) := by
    rw [revolutionArea, ← intervalIntegral.integral_const_mul (S ^ 2) F]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [F]
    rw [hψ x hx]
    have e : (S * (1 + 5 / 7 * q * leg₂ x)) ^ 2 + (1 - x ^ 2) * (S * (15 / 7 * q * x)) ^ 2
        = S ^ 2 * ((1 + 5 / 7 * q * leg₂ x) ^ 2 + (1 - x ^ 2) * (15 / 7 * q * x) ^ 2) := by ring
    rw [e, sqrt_mul (sq_nonneg S), sqrt_sq hS0.le]
    ring
  have hmain : ∫ x in (-1 : ℝ)..1, F x ≤ 32 := by
    refine normalized_integral_le ha h1 h0 hζ hq hFc.intervalIntegrable fun x hx => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hr := hR x hx
    have hx2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx)
    have hy : 0 ≤ (1 - x ^ 2) * (15 / 7 * q * x) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hsq := sq_sqrt (add_nonneg (sq_nonneg (1 + 5 / 7 * q * leg₂ x)) hy)
    have e : (1 - x ^ 2) * (15 / 7 * q * x) ^ 2
        = 2 * (225 / 98 * q ^ 2 * (x ^ 2 * (1 - x ^ 2))) := by ring
    nlinarith [sq_nonneg (√((1 + 5 / 7 * q * leg₂ x) ^ 2
      + (1 - x ^ 2) * (15 / 7 * q * x) ^ 2) - (1 + 5 / 7 * q * leg₂ x))]
  rw [hint]
  have : 0 ≤ 2 * π * S ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmain this]

/-- **Sharp Penrose inequality for a tight cluster on a line.** Any number of black holes with
any masses, on an axis through their centre of mass and within `(∑ α) / 40 = M / 80` of it. -/
theorem tight_cluster_penrose [Nonempty ι] {α z : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hcm : ∑ i, α i * z i = 0) (hz : ∀ i, |z i| ≤ (∑ k, α k) / 40) {A M : ℝ}
    (hA : IsRevolutionFloor (brillLindquist α fun i => axisPoint (z i)) z A)
    (hM : HasConformalMass (brillLindquist α fun i => axisPoint (z i)) M) :
    penroseMass A ≤ M := by
  have : (Bornology.cobounded E3).NeBot := inferInstance
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α _)
  have hS0 : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  rw [hM', penroseMass_le_iff (by positivity)]
  set S := ∑ k, α k with hS
  have hq0 : 0 ≤ ∑ i, α i / S * (z i / S) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (div_pos (hα i) hS0).le (sq_nonneg _)
  have hq1 : ∑ i, α i / S * (z i / S) ^ 2 ≤ 1 := by
    calc ∑ i, α i / S * (z i / S) ^ 2 ≤ ∑ i, α i / S * 1 := sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (div_pos (hα i) hS0).le
          rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hS0, div_le_one hS0]
          linarith [hz i]
      _ = 1 := by rw [← sum_mul, ← sum_div, ← hS, div_self hS0.ne', one_mul]
  refine (hA (fun x => S * (1 + 5 / 7 * (∑ i, α i / S * (z i / S) ^ 2) * leg₂ x))
    (fun x => S * (15 / 7 * (∑ i, α i / S * (z i / S) ^ 2) * x)) (by fun_prop) ?_ ?_).trans
    ((revolutionArea_quadrupole_le hα hcm hz hS rfl).trans_eq (by ring))
  · intro x
    have h := (((hasDerivAt_pow 2 x).const_mul 3).sub_const 1).div_const 2
    refine (((h.const_mul (5 / 7 * ∑ i, α i / S * (z i / S) ^ 2)).const_add 1).const_mul
      S).congr_deriv ?_
    push_cast
    ring
  · intro x _ i
    have hp : -(1 / 2) ≤ leg₂ x := by
      rw [leg₂]
      nlinarith [sq_nonneg x]
    have h2 : 1 / 4 ≤ 1 + 5 / 7 * (∑ i, α i / S * (z i / S) ^ 2) * leg₂ x := by
      nlinarith [mul_le_mul_of_nonneg_left hp hq0]
    calc |z i| ≤ S / 40 := hz i
      _ < S * (1 / 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hS0.le

end Penrose

end
