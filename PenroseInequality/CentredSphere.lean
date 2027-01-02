/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EnclosingSphere

/-!
# One sphere about the centre of mass

`PenroseInequality.EnclosingSphere` puts one sphere around all the punctures, about any point, and
its constant is `1 + O(δ²)` for punctures within `δ`. About the centre of mass the first-order
terms cancel, and the constant is `1 + O(δ⁴)`.

Let `S = ∑ α = M / 2`, let `p` be the centre of mass and let all punctures be within `η S` of `p`,
`η < 1`. On the sphere of radius `S` about `p` write `S / |x - cᵢ| = 1 + ⟪cᵢ - p, ω⟫ / S + vᵢ`.

* `inv_sqrt_le`: `vᵢ ≤ η² / (1 - η)`;
* `integral_remainder`, `integral_remainder_sq_le`: `vᵢ` has mean `0`, and `vᵢ²` has mean at most
  `η⁴ / (5 (1 - η²))`;
* `brillLindquist_penrose_centred`: `√(A / 16π) ≤ √(centredConstant η) M`, for any number of
  punctures and any positive masses;
* `brillLindquist_penrose_diameter`: if all mutual distances are at most `M / 4`, the constant is
  at most `1.0147`.

The constant is not sharp. These data have `K = 0`, where Bray's theorem gives the constant `1`; it
is not proved here. What is left on paper about the area is stated in
`PenroseInequality.Perimeter`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

/-! ### One puncture: the remainder after the first-order term -/

section OneVariable

variable {h t : ℝ}

/-- `1 / √(1 + h² - 2 h t)` minus its first-order part in `h`. -/
noncomputable def remainder (h t : ℝ) : ℝ := 1 / √(1 + h ^ 2 - 2 * h * t) - 1 - h * t

theorem chord_unit_pos (h0 : 0 ≤ h) (h1 : h < 1) (ht : t ≤ 1) : 0 < 1 + h ^ 2 - 2 * h * t := by
  nlinarith [pow_pos (sub_pos.2 h1) 2, mul_nonneg h0 (sub_nonneg.2 ht)]

/-- By convexity in `t`. -/
theorem inv_sqrt_le (h0 : 0 ≤ h) (h1 : h < 1) (ht0 : -1 ≤ t) (ht : t ≤ 1) :
    1 / √(1 + h ^ 2 - 2 * h * t) ≤ (1 + h * t) / (1 - h ^ 2) := by
  have hc := chord_unit_pos h0 h1 ht
  have hs := sqrt_pos.2 hc
  have hs2 := sq_sqrt hc.le
  set s := √(1 + h ^ 2 - 2 * h * t)
  have ha : 1 - h ≤ s := by
    refine le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg h0 (sub_nonneg.2 ht)]
  have hb : s ≤ 1 + h := by
    refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg h0 (neg_le_iff_add_nonneg.1 ht0)]
  have hq : 0 < 1 - h ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hs hq]
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))
    (by linarith : 0 ≤ s + 2)
  have h4 : h * t = (1 + h ^ 2 - s ^ 2) / 2 := by rw [hs2]; ring
  rw [h4]
  nlinarith

theorem remainder_le {η : ℝ} (h0 : 0 ≤ h) (hη : h ≤ η) (h1 : η < 1) (ht0 : -1 ≤ t)
    (ht : t ≤ 1) : remainder h t ≤ η ^ 2 / (1 - η) := by
  have hh := hη.trans_lt h1
  have hq : 0 < 1 - h ^ 2 := by nlinarith
  have h2 := inv_sqrt_le h0 hh ht0 ht
  have h3 : (1 + h * t) / (1 - h ^ 2) - 1 - h * t ≤ h ^ 2 / (1 - h) := by
    have e1 : (1 + h * t) / (1 - h ^ 2) - 1 - h * t = h ^ 2 * (1 + h * t) / (1 - h ^ 2) := by
      field_simp
      ring
    have e2 : h ^ 2 / (1 - h) = h ^ 2 * (1 + h) / (1 - h ^ 2) := by
      have : 1 - h ≠ 0 := by linarith
      rw [div_eq_div_iff this hq.ne']
      ring
    rw [e1, e2]
    gcongr
    nlinarith
  have h4 : h ^ 2 / (1 - h) ≤ η ^ 2 / (1 - η) := by
    have : 0 < 1 - η := by linarith
    gcongr
  unfold remainder
  linarith

theorem continuousOn_remainder (h0 : 0 ≤ h) (h1 : h < 1) :
    ContinuousOn (remainder h) (Icc (-1) 1) := by
  refine ((continuousOn_const.div (by fun_prop) fun t ht => ?_).sub continuousOn_const).sub
    (by fun_prop)
  exact (sqrt_pos.2 (chord_unit_pos h0 h1 ht.2)).ne'

theorem hasDerivAt_sqrt_unit (h0 : 0 ≤ h) (h1 : h < 1) (ht : t ≤ 1) :
    HasDerivAt (fun t => √(1 + h ^ 2 - 2 * h * t)) (-h / √(1 + h ^ 2 - 2 * h * t)) t := by
  have h2 := (((hasDerivAt_id' t).const_mul (2 * h)).const_sub (1 + h ^ 2)).sqrt
    (chord_unit_pos h0 h1 ht).ne'
  refine h2.congr_deriv ?_
  have := (sqrt_pos.2 (chord_unit_pos h0 h1 ht)).ne'
  field_simp

theorem sqrt_unit_one (h1 : h < 1) : √(1 + h ^ 2 - 2 * h * 1) = 1 - h := by
  rw [show 1 + h ^ 2 - 2 * h * 1 = (1 - h) ^ 2 by ring, sqrt_sq (by linarith)]

theorem sqrt_unit_neg_one (h0 : 0 ≤ h) : √(1 + h ^ 2 - 2 * h * -1) = 1 + h := by
  rw [show 1 + h ^ 2 - 2 * h * -1 = (1 + h) ^ 2 by ring, sqrt_sq (by linarith)]

theorem integral_remainder (h0 : 0 < h) (h1 : h < 1) :
    ∫ t in (-1 : ℝ)..1, remainder h t = 0 := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  have hG : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun t => -(1 / h) * √(1 + h ^ 2 - 2 * h * t) - t - h / 2 * t ^ 2) (remainder h t) t := by
    intro t ht
    rw [hI] at ht
    have hs := (sqrt_pos.2 (chord_unit_pos h0.le h1 ht.2)).ne'
    refine ((((hasDerivAt_sqrt_unit h0.le h1 ht.2).const_mul (-(1 / h))).sub
      (hasDerivAt_id' t)).sub ((hasDerivAt_pow 2 t).const_mul (h / 2))).congr_deriv ?_
    unfold remainder
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (ContinuousOn.intervalIntegrable (hI ▸ continuousOn_remainder h0.le h1)),
    sqrt_unit_one h1, sqrt_unit_neg_one h0.le]
  field_simp
  ring

/-- The series of `log ((1 + h) / (1 - h))`, cut after two terms. -/
theorem log_sub_log_le (h0 : 0 ≤ h) (h1 : h < 1) :
    log (1 + h) - log (1 - h) ≤ 2 * h + 2 / 3 * h ^ 3 + 2 / 5 * (h ^ 5 / (1 - h ^ 2)) := by
  set f : ℝ → ℝ := fun h => 2 * h + 2 / 3 * h ^ 3 + 2 / 5 * (h ^ 5 / (1 - h ^ 2))
    - (log (1 + h) - log (1 - h)) with hf
  have hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt f (4 / 5 * (x ^ 6 / (1 - x ^ 2) ^ 2)) x := by
    intro x hx
    have e1 : 1 - x ≠ 0 := by linarith [hx.2]
    have e2 : 1 + x ≠ 0 := by linarith [hx.1]
    have e3 : 1 - x ^ 2 ≠ 0 := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      exact mul_ne_zero e1 e2
    have d1 := ((hasDerivAt_id' x).const_add 1).log e2
    have d2 := ((hasDerivAt_id' x).const_sub 1).log e1
    have d3 := (hasDerivAt_pow 5 x).div ((hasDerivAt_pow 2 x).const_sub 1) e3
    refine ((((hasDerivAt_id' x).const_mul 2).add ((hasDerivAt_pow 3 x).const_mul (2 / 3))).add
      (d3.const_mul (2 / 5))).sub (d1.sub d2) |>.congr_deriv ?_
    have e4 : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
      field_simp
      ring
    rw [e4]
    push_cast
    field_simp
    ring
  have hm : MonotoneOn f (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    positivity
  have h2 := hm ⟨le_rfl, one_pos⟩ ⟨h0, h1⟩ h0
  have h3 : f 0 = 0 := by simp [hf]
  rw [h3, hf] at h2
  simp only at h2
  linarith

theorem integral_remainder_sq (h0 : 0 < h) (h1 : h < 1) :
    ∫ t in (-1 : ℝ)..1, remainder h t ^ 2
      = (log (1 + h) - log (1 - h)) / h - 2 - 2 / 3 * h ^ 2 := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  set s : ℝ → ℝ := fun t => √(1 + h ^ 2 - 2 * h * t) with hsdef
  have hG : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun t => -(1 / h) * log (s t) + 2 / h * s t
        + 1 / h * ((1 + h ^ 2) * s t - 1 / 3 * s t ^ 3) + (t + h * t ^ 2 + h ^ 2 / 3 * t ^ 3))
      (remainder h t ^ 2) t := by
    intro t ht
    rw [hI] at ht
    have hc := chord_unit_pos h0.le h1 ht.2
    have hs : s t ≠ 0 := (sqrt_pos.2 hc).ne'
    have hs2 : s t ^ 2 = 1 + h ^ 2 - 2 * h * t := sq_sqrt hc.le
    have d : HasDerivAt s (-h / s t) t := hasDerivAt_sqrt_unit h0.le h1 ht.2
    refine ((((d.log hs).const_mul (-(1 / h))).add (d.const_mul (2 / h))).add
      (((d.const_mul (1 + h ^ 2)).sub ((d.pow 3).const_mul (1 / 3))).const_mul (1 / h))).add
      (((hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).const_mul h)).add
        ((hasDerivAt_pow 3 t).const_mul (h ^ 2 / 3))) |>.congr_deriv ?_
    have e : remainder h t = 1 / s t - 1 - h * t := rfl
    have e2 : h * t = (1 + h ^ 2 - s t ^ 2) / 2 := by rw [hs2]; ring
    have e3 : t = (1 + h ^ 2 - s t ^ 2) / (2 * h) := by
      rw [hs2]
      field_simp
      ring
    rw [e, e2]
    generalize s t = y at *
    subst e3
    push_cast
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (ContinuousOn.intervalIntegrable (hI ▸ (continuousOn_remainder h0.le h1).pow 2))]
  have e1 : s 1 = 1 - h := sqrt_unit_one h1
  have e2 : s (-1) = 1 + h := sqrt_unit_neg_one h0.le
  rw [e1, e2]
  field_simp
  ring

theorem integral_remainder_sq_le {η : ℝ} (h0 : 0 < h) (hη : h ≤ η) (h1 : η < 1) :
    ∫ t in (-1 : ℝ)..1, remainder h t ^ 2 ≤ 2 * (η ^ 4 / (5 * (1 - η ^ 2))) := by
  have hh := hη.trans_lt h1
  have hq : 0 < 1 - h ^ 2 := by nlinarith
  have hq' : 0 < 1 - η ^ 2 := by nlinarith
  rw [integral_remainder_sq h0 hh]
  have h2 : (log (1 + h) - log (1 - h)) / h
      ≤ 2 + 2 / 3 * h ^ 2 + 2 * (h ^ 4 / (5 * (1 - h ^ 2))) := by
    rw [div_le_iff₀ h0]
    refine (log_sub_log_le h0.le hh).trans_eq ?_
    field_simp
  have h3 : h ^ 4 / (5 * (1 - h ^ 2)) ≤ η ^ 4 / (5 * (1 - η ^ 2)) := by gcongr
  linarith

end OneVariable

/-! ### The remainder on the sphere -/

section Sphere

variable {S η : ℝ} {p c : E3}

/-- `S / |x - c|` at `x = p + S ω`, minus its first-order part. -/
noncomputable def sphereRemainder (S : ℝ) (p c : E3) (ω : sphere (0 : E3) 1) : ℝ :=
  S / ‖p + S • (ω : E3) - c‖ - 1 - ⟪c - p, (ω : E3)⟫ / S

/-- Off the centre, it is `remainder` of the cosine. -/
theorem sphereRemainder_eq (hS : 0 < S) (hc : 0 < dist p c) :
    ∃ u : E3, ‖u‖ = 1 ∧ ∀ ω, sphereRemainder S p c ω
      = remainder (dist p c / S) ⟪u, (ω : E3)⟫ := by
  have hn : ‖c - p‖ = dist p c := by rw [dist_comm, dist_eq_norm]
  have hu : ‖(dist p c)⁻¹ • (c - p)‖ = 1 := by
    rw [norm_smul, hn, norm_of_nonneg (by positivity), inv_mul_cancel₀ hc.ne']
  have hcu : c - p = dist p c • ((dist p c)⁻¹ • (c - p)) := by
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  refine ⟨_, hu, fun ω => ?_⟩
  set u := (dist p c)⁻¹ • (c - p)
  have h1 : ⟪c - p, (ω : E3)⟫ = dist p c * ⟪u, (ω : E3)⟫ := by
    conv_lhs => rw [hcu]
    exact real_inner_smul_left _ _ _
  rw [sphereRemainder, remainder, norm_sphere_sub hu hcu ω, h1]
  have h2 : dist p c ^ 2 + S ^ 2 - 2 * S * dist p c * ⟪u, (ω : E3)⟫
      = S ^ 2 * (1 + (dist p c / S) ^ 2 - 2 * (dist p c / S) * ⟪u, (ω : E3)⟫) := by
    field_simp
    ring
  rw [h2, sqrt_mul (sq_nonneg S), sqrt_sq hS.le, div_mul_eq_div_div, div_self hS.ne']
  ring

theorem sphereRemainder_self (hS : 0 < S) (ω : sphere (0 : E3) 1) :
    sphereRemainder S p p ω = 0 := by
  rw [sphereRemainder, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
    norm_of_nonneg hS.le, sub_self, inner_zero_left, div_self hS.ne']
  ring

/-- All that is needed about one puncture. -/
theorem sphereRemainder_bounds (hS : 0 < S) (hc : dist p c ≤ η * S) (h1 : η < 1) :
    (∀ ω, sphereRemainder S p c ω ≤ η ^ 2 / (1 - η)) ∧
      Continuous (sphereRemainder S p c) ∧
      ∫ ω, sphereRemainder S p c ω ∂(volume : Measure E3).toSphere = 0 ∧
      ∫ ω, sphereRemainder S p c ω ^ 2 ∂(volume : Measure E3).toSphere
        ≤ 4 * π * (η ^ 4 / (5 * (1 - η ^ 2))) := by
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left (dist_nonneg.trans hc) hS
  have hq : 0 < 1 - η ^ 2 := by nlinarith
  have hq1 : 0 < 1 - η := by linarith
  rcases (dist_nonneg (x := p) (y := c)).eq_or_lt with h | h
  · obtain rfl : p = c := dist_eq_zero.1 h.symm
    have h0 : sphereRemainder S p p = fun _ => 0 := funext (sphereRemainder_self hS)
    rw [h0]
    refine ⟨fun _ => by positivity, continuous_const, by simp, ?_⟩
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity
  · obtain ⟨u, hu, he⟩ := sphereRemainder_eq hS h
    have h0 : 0 < dist p c / S := by positivity
    have hle : dist p c / S ≤ η := (div_le_iff₀ hS).2 hc
    have hmem : ∀ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω =>
      abs_le.1 (abs_inner_sphere_le hu ω)
    have hcont := continuousOn_remainder h0.le (hle.trans_lt h1)
    have he' : sphereRemainder S p c
        = fun ω : sphere (0 : E3) 1 => remainder (dist p c / S) ⟪u, (ω : E3)⟫ := funext he
    rw [he']
    refine ⟨fun ω => remainder_le h0.le hle h1 (hmem ω).1 (hmem ω).2,
      hcont.comp_continuous (by fun_prop) hmem, ?_, ?_⟩
    · rw [sphere_integral_comp_inner hu hcont, integral_remainder h0 (hle.trans_lt h1), mul_zero]
    · rw [sphere_integral_comp_inner hu (g := fun t => remainder (dist p c / S) t ^ 2)
        (hcont.pow 2)]
      have h3 := mul_le_mul_of_nonneg_left (integral_remainder_sq_le h0 hle h1)
        (by positivity : 0 ≤ 2 * π)
      linarith

end Sphere

/-! ### All punctures -/

/-- Bound for `A / 16πM²` when all punctures are within `η M / 2` of the centre of mass. -/
noncomputable def centredConstant (η : ℝ) : ℝ :=
  1 + (24 + 8 * (η ^ 2 / (1 - η)) + (η ^ 2 / (1 - η)) ^ 2) / 16 * (η ^ 4 / (5 * (1 - η ^ 2)))

variable {ι : Type*} [Fintype ι]

/-- `(2 + V)⁴` for a weighted mean `V ∈ [-1, w]`. -/
theorem two_add_sum_pow_four_le {x v : ι → ℝ} {w : ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1)
    (hv : ∀ i, v i ≤ w) (hV : -1 ≤ ∑ i, x i * v i) :
    (2 + ∑ i, x i * v i) ^ 4
      ≤ ∑ i, x i * (16 + 32 * v i + (24 + 8 * w + w ^ 2) * v i ^ 2) := by
  set V := ∑ i, x i * v i with hVdef
  have hVw : V ≤ w := by
    calc V ≤ ∑ i, x i * w := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hx i)
      _ = w := by rw [← sum_mul, h1, one_mul]
  have hJ : V ^ 2 ≤ ∑ i, x i * v i ^ 2 := by
    have h2 : 0 ≤ ∑ i, x i * (v i - V) ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)
    have h3 : ∑ i, x i * (v i - V) ^ 2 = ∑ i, x i * v i ^ 2 - 2 * V * V + V ^ 2 := by
      have : ∀ i, x i * (v i - V) ^ 2 = x i * v i ^ 2 - 2 * V * (x i * v i) + V ^ 2 * x i :=
        fun i => by ring
      simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, ← hVdef, mul_one]
    linarith
  have hK : 0 ≤ 24 + 8 * w + w ^ 2 := by nlinarith [sq_nonneg (w + 4)]
  have h4 : ∑ i, x i * (16 + 32 * v i + (24 + 8 * w + w ^ 2) * v i ^ 2)
      = 16 + 32 * V + (24 + 8 * w + w ^ 2) * ∑ i, x i * v i ^ 2 := by
    have : ∀ i, x i * (16 + 32 * v i + (24 + 8 * w + w ^ 2) * v i ^ 2)
        = 16 * x i + 32 * (x i * v i) + (24 + 8 * w + w ^ 2) * (x i * v i ^ 2) :=
      fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum, h1, ← hVdef, mul_one]
  rw [h4]
  have h5 : 8 * V + V ^ 2 ≤ 8 * w + w ^ 2 := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg V)
  have h7 := mul_le_mul_of_nonneg_left hJ hK
  nlinarith

/-- Area of the sphere of radius `S = ∑ α` about the centre of mass `p`. -/
theorem conformalSphereArea_centred_le [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} (hp : ∑ i, α i • (c i - p) = 0) {η : ℝ} (h1 : η < 1)
    (hδ : ∀ i, dist p (c i) ≤ η * ∑ k, α k) :
    conformalSphereArea (brillLindquist α c) p (∑ k, α k)
      ≤ 64 * π * (∑ k, α k) ^ 2 * centredConstant η := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  set w := η ^ 2 / (1 - η) with hw
  set m := η ^ 4 / (5 * (1 - η ^ 2)) with hm
  set v : ι → sphere (0 : E3) 1 → ℝ := fun i => sphereRemainder S p (c i) with hvdef
  have hb := fun i => sphereRemainder_bounds hS (hδ i) h1
  have hx : ∀ i, 0 ≤ α i / S := fun i => div_nonneg (hα i).le hS.le
  have hx1 : ∑ i, α i / S = 1 := by rw [← sum_div, ← hSdef, div_self hS.ne']
  have hlin : ∀ ω : sphere (0 : E3) 1, ∑ i, α i * ⟪c i - p, (ω : E3)⟫ = 0 := fun ω => by
    have h2 := congrArg (fun y : E3 => ⟪y, (ω : E3)⟫) hp
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h2
  have hψ : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (p + S • (ω : E3))
      = 2 + ∑ i, α i / S * v i ω := by
    intro ω
    have h2 : ∀ i, α i / S * v i ω = α i / ‖p + S • (ω : E3) - c i‖ - α i / S
        - α i * ⟪c i - p, (ω : E3)⟫ / S ^ 2 := fun i => by
      simp only [hvdef, sphereRemainder]
      field_simp
    simp only [h2, sum_sub_distrib, hx1, ← sum_div, hlin, zero_div, brillLindquist]
    ring
  have hpt : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (p + S • (ω : E3)) ^ 4
      ≤ ∑ i, α i / S * (16 + 32 * v i ω + (24 + 8 * w + w ^ 2) * v i ω ^ 2) := by
    intro ω
    have h2 : 1 ≤ brillLindquist α c (p + S • (ω : E3)) := by
      rw [brillLindquist, le_add_iff_nonneg_right]
      exact sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _)
    rw [hψ ω] at h2 ⊢
    exact two_add_sum_pow_four_le hx hx1 (fun i => (hb i).1 ω) (by linarith)
  have hK : 0 ≤ 24 + 8 * w + w ^ 2 := by nlinarith [sq_nonneg (w + 4)]
  have hone : ∀ i, ∫ ω, (16 + 32 * v i ω + (24 + 8 * w + w ^ 2) * v i ω ^ 2)
      ∂(volume : Measure E3).toSphere ≤ 4 * π * (16 * centredConstant η) := by
    intro i
    have c1 : Continuous (v i) := (hb i).2.1
    have i0 := sphere_integrable (g := fun _ => (16 : ℝ)) continuous_const
    have i1 := sphere_integrable (g := fun ω => 32 * v i ω) (by fun_prop)
    have i2 := sphere_integrable (g := fun ω => (24 + 8 * w + w ^ 2) * v i ω ^ 2) (by fun_prop)
    have i3 := sphere_integrable (g := fun ω => 16 + 32 * v i ω) (by fun_prop)
    have h16 := sphere_integral_pow_inner (u := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (by simp) 0
    simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul] at h16
    have h17 : ∫ _ : sphere (0 : E3) 1, (16 : ℝ) ∂(volume : Measure E3).toSphere
        = 16 * (4 * π) := by
      rw [show (fun _ : sphere (0 : E3) 1 => (16 : ℝ)) = fun _ => 16 * 1 by simp,
        integral_const_mul, h16]
      ring
    rw [integral_add i3 i2, integral_add i0 i1, integral_const_mul, integral_const_mul, h17,
      (hb i).2.2.1]
    have h3 := mul_le_mul_of_nonneg_left (hb i).2.2.2 hK
    refine (add_le_add_right h3 _).trans_eq ?_
    rw [centredConstant]
    ring
  have hi : ∀ i, Integrable (fun ω => α i / S *
      (16 + 32 * v i ω + (24 + 8 * w + w ^ 2) * v i ω ^ 2)) (volume : Measure E3).toSphere :=
    fun i => by
      have c1 : Continuous (v i) := (hb i).2.1
      exact sphere_integrable (by fun_prop)
  have hmain : ∫ ω : sphere (0 : E3) 1, brillLindquist α c (p + S • (ω : E3)) ^ 4
      ∂(volume : Measure E3).toSphere ≤ 4 * π * (16 * centredConstant η) := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
      (integrable_finsetSum _ fun i _ => hi i) (Eventually.of_forall hpt)).trans ?_
    rw [integral_finsetSum _ fun i _ => hi i]
    simp only [integral_const_mul]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hone i) (hx i)).trans_eq ?_
    rw [← sum_mul, hx1, one_mul]
  have h9 : conformalSphereArea (brillLindquist α c) p S
      = S ^ 2 * ∫ ω : sphere (0 : E3) 1, brillLindquist α c (p + S • (ω : E3)) ^ 4
        ∂(volume : Measure E3).toSphere := by
    simp only [conformalSphereArea, integral_const_mul]
  rw [h9]
  refine (mul_le_mul_of_nonneg_left hmain (sq_nonneg S)).trans_eq ?_
  ring

/-- **Close black holes, sphere about the centre of mass `p`.** If every puncture is within
`η S = η M / 2` of `p`, then `√(A / 16π) ≤ √(centredConstant η) M`, and the constant is
`1 + O(η⁴)`. Any number of punctures, any positive masses. Weaker than Bray's theorem. -/
theorem brillLindquist_penrose_centred [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {p : E3} (hp : ∑ i, α i • (c i - p) = 0) {η : ℝ} (h1 : η < 1)
    (hδ : ∀ i, dist p (c i) ≤ η * ∑ k, α k) {A M : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(centredConstant η) * M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  have hη : 0 ≤ η :=
    nonneg_of_mul_nonneg_left (dist_nonneg.trans (hδ (Classical.arbitrary ι))) hS
  have hq : 0 < 1 - η ^ 2 := by nlinarith
  have hq1 : 0 < 1 - η := by linarith
  have hC : 0 ≤ centredConstant η := by unfold centredConstant; positivity
  rw [hM']
  refine penroseMass_le_of_area hS.le (sqrt_nonneg _) ?_
  rw [sq_sqrt hC]
  exact (hA.le_sphere hS fun i => (hδ i).trans_lt (by nlinarith)).trans
    (conformalSphereArea_centred_le hα hp h1 hδ)

theorem sqrt_centredConstant_half_le : √(centredConstant (1 / 2)) ≤ 1.0147 := by
  rw [sqrt_le_left (by norm_num)]
  norm_num [centredConstant]

/-- **All mutual distances at most `S / 2 = M / 4`:** the constant is at most `1.0147`. -/
theorem brillLindquist_penrose_diameter [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) (hd : ∀ i j, dist (c i) (c j) ≤ 1 / 2 * ∑ k, α k) {A M : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ 1.0147 * M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  set p : E3 := S⁻¹ • ∑ i, α i • c i with hpdef
  have hSp : S • p = ∑ i, α i • c i := by rw [hpdef, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  have hp : ∑ i, α i • (c i - p) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul]
    rw [← hSdef, hSp, sub_self]
  have hδ : ∀ i, dist p (c i) ≤ 1 / 2 * S := by
    intro i
    have h2 : S • (p - c i) = ∑ j, α j • (c j - c i) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul]
      rw [← hSdef, hSp]
    have h3 : S * dist p (c i) ≤ S * (1 / 2 * S) := by
      calc S * dist p (c i) = ‖S • (p - c i)‖ := by
            rw [norm_smul, norm_of_nonneg hS.le, dist_eq_norm]
        _ ≤ ∑ j, ‖α j • (c j - c i)‖ := by rw [h2]; exact norm_sum_le _ _
        _ ≤ ∑ j, α j * (1 / 2 * S) := sum_le_sum fun j _ => by
            rw [norm_smul, norm_of_nonneg (hα j).le, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hd j i) (hα j).le
        _ = S * (1 / 2 * S) := by rw [← sum_mul]
    exact le_of_mul_le_mul_left h3 hS
  refine (brillLindquist_penrose_centred hα hp (by norm_num) hδ hA hM).trans ?_
  exact mul_le_mul_of_nonneg_right sqrt_centredConstant_half_le (by rw [hM']; positivity)

/-! ### The same with no hypothesis about an area -/

theorem capacity_penrose_centred [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} (hp : ∑ i, α i • (c i - p) = 0) {η : ℝ} (h1 : η < 1)
    (hδ : ∀ i, dist p (c i) ≤ η * ∑ k, α k) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ √(centredConstant η) * (2 * ∑ i, α i) :=
  brillLindquist_penrose_centred hα hp h1 hδ (isCoareaFloor_capacity _ c)
    (brillLindquist_mass α c)

/-- For the least enclosing area. -/
theorem Area.area_penrose_centred [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} (hp : ∑ i, α i • (c i - p) = 0) {η : ℝ} (h1 : η < 1)
    (hδ : ∀ i, dist p (c i) ≤ η * ∑ k, α k) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ √(centredConstant η) * (2 * ∑ i, α i) :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_centred hα hp h1 hδ)

/-- For the least enclosing area, all mutual distances at most `M / 4`. -/
theorem Area.area_penrose_diameter [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hd : ∀ i j, dist (c i) (c j) ≤ 1 / 2 * ∑ k, α k) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ 1.0147 * (2 * ∑ i, α i) :=
  (Area.penroseMass_area_le_capacity hα).trans (brillLindquist_penrose_diameter hα hd
    (isCoareaFloor_capacity _ c) (brillLindquist_mass α c))

end Penrose

end
