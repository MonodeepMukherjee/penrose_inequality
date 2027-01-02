/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.SecondVariation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The expansion behind the second variation

Take `ψ = 1 + S/r + t ε Y (S/r)^(l+1)` and the surface `r = S e^w`, `w = t η Y`. Its area is
`S² ∫ ψ⁴ e^(2w) √(1 + |∇w|²)` over the unit sphere. We differentiate this twice at `t = 0`, first
pointwise, then under the integral, and find the quadratic form `throatVariation`.

The sphere enters only through a probability space, a bounded function `Y` and a bounded function
`D`, which stands for `|∇Y|`, with `∫ Y = 0`, `∫ Y² = 1` and `∫ D² = l (l + 1)`. That spherical
harmonics have these properties, and that the integral is the area of the surface, is not
formalized.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics

namespace Penrose

/-! ### The pointwise expansion -/

/-- The conformal factor on the surface, with `a = η y`, `b = ε y`, `c = l + 1`. -/
noncomputable def throatPsi (c a b t : ℝ) : ℝ :=
  1 + Real.exp (-(t * a)) + t * b * Real.exp (-(c * (t * a)))

/-- The derivative of `throatPsi` in `t`. -/
noncomputable def throatPsi₁ (c a b t : ℝ) : ℝ :=
  -a * Real.exp (-(t * a)) + (b - t * b * (c * a)) * Real.exp (-(c * (t * a)))

/-- The second derivative of `throatPsi` in `t`. -/
noncomputable def throatPsi₂ (c a b t : ℝ) : ℝ :=
  a ^ 2 * Real.exp (-(t * a))
    + (t * b * (c * a) ^ 2 - 2 * b * (c * a)) * Real.exp (-(c * (t * a)))

/-- The slope factor `√(1 + |∇w|²)`, with `k = η |∇Y|`. -/
noncomputable def throatSlope (k t : ℝ) : ℝ := √(1 + (t * k) ^ 2)

/-- The area density `ψ⁴ e^(2w) √(1 + |∇w|²)`. -/
noncomputable def throatDensity (c a b k t : ℝ) : ℝ :=
  throatPsi c a b t ^ 4 * Real.exp (2 * (t * a)) * throatSlope k t

/-- The derivative of `throatDensity` in `t`. -/
noncomputable def throatDensity₁ (c a b k t : ℝ) : ℝ :=
  (4 * throatPsi c a b t ^ 3 * throatPsi₁ c a b t + 2 * a * throatPsi c a b t ^ 4)
      * Real.exp (2 * (t * a)) * throatSlope k t
    + throatPsi c a b t ^ 4 * Real.exp (2 * (t * a)) * (t * k ^ 2 / throatSlope k t)

/-- The second derivative of `throatDensity` in `t`. -/
noncomputable def throatDensity₂ (c a b k t : ℝ) : ℝ :=
  (12 * throatPsi c a b t ^ 2 * throatPsi₁ c a b t ^ 2
        + 4 * throatPsi c a b t ^ 3 * throatPsi₂ c a b t
        + 16 * a * throatPsi c a b t ^ 3 * throatPsi₁ c a b t + 4 * a ^ 2 * throatPsi c a b t ^ 4)
      * Real.exp (2 * (t * a)) * throatSlope k t
    + 2 * (4 * throatPsi c a b t ^ 3 * throatPsi₁ c a b t + 2 * a * throatPsi c a b t ^ 4)
      * Real.exp (2 * (t * a)) * (t * k ^ 2 / throatSlope k t)
    + throatPsi c a b t ^ 4 * Real.exp (2 * (t * a)) * (k ^ 2 / throatSlope k t ^ 3)

/-- With `r = S e^w`, `w = t η y`, the density is the area element `ψ⁴ r² √(1 + |∇w|²)` divided
by `S²`, where `ψ = 1 + S/r + t ε y (S/r)^(l+1)`. -/
theorem throatDensity_eq_areaElement {S : ℝ} (hS : 0 < S) (l η ε y d t : ℝ) :
    (1 + S / (S * Real.exp (t * η * y))
        + t * ε * y * (S / (S * Real.exp (t * η * y))) ^ (l + 1)) ^ 4
        * (S * Real.exp (t * η * y)) ^ 2 * √(1 + (t * η * d) ^ 2)
      = S ^ 2 * throatDensity (l + 1) (η * y) (ε * y) (η * d) t := by
  have h1 : S / (S * Real.exp (t * η * y)) = Real.exp (-(t * (η * y))) := by
    rw [Real.exp_neg, ← mul_assoc]
    field_simp
  have h2 : Real.exp (-(t * (η * y))) ^ (l + 1) = Real.exp (-((l + 1) * (t * (η * y)))) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h3 : Real.exp (2 * (t * (η * y))) = Real.exp (t * η * y) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, h2, throatDensity, throatPsi, throatSlope, h3, ← mul_assoc t η d, ← mul_assoc t ε y]
  ring

theorem throatSlope_pos (k t : ℝ) : 0 < throatSlope k t :=
  Real.sqrt_pos.2 (by positivity)

theorem throatSlope_sq (k t : ℝ) : throatSlope k t ^ 2 = 1 + (t * k) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem hasDerivAt_exp_mul (m t : ℝ) :
    HasDerivAt (fun s => Real.exp (s * m)) (m * Real.exp (t * m)) t := by
  have h0 : HasDerivAt (fun s : ℝ => s * m) m t := by
    simpa using (hasDerivAt_id t).mul_const m
  exact (HasDerivAt.exp h0).congr_deriv (mul_comm _ _)

theorem hasDerivAt_throatPsi (c a b t : ℝ) :
    HasDerivAt (throatPsi c a b) (throatPsi₁ c a b t) t := by
  have h1 := hasDerivAt_exp_mul (-a) t
  have h2 := hasDerivAt_exp_mul (-(c * a)) t
  have h := (h1.const_add 1).add (((hasDerivAt_id t).mul_const b).mul h2)
  have e1 (s : ℝ) : s * -a = -(s * a) := by ring
  have e2 (s : ℝ) : s * -(c * a) = -(c * (s * a)) := by ring
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [throatPsi, e1, e2, id, Pi.add_apply, Pi.mul_apply]
  · simp only [throatPsi₁, e1, e2, id]
    ring

theorem hasDerivAt_throatPsi₁ (c a b t : ℝ) :
    HasDerivAt (throatPsi₁ c a b) (throatPsi₂ c a b t) t := by
  have h1 := hasDerivAt_exp_mul (-a) t
  have h2 := hasDerivAt_exp_mul (-(c * a)) t
  have h := (h1.const_mul (-a)).add
    ((((hasDerivAt_id t).mul_const (b * (c * a))).const_sub b).mul h2)
  have e1 (s : ℝ) : s * -a = -(s * a) := by ring
  have e2 (s : ℝ) : s * -(c * a) = -(c * (s * a)) := by ring
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [throatPsi₁, e1, e2, id, Pi.add_apply, Pi.mul_apply]
    ring
  · simp only [throatPsi₂, e1, e2, id]
    ring

theorem hasDerivAt_throatSlope (k t : ℝ) :
    HasDerivAt (throatSlope k) (t * k ^ 2 / throatSlope k t) t := by
  have h := ((((hasDerivAt_id t).mul_const k).pow 2).const_add 1).sqrt
    (by simp only [id, Pi.pow_apply]; positivity)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp [throatSlope]
  · have := (throatSlope_pos k t).ne'
    simp only [throatSlope, id, Pi.pow_apply] at this ⊢
    field_simp
    push_cast
    ring

theorem hasDerivAt_throatSlope₁ (k t : ℝ) :
    HasDerivAt (fun s => s * k ^ 2 / throatSlope k s) (k ^ 2 / throatSlope k t ^ 3) t := by
  have hp := (throatSlope_pos k t).ne'
  have h0 : HasDerivAt (fun s : ℝ => s * k ^ 2) (k ^ 2) t := by
    simpa using (hasDerivAt_id t).mul_const (k ^ 2)
  have h := HasDerivAt.div h0 (hasDerivAt_throatSlope k t) hp
  refine h.congr_deriv ?_
  have hs := throatSlope_sq k t
  field_simp
  rw [hs]
  ring

private theorem hasDerivAt_weight (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (2 * (s * a))) (2 * a * Real.exp (2 * (t * a))) t := by
  have h := hasDerivAt_exp_mul (2 * a) t
  have e (s : ℝ) : 2 * (s * a) = s * (2 * a) := by ring
  simpa only [e] using h

theorem hasDerivAt_throatDensity (c a b k t : ℝ) :
    HasDerivAt (throatDensity c a b k) (throatDensity₁ c a b k t) t := by
  have h := (((hasDerivAt_throatPsi c a b t).pow 4).mul (hasDerivAt_weight a t)).mul
    (hasDerivAt_throatSlope k t)
  refine h.congr_deriv ?_
  simp only [throatDensity₁, Pi.mul_apply, Pi.pow_apply]
  push_cast
  ring

theorem hasDerivAt_throatDensity₁ (c a b k t : ℝ) :
    HasDerivAt (throatDensity₁ c a b k) (throatDensity₂ c a b k t) t := by
  have hP := hasDerivAt_throatPsi c a b t
  have hW := hasDerivAt_weight a t
  have h1 := ((((hP.pow 3).const_mul 4).mul (hasDerivAt_throatPsi₁ c a b t)).add
    ((hP.pow 4).const_mul (2 * a))).mul hW |>.mul (hasDerivAt_throatSlope k t)
  have h2 := ((hP.pow 4).mul hW).mul (hasDerivAt_throatSlope₁ k t)
  refine (h1.add h2).congr_deriv ?_
  simp only [throatDensity₂, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  push_cast
  ring

/-- Zeroth order: `ψ⁴ = 16` on the throat. -/
theorem throatDensity_zero (c a b k : ℝ) : throatDensity c a b k 0 = 16 := by
  norm_num [throatDensity, throatPsi, throatSlope]

/-- First order: only the perturbation `b = ε y` contributes. -/
theorem throatDensity₁_zero (c a b k : ℝ) : throatDensity₁ c a b k 0 = 32 * b := by
  norm_num [throatDensity₁, throatPsi, throatPsi₁, throatSlope]
  ring

/-- Second order. Half of this is the coefficient of `t²`. -/
theorem throatDensity₂_zero (c a b k : ℝ) :
    throatDensity₂ c a b k 0
      = 2 * (8 * a ^ 2 - 16 * (2 * c - 1) * (a * b) + 24 * b ^ 2 + 8 * k ^ 2) := by
  norm_num [throatDensity₂, throatPsi, throatPsi₁, throatPsi₂, throatSlope]
  ring

/-! ### Differentiating under the integral -/

/-- If `F` and its derivative are jointly continuous, one may differentiate `∫ F t (φ ω)` under
the integral, for bounded measurable `φ` and a finite measure. -/
theorem hasDerivAt_integral_comp_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F F' : ℝ → ℝ × ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hF' : Continuous fun p : ℝ × ℝ × ℝ => F' p.1 p.2)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (F' t x) t) {φ : Ω → ℝ × ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ ω, ‖φ ω‖ ≤ B) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω, F s (φ ω) ∂μ) (∫ ω, F' t (φ ω) ∂μ) t := by
  have hm (G : ℝ → ℝ × ℝ → ℝ) (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2) (s : ℝ) :
      AEStronglyMeasurable (fun ω => G s (φ ω)) μ :=
    ((hG.comp (Continuous.prodMk_right s)).measurable.comp hφ).aestronglyMeasurable
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ Metric.closedBall (0 : ℝ × ℝ) B) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hφB (ω : Ω) : φ ω ∈ Metric.closedBall (0 : ℝ × ℝ) B := mem_closedBall_zero_iff.2 (hB ω)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  have hi : Integrable (fun ω => F t (φ ω)) μ :=
    Integrable.of_bound (hm F hF t) C (Eventually.of_forall fun ω =>
      hC (t, φ ω) ⟨Metric.mem_closedBall_self zero_le_one, hφB ω⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C')
    (Metric.closedBall_mem_nhds t one_pos) (Eventually.of_forall (hm F hF)) hi (hm F' hF' t)
    (Eventually.of_forall fun ω s hs => hC' (s, φ ω) ⟨hs, hφB ω⟩) (integrable_const _)
    (Eventually.of_forall fun ω s _ => hd s (φ ω))).2

/-- Second-order Taylor formula with little-o remainder, from a derivative near `0` which is
itself differentiable at `0`. -/
theorem isLittleO_taylor_two {f f' : ℝ → ℝ} {q : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h0 : f' 0 = 0) (hf' : HasDerivAt f' (2 * q) 0) :
    (fun t => f t - f 0 - q * t ^ 2) =o[𝓝 0] fun t => t ^ 2 := by
  rw [isLittleO_iff]
  intro c hc
  have h := (hasDerivAt_iff_isLittleO_nhds_zero.1 hf').def hc
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun t ht => ?_⟩
  have hg (s : ℝ) : HasDerivAt (fun s => f s - q * s ^ 2) (f' s - 2 * q * s) s := by
    refine ((hf s).sub (((hasDerivAt_id s).pow 2).const_mul q)).congr_deriv ?_
    simp
    ring
  have hbd : ∀ s ∈ Metric.closedBall (0 : ℝ) |t|, ‖f' s - 2 * q * s‖ ≤ c * |t| := by
    intro s hs
    have hs' : |s| ≤ |t| := by simpa using hs
    have hsδ : s ∈ Metric.ball (0 : ℝ) δ := by
      have : |t| < δ := by simpa using ht
      simpa using hs'.trans_lt this
    have h1 := hb s hsδ
    simp only [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs, mul_comm (2 * q) s]
    exact h1.trans (mul_le_mul_of_nonneg_left hs' hc.le)
  have hmv := (convex_closedBall (0 : ℝ) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg s).hasDerivWithinAt) hbd (Metric.mem_closedBall_self (abs_nonneg t))
    (show t ∈ Metric.closedBall (0 : ℝ) |t| by simp)
  have e1 : f t - q * t ^ 2 - (f 0 - q * 0 ^ 2) = f t - f 0 - q * t ^ 2 := by ring
  have e2 : c * |t| * ‖t - 0‖ = c * ‖t ^ 2‖ := by
    rw [sub_zero, norm_pow, Real.norm_eq_abs]
    ring
  rw [e1, e2] at hmv
  exact hmv

/-! ### The averaged expansion -/

/-- What is used of a spherical harmonic `Y` of degree `l` and of `D = |∇Y|` on the unit sphere
with its normalized area: bounded, mean zero, mean square one, and mean of `|∇Y|²` equal to
`l (l + 1)`. -/
structure HarmonicMoments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : ℝ)
    (Y D : Ω → ℝ) : Prop where
  measurable_Y : Measurable Y
  measurable_D : Measurable D
  bounded : ∃ B, ∀ ω, |Y ω| ≤ B ∧ |D ω| ≤ B
  integral_Y : ∫ ω, Y ω ∂μ = 0
  integral_Y_sq : ∫ ω, Y ω ^ 2 ∂μ = 1
  integral_D_sq : ∫ ω, D ω ^ 2 ∂μ = l * (l + 1)

section Average

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l η ε : ℝ) (Y D : Ω → ℝ)

/-- The area of the surface `r = S e^(tηY)` in units of `4π S²`, for the conformal factor
`1 + S/r + t ε Y (S/r)^(l+1)`. -/
noncomputable def throatArea (t : ℝ) : ℝ :=
  ∫ ω, throatDensity (l + 1) (η * Y ω) (ε * Y ω) (η * D ω) t ∂μ

/-- The derivative of `throatArea`. -/
noncomputable def throatArea₁ (t : ℝ) : ℝ :=
  ∫ ω, throatDensity₁ (l + 1) (η * Y ω) (ε * Y ω) (η * D ω) t ∂μ

variable {μ l Y D} [IsProbabilityMeasure μ]

private theorem continuous_slope :
    Continuous fun p : ℝ × ℝ × ℝ => throatSlope (η * p.2.2) p.1 := by
  unfold throatSlope
  fun_prop

theorem HarmonicMoments.hasDerivAt_throatArea (h : HarmonicMoments μ l Y D) (t : ℝ) :
    HasDerivAt (throatArea μ l η ε Y D) (throatArea₁ μ l η ε Y D t) t := by
  obtain ⟨B, hB⟩ := h.bounded
  have hs := continuous_slope η
  have hs0 (p : ℝ × ℝ × ℝ) : throatSlope (η * p.2.2) p.1 ≠ 0 := (throatSlope_pos _ _).ne'
  refine hasDerivAt_integral_comp_bounded
    (F := fun t x => throatDensity (l + 1) (η * x.1) (ε * x.1) (η * x.2) t)
    (F' := fun t x => throatDensity₁ (l + 1) (η * x.1) (ε * x.1) (η * x.2) t) ?_ ?_
    (fun t x => hasDerivAt_throatDensity _ _ _ _ t) (φ := fun ω => (Y ω, D ω))
    (h.measurable_Y.prodMk h.measurable_D) (B := B) (fun ω => max_le (hB ω).1 (hB ω).2) t
  · unfold throatDensity throatPsi
    fun_prop
  · unfold throatDensity₁ throatPsi throatPsi₁
    fun_prop (disch := exact hs0 _)

theorem HarmonicMoments.hasDerivAt_throatArea₁_integral (h : HarmonicMoments μ l Y D) (t : ℝ) :
    HasDerivAt (throatArea₁ μ l η ε Y D)
      (∫ ω, throatDensity₂ (l + 1) (η * Y ω) (ε * Y ω) (η * D ω) t ∂μ) t := by
  obtain ⟨B, hB⟩ := h.bounded
  have hs := continuous_slope η
  have hs0 (p : ℝ × ℝ × ℝ) : throatSlope (η * p.2.2) p.1 ≠ 0 := (throatSlope_pos _ _).ne'
  have hs3 (p : ℝ × ℝ × ℝ) : throatSlope (η * p.2.2) p.1 ^ 3 ≠ 0 := pow_ne_zero 3 (hs0 p)
  refine hasDerivAt_integral_comp_bounded
    (F := fun t x => throatDensity₁ (l + 1) (η * x.1) (ε * x.1) (η * x.2) t)
    (F' := fun t x => throatDensity₂ (l + 1) (η * x.1) (ε * x.1) (η * x.2) t) ?_ ?_
    (fun t x => hasDerivAt_throatDensity₁ _ _ _ _ t) (φ := fun ω => (Y ω, D ω))
    (h.measurable_Y.prodMk h.measurable_D) (B := B) (fun ω => max_le (hB ω).1 (hB ω).2) t
  · unfold throatDensity₁ throatPsi throatPsi₁
    fun_prop (disch := exact hs0 _)
  · unfold throatDensity₂ throatPsi throatPsi₁ throatPsi₂
    fun_prop (disch := first | exact hs0 _ | exact hs3 _)

variable (μ l Y D) in
theorem throatArea_zero : throatArea μ l η ε Y D 0 = 16 := by
  simp [throatArea, throatDensity_zero]

omit [IsProbabilityMeasure μ] in
/-- There is no first-order change, because `Y` has mean zero. -/
theorem HarmonicMoments.throatArea₁_zero (h : HarmonicMoments μ l Y D) :
    throatArea₁ μ l η ε Y D 0 = 0 := by
  simp [throatArea₁, throatDensity₁_zero, integral_const_mul, h.integral_Y]

/-- The mean of the pointwise second derivative is twice `throatVariation`. -/
theorem HarmonicMoments.integral_throatDensity₂_zero (h : HarmonicMoments μ l Y D) :
    ∫ ω, throatDensity₂ (l + 1) (η * Y ω) (ε * Y ω) (η * D ω) 0 ∂μ
      = 2 * throatVariation l η ε := by
  obtain ⟨B, hB⟩ := h.bounded
  have hi {Z : Ω → ℝ} (hZ : Measurable Z) (hb : ∀ ω, |Z ω| ≤ B) :
      Integrable (fun ω => Z ω ^ 2) μ :=
    Integrable.of_bound (hZ.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun ω => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2)
  have e (ω : Ω) : throatDensity₂ (l + 1) (η * Y ω) (ε * Y ω) (η * D ω) 0
      = 2 * (8 * η ^ 2 - 16 * (2 * l + 1) * (η * ε) + 24 * ε ^ 2) * Y ω ^ 2
        + 16 * η ^ 2 * D ω ^ 2 := by
    rw [throatDensity₂_zero]
    ring
  simp_rw [e]
  rw [integral_add ((hi h.measurable_Y fun ω => (hB ω).1).const_mul _)
    ((hi h.measurable_D fun ω => (hB ω).2).const_mul _), integral_const_mul, integral_const_mul,
    h.integral_Y_sq, h.integral_D_sq, throatVariation]
  ring

/-- The second derivative of the area at `t = 0` is `2 q`, with `q = throatVariation l η ε`. -/
theorem HarmonicMoments.hasDerivAt_throatArea₁ (h : HarmonicMoments μ l Y D) :
    HasDerivAt (throatArea₁ μ l η ε Y D) (2 * throatVariation l η ε) 0 := by
  rw [← h.integral_throatDensity₂_zero]
  exact h.hasDerivAt_throatArea₁_integral η ε 0

/-- The same, with the iterated derivative. -/
theorem HarmonicMoments.deriv_deriv_throatArea (h : HarmonicMoments μ l Y D) :
    deriv (deriv (throatArea μ l η ε Y D)) 0 = 2 * throatVariation l η ε := by
  rw [funext fun t => (h.hasDerivAt_throatArea η ε t).deriv]
  exact (h.hasDerivAt_throatArea₁ η ε).deriv

/-- **The expansion of M6**: in units of `4π S²`, the area is `16 + q t² + o(t²)`. -/
theorem HarmonicMoments.throatArea_expansion (h : HarmonicMoments μ l Y D) :
    (fun t => throatArea μ l η ε Y D t - 16 - throatVariation l η ε * t ^ 2)
      =o[𝓝 0] fun t => t ^ 2 := by
  have := isLittleO_taylor_two (h.hasDerivAt_throatArea η ε) (h.throatArea₁_zero η ε)
    (h.hasDerivAt_throatArea₁ η ε)
  rwa [throatArea_zero] at this

/-- For `l > 1` the displaced surface has area below `16 · 4π S² = 16π M²`, where `M = 2S`, for
every small perturbation `t ε ≠ 0`. This is a true inequality, not only one to second order. -/
theorem HarmonicMoments.eventually_throatArea_lt (h : HarmonicMoments μ l Y D) (hl : 1 < l)
    (hε : ε ≠ 0) : ∀ᶠ t in 𝓝[≠] 0, throatArea μ l (optimalShift l ε) ε Y D t < 16 := by
  have hq := throatVariation_optimal_neg hl hε
  have hb := (h.throatArea_expansion (optimalShift l ε) ε).def
    (half_pos (neg_pos.2 hq))
  filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with t ht ht0
  have ht2 : 0 < t ^ 2 := by
    have : t ≠ 0 := ht0
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht2] at ht
  nlinarith [(abs_le.1 ht).2, mul_neg_of_neg_of_pos hq ht2]

end Average

end Penrose

end
