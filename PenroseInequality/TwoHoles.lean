/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Perimeter
public import PenroseInequality.TwoHolesCertificate
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Two equal black holes: the sharp inequality at every distance

* `two_holes_capacity`: `√(C / 16π) ≤ M` for two equal Brill–Lindquist holes at any distance,
  with `C = enclosingCapacity`.
* `two_holes_perimeter`: the same for the least enclosing perimeter.

At distance at least `M / √2` this is `capacity_penrose_closer`, with one sphere around each hole.
Closer than that, one ellipsoid around both has small enough area. With `S = M / 2`, `d` the
distance and `s = (d / 2S)²`, its half-axes are `S (1 + 3s/5)` and `S (1 - 2s/5)`. Its area is
pulled back to the unit sphere by a linear map, and bounded with `TwoHolesCertificate.lean`.

This is a special case of Bray's theorem. For close holes the least enclosing perimeter can be
smaller than the area of their common horizon, which is not bounded here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Cutting off along the image of a sphere under a linear map -/

section Linear

variable {L M : E3 →L[ℝ] E3}

/-- `M y / |y|` bounds the gradient of `x ↦ |M (x - m)|`, for symmetric `M`. -/
theorem norm_fderiv_norm_linear_le (hsymm : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫) (m x : E3)
    (hx : M (x - m) ≠ 0) :
    ‖fderiv ℝ (fun x => -‖M (x - m)‖) x‖ ≤ ‖M (‖M (x - m)‖⁻¹ • M (x - m))‖ := by
  have h1 : HasFDerivAt (fun x : E3 => M (x - m)) M x :=
    by
    have h0 : HasFDerivAt (fun x : E3 => x - m) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const m
    exact M.hasFDerivAt.comp x h0
  have h2 := h1.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have h3 : (fun x => -‖M (x - m)‖) = fun x => -√(‖M (x - m)‖ ^ 2) := by
    ext y
    rw [sqrt_sq (norm_nonneg _)]
  rw [h3, fderiv_fun_neg, h2.fderiv, norm_neg]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have h4 : ‖M (x - m)‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h5 : ⟪M (‖M (x - m)‖⁻¹ • M (x - m)), v⟫ = ‖M (x - m)‖⁻¹ * ⟪M (x - m), M v⟫ := by
    rw [hsymm, real_inner_smul_left]
  refine le_trans (le_of_eq ?_) (norm_inner_le_norm (𝕜 := ℝ) _ v)
  rw [h5]
  simp only [sqrt_sq (norm_nonneg (M (x - m))), _root_.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  congr 1
  push_cast
  field_simp

/-- A coarea floor is at most the area of the image of the unit sphere under `ω ↦ m + L ω`. -/
theorem IsCoareaFloor.le_linear {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : Measurable ψ) (hLM : ∀ v, L (M v) = v)
    (hsymm : ∀ u v, ⟪M u, v⟫ = ⟪u, M v⟫)
    (hdet : LinearMap.det (M : E3 →ₗ[ℝ] E3) ≠ 0) (m : E3) (hc : ∀ i, ‖M (c i - m)‖ < 1)
    (hcont : ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (m + L ω)) :
    A ≤ ∫ ω : sphere (0 : E3) 1, |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| * ‖M ω‖
      * ψ (m + L ω) ^ 4 ∂(volume : Measure E3).toSphere := by
  set J := |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹|
  have hJ : 0 ≤ J := abs_nonneg _
  set q : E3 → ℝ := fun y => J * ‖M (‖y‖⁻¹ • y)‖ with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => mul_nonneg hJ (norm_nonneg _)
  set φ : E3 → ℝ := fun y => ψ (m + L y) * √√(q y) with hφ
  have hφ4 : ∀ y, φ y ^ 4 = q y * ψ (m + L y) ^ 4 := fun y => by
    have h1 : √√(q y) ^ 4 = q y := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt (hq0 y)]
    rw [hφ, mul_pow, h1, mul_comm]
  have hφm : Measurable φ := by
    have h1 : Measurable fun y : E3 => ψ (m + L y) := hψ.comp (by fun_prop)
    have h2 : Measurable q := by fun_prop
    exact h1.mul h2.sqrt.sqrt
  have hφc : ∀ ω : sphere (0 : E3) 1, ContinuousAt φ (0 + (1 : ℝ) • (ω : E3)) := by
    intro ω
    rw [zero_add, one_smul]
    have h0 : ‖(ω : E3)‖ ≠ 0 := by rw [norm_eq_of_mem_sphere ω]; exact one_ne_zero
    have h1 : ContinuousAt (fun y : E3 => ψ (m + L y)) ω :=
      ContinuousAt.comp (f := fun y : E3 => m + L y) (hcont ω) (by fun_prop)
    have h2 : ContinuousAt q ω :=
      continuousAt_const.mul (M.continuous.continuousAt.comp
        ((continuous_norm.continuousAt.inv₀ h0).smul continuousAt_id)).norm
    exact h1.mul h2.sqrt.sqrt
  have hint : Integrable (fun ω : sphere (0 : E3) 1 => (1 : ℝ) ^ 2 *
      φ (0 + (1 : ℝ) • (ω : E3)) ^ 4) (volume : Measure E3).toSphere := by
    have h : Continuous fun ω : sphere (0 : E3) 1 => φ (0 + (1 : ℝ) • (ω : E3)) :=
      continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
        (f := fun ω : sphere (0 : E3) 1 => 0 + (1 : ℝ) • (ω : E3)) (hφc ω) (by fun_prop)
    exact (continuous_const.mul (h.pow 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have harea : conformalSphereArea φ 0 1
      = ∫ ω : sphere (0 : E3) 1, J * ‖M ω‖ * ψ (m + L ω) ^ 4 ∂(volume : Measure E3).toSphere := by
    rw [conformalSphereArea]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [zero_add, one_smul, one_pow, one_mul, hφ4, hq, norm_eq_of_mem_sphere ω, inv_one]
  rw [← harea]
  suffices H : ∀ δ : ℝ, 0 < δ → A ≤ conformalSphereArea φ 0 1 + 4 * π * δ by
    have hlim : Tendsto (fun δ : ℝ => conformalSphereArea φ 0 1 + 4 * π * δ) (𝓝[>] 0)
        (𝓝 (conformalSphereArea φ 0 1)) := by
      have hc : Continuous fun δ : ℝ => conformalSphereArea φ 0 1 + 4 * π * δ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)
  intro δ hδ
  obtain ⟨η, hη, hclose⟩ := Metric.eventually_nhds_iff.1 (exists_shell_close hδ hφc)
  set ε := η / 2
  have hε : 0 < ε := by positivity
  have hcl : ∀ ω : sphere (0 : E3) 1, ∀ s ∈ Icc (1 : ℝ) (1 + ε),
      s ^ 2 * φ (0 + s • (ω : E3)) ^ 4 ≤ 1 ^ 2 * φ (0 + (1 : ℝ) • (ω : E3)) ^ 4 + δ :=
    fun ω s hs => by
      refine (hclose ?_ ω).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      have : ε < η := half_lt_self hη
      linarith [hs.2]
  have hshell := lintegral_shell_le hφm 0 one_pos hε.le hδ.le hint hcl
  set F : E3 → ℝ := fun x => -‖M (x - m)‖ with hF
  have hFlip : LipschitzWith ‖M‖₊ F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, hF, neg_sub_neg, abs_sub_comm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub, sub_sub_sub_cancel_right, dist_eq_norm]
    exact M.le_opNorm _
  have hFc := hFlip.continuous
  set f := bandCut F (-(1 + ε)) ε with hf
  have hlip : ∃ K, LipschitzWith K f := ⟨_, bandCut_lipschitz hFlip _ hε⟩
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall m (‖L‖ * (1 + ε))) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    have h1 : ‖x - m‖ ≤ ‖L‖ * ‖M (x - m)‖ := by
      conv_lhs => rw [← hLM (x - m)]
      exact L.le_opNorm _
    have h2 : 1 + ε < ‖M (x - m)‖ := by
      by_contra! h
      exact absurd (h1.trans (mul_le_mul_of_nonneg_left h (norm_nonneg L))) (not_le.2 hx)
    have h3 : (F x - -(1 + ε)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [hF]; linarith) hε.le
    exact max_eq_left ((min_le_right _ _).trans h3)
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := by
    intro i
    have h1 : -1 < F (c i) := by simp only [hF]; linarith [hc i]
    filter_upwards [hFc.continuousAt.eventually_const_lt h1] with x hx
    have h3 : 1 ≤ (F x - -(1 + ε)) / ε := (one_le_div hε).2 (by linarith)
    rw [hf, bandCut, min_eq_left h3, max_eq_right zero_le_one]
  set H : E3 → ℝ≥0∞ := (shell 0 1 ε).indicator
    fun y => ENNReal.ofReal (ψ (m + L y) ^ 4 * ‖M (‖y‖⁻¹ • y)‖ / ε) with hH
  have hHm : Measurable H := by
    have h1 : Measurable fun y : E3 => ψ (m + L y) := hψ.comp (by fun_prop)
    have h2 : Measurable fun y : E3 => ‖M (‖y‖⁻¹ • y)‖ := by fun_prop
    exact (((h1.pow_const 4).mul h2).div_const ε).ennreal_ofReal.indicator
      (measurableSet_shell _ _ _)
  have hpt : ∀ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≤ H (M (x - m)) := by
    intro x
    have h4 : 0 ≤ ψ x ^ 4 := by positivity
    have h1 := norm_fderiv_bandCut_le hFc (-(1 + ε)) hε x
    by_cases hx : x ∈ {x | F x ∈ Ioc (-(1 + ε)) (-(1 + ε) + ε)}
    · have hx1 : 1 ≤ ‖M (x - m)‖ ∧ ‖M (x - m)‖ ≤ 1 + ε := by
        have h5 : -(1 + ε) < F x := hx.1
        have h6 : F x ≤ -(1 + ε) + ε := hx.2
        simp only [hF] at h5 h6
        constructor <;> linarith
      have hmem : M (x - m) ∈ shell 0 1 ε := by
        change ‖M (x - m) - 0‖ ∈ Icc 1 (1 + ε)
        rw [sub_zero]
        exact hx1
      have hne : M (x - m) ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      rw [indicator_of_mem hx] at h1
      rw [hH, indicator_of_mem hmem, hLM, add_sub_cancel]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) h4
      gcongr
      exact norm_fderiv_norm_linear_le hsymm m x hne
    · rw [indicator_of_notMem hx] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hchange : ∫⁻ x, H (M (x - m)) = ENNReal.ofReal J * ∫⁻ y, H y := by
    rw [lintegral_sub_right_eq_self (fun x => H (M x)) m]
    have h1 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E3) hdet
    have h2 := lintegral_map (μ := (volume : Measure E3)) hHm M.continuous.measurable
    rw [← h2]
    change ∫⁻ y, H y ∂(Measure.map (M : E3 →ₗ[ℝ] E3) volume) = _
    rw [h1, lintegral_smul_measure, smul_eq_mul]
  have hJH : ENNReal.ofReal J * ∫⁻ y, H y
      = ENNReal.ofReal (1 / ε) * ∫⁻ y in shell 0 1 ε, ENNReal.ofReal (φ y ^ 4) := by
    rw [hH, lintegral_indicator (measurableSet_shell _ _ _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_mul (by positivity), hφ4]
    congr 1
    simp only [hq]
    ring
  have h := (hA f hlip hsupp hone).trans ((lintegral_mono hpt).trans
    ((hchange.trans hJH).le.trans (mul_le_mul_right hshell _)))
  have hpos : 0 ≤ conformalSphereArea φ 0 1 + 4 * π * δ := by
    have := conformalSphereArea_nonneg φ 0 1
    positivity
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, one_div_mul_cancel hε.ne', one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 h

end Linear

/-! ### Reading the certificate -/

namespace TwoHoles

open PolyCheck PolyCheck.PolyExpr

theorem dist_cert {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 5 / 7) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ distBound (a ^ 2) (a * t) ∧
      1 ≤ distBound (a ^ 2) (a * t) ^ 2 * distSq (a ^ 2) (a * t) := by
  have hX0 : 0 ≤ 7 / 5 * a := by positivity
  have hX1 : 7 / 5 * a ≤ 1 := by linarith
  have hY0 : 0 ≤ (t + 1) / 2 := by linarith [ht.1]
  have hY1 : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
  have hb : boundExpr.val (7 / 5 * a) ((t + 1) / 2)
      = 1000 * 49 ^ 5 * distBound (a ^ 2) (a * t) := by
    simp only [boundExpr, evenExpr, oddExpr, term, sA, yA, PolyExpr.sum, PolyExpr.val, val_pow,
      distBound, evenPart, oddPart]
    push_cast
    ring
  have hd : (distExpr sA yA).val (7 / 5 * a) ((t + 1) / 2)
      = 25 * 49 ^ 2 * distSq (a ^ 2) (a * t) := by
    simp only [distExpr, term, sA, yA, PolyExpr.sum, PolyExpr.val, val_pow, distSq]
    push_cast
    ring
  have h1 := PolyExpr.nonneg_of_check check_bound hX0 hX1 hY0 hY1
  have h2 := PolyExpr.nonneg_of_check check_dist hX0 hX1 hY0 hY1
  rw [hb] at h1
  simp only [distCert, PolyExpr.val, val_pow, hb, hd] at h2
  push_cast at h2
  exact ⟨by linarith, by linarith⟩

/-- `1 / r ≤ distBound`. -/
theorem inv_sqrt_distSq_le {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 5 / 7) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < distSq (a ^ 2) (a * t) ∧ 1 / √(distSq (a ^ 2) (a * t)) ≤ distBound (a ^ 2) (a * t) := by
  obtain ⟨h1, h2⟩ := dist_cert ha0 ha1 ht
  have h3 : 0 < distSq (a ^ 2) (a * t) := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (distBound (a ^ 2) (a * t))) h
    linarith
  refine ⟨h3, (div_le_iff₀ (sqrt_pos.2 h3)).2 ?_⟩
  refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
  rwa [one_pow, mul_pow, sq_sqrt h3.le]

/-- The area factor is at most `stretchBound`. -/
theorem stretch_le {s τ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 25 / 49) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ stretchBound s (s * τ) ∧ (1 - 2 / 5 * s) ^ 2 * ((1 + 3 / 5 * s) ^ 2
      - (2 + s / 5) * (s * τ)) ≤ stretchBound s (s * τ) ^ 2 := by
  have hX0 : 0 ≤ 49 / 25 * s := by positivity
  have hX1 : 49 / 25 * s ≤ 1 := by linarith
  have hb : (stretchExpr sB zB).val (49 / 25 * s) τ = 1000 * 49 ^ 3 * stretchBound s (s * τ) := by
    simp only [stretchExpr, term, sB, zB, PolyExpr.sum, PolyExpr.val, val_pow, stretchBound]
    push_cast
    ring
  have h2 := PolyExpr.nonneg_of_check check_stretch hX0 hX1 h0 h1
  have h3 := PolyExpr.nonneg_of_check check_stretchCert hX0 hX1 h0 h1
  rw [hb] at h2
  simp only [stretchCert, PolyExpr.val, val_pow, hb] at h3
  simp only [sB, zB, PolyExpr.val] at h3
  push_cast at h3
  refine ⟨by linarith, ?_⟩
  ring_nf at h3 ⊢
  linarith

/-- The mean over the sphere of a polynomial in `⟪e, ω⟫²`. -/
theorem integral_eval2 {L : ℤ} {e : E3} (he : ‖e‖ = 1) (v : ℝ) (P : List (List ℤ)) (k : ℕ)
    (h : dvdFrom L k P = true) :
    (L : ℝ) * ∫ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * k) * eval2 P (⟪e, (ω : E3)⟫ ^ 2) v
      ∂(volume : Measure E3).toSphere = 4 * π * eval1 (meanFrom L k P) v := by
  induction P generalizing k with
  | nil => simp [eval2, meanFrom, eval1]
  | cons p P ih =>
    simp only [dvdFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcont : ∀ (Q : List (List ℤ)) (j : ℕ), Continuous fun ω : sphere (0 : E3) 1 =>
        ⟪e, (ω : E3)⟫ ^ (2 * j) * eval2 Q (⟪e, (ω : E3)⟫ ^ 2) v := by
      intro Q j
      refine Continuous.mul (by fun_prop) ?_
      induction Q with
      | nil => exact continuous_const
      | cons q Q ih => exact continuous_const.add (Continuous.mul (by fun_prop) ih)
    have hi : ∀ g : sphere (0 : E3) 1 → ℝ, Continuous g →
        Integrable g (volume : Measure E3).toSphere := fun g hg =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * k) *
        eval2 (p :: P) (⟪e, (ω : E3)⟫ ^ 2) v = eval1 p v * ⟪e, (ω : E3)⟫ ^ (2 * k)
        + ⟪e, (ω : E3)⟫ ^ (2 * (k + 1)) * eval2 P (⟪e, (ω : E3)⟫ ^ 2) v := fun ω => by
      rw [eval2]
      ring
    simp_rw [hsplit]
    rw [integral_add (hi _ (by fun_prop)) (hi _ (hcont P (k + 1))), integral_const_mul,
      sphere_even_moment he, mul_add, ih (k + 1) h.2, meanFrom, eval1_add, eval1_smul]
    have h3 : ((L / (2 * k + 1) : ℤ) : ℝ) * (2 * k + 1) = L := by exact_mod_cast h.1
    have h4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [← h3]
    field_simp

/-- The mean of `stretchBound (1 + evenPart)⁴` over the sphere is at most `16`. -/
theorem integral_mean_le {e : E3} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 25 / 49) :
    ∫ ω : sphere (0 : E3) 1, stretchBound s (s * ⟪e, (ω : E3)⟫ ^ 2)
      * (1 + evenPart s (s * ⟪e, (ω : E3)⟫ ^ 2)) ^ 4 ∂(volume : Measure E3).toSphere
      ≤ 64 * π := by
  have hX0 : 0 ≤ 49 / 25 * s := by positivity
  have hX1 : 49 / 25 * s ≤ 1 := by linarith
  set N : ℝ := 1000 * 49 ^ 3 * (1000 * 49 ^ 5) ^ 4 with hN
  have hN0 : 0 < N := by positivity
  have hval : ∀ τ, eval2 meanExpr.coeffs τ (49 / 25 * s)
      = N * (stretchBound s (s * τ) * (1 + evenPart s (s * τ)) ^ 4) := fun τ => by
    have h1 : (stretchExpr (mul (c 25) y) (mul (c 25) (mul x y))).val τ (49 / 25 * s)
        = 1000 * 49 ^ 3 * stretchBound s (s * τ) := by
      simp only [stretchExpr, term, PolyExpr.sum, PolyExpr.val, val_pow, stretchBound]
      push_cast
      ring
    have h2 : (evenExpr (mul (c 25) y) (mul (c 25) (mul x y))).val τ (49 / 25 * s)
        = 1000 * 49 ^ 5 * evenPart s (s * τ) := by
      simp only [evenExpr, term, PolyExpr.sum, PolyExpr.val, val_pow, evenPart]
      push_cast
      ring
    rw [eval2_coeffs, meanExpr, PolyExpr.val, val_pow, PolyExpr.val, h1, h2, hN, PolyExpr.val]
    push_cast
    ring
  have hL : (0 : ℝ) < oddLcm := by
    have : (0 : ℤ) < oddLcm := by decide
    exact_mod_cast this
  have h1 := integral_eval2 he (49 / 25 * s) meanExpr.coeffs 0 check_dvd
  simp only [mul_zero, pow_zero, one_mul, hval] at h1
  rw [integral_const_mul] at h1
  have h2 := nonneg_of_checkAll check_mean hX0 hX1 le_rfl zero_le_one
  rw [eval2_outer, meanCert, eval1_add, eval1_smul] at h2
  simp only [eval1, mul_zero, add_zero] at h2
  have h3 : eval1 (meanFrom oddLcm 0 meanExpr.coeffs) (49 / 25 * s) ≤ 16 * N * oddLcm := by
    rw [hN]
    push_cast at h2
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * π)
  rw [← h1] at h4
  have h5 : (oddLcm * N : ℝ) * (∫ ω : sphere (0 : E3) 1, stretchBound s (s * ⟪e, (ω : E3)⟫ ^ 2)
      * (1 + evenPart s (s * ⟪e, (ω : E3)⟫ ^ 2)) ^ 4 ∂(volume : Measure E3).toSphere)
      ≤ (oddLcm * N) * (64 * π) := by
    linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

/-! ### The ellipsoid -/

/-- Multiplication by `p` across the unit vector `e` and by `p + q` along it. -/
noncomputable def axial (e : E3) (p q : ℝ) : E3 →L[ℝ] E3 :=
  p • ContinuousLinearMap.id ℝ E3 + (q • innerSL ℝ e).smulRight e

theorem axial_apply (e : E3) (p q : ℝ) (v : E3) : axial e p q v = p • v + (q * ⟪e, v⟫) • e := by
  simp [axial]

theorem axial_axial {e : E3} (he : ‖e‖ = 1) {p q p' q' : ℝ} (h1 : p * p' = 1)
    (h2 : (p + q) * (p' + q') = 1) (v : E3) : axial e p q (axial e p' q' v) = v := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  simp only [axial_apply, inner_add_right, real_inner_smul_right, hee, smul_add, smul_smul, h1,
    one_smul, add_assoc, ← add_smul]
  convert add_zero v using 2
  convert zero_smul ℝ e using 2
  linear_combination ⟪e, v⟫ * (h2 - h1)

theorem axial_symm (e : E3) (p q : ℝ) (u v : E3) :
    ⟪axial e p q u, v⟫ = ⟪u, axial e p q v⟫ := by
  simp only [axial_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e u]
  ring

theorem norm_axial_sq {e : E3} (he : ‖e‖ = 1) (p q : ℝ) (v : E3) :
    ‖axial e p q v‖ ^ 2 = p ^ 2 * ‖v‖ ^ 2 + (2 * p * q + q ^ 2) * ⟪e, v⟫ ^ 2 := by
  rw [axial_apply, norm_add_sq_real, norm_smul, norm_smul, he, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
    sq_abs, sq_abs]
  ring

theorem det_axial {e : E3} (he : ‖e‖ = 1) {p q : ℝ} (hp : p ≠ 0) :
    LinearMap.det (axial e p q : E3 →ₗ[ℝ] E3) = p ^ 2 * (p + q) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h : (axial e p q : E3 →ₗ[ℝ] E3)
      = p • LinearMap.transvection ((q / p) • (innerSL ℝ e : E3 →ₗ[ℝ] ℝ)) e := by
    ext1 v
    simp only [ContinuousLinearMap.coe_coe, axial_apply, LinearMap.smul_apply,
      LinearMap.transvection.apply, smul_add, smul_smul, innerSL_apply_apply, smul_eq_mul]
    congr 2
    field_simp
  rw [h, LinearMap.det_smul, LinearMap.transvection.det]
  simp [he]
  field_simp

end TwoHoles

open TwoHoles

/-- Close holes: a coarea floor of two equal holes at distance at most `(10/7) S` is at most
`64 π S²`, where `S = 2 α`. -/
theorem IsCoareaFloor.two_holes_le {α A : ℝ} (hα : 0 < α) {c : Fin 2 → E3}
    (hA : IsCoareaFloor (brillLindquist (fun _ => α) c) c A)
    (hd : dist (c 0) (c 1) ≤ 10 / 7 * (2 * α)) : A ≤ 64 * π * (2 * α) ^ 2 := by
  set S := 2 * α with hSdef
  have hS : 0 < S := by positivity
  obtain ⟨e, he, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ c 0 - c 1 = dist (c 0) (c 1) • e := by
    rcases eq_or_ne (c 0) (c 1) with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have h1 : ‖c 0 - c 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      refine ⟨‖c 0 - c 1‖⁻¹ • (c 0 - c 1), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set a := dist (c 0) (c 1) / (2 * S) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 5 / 7 := by
    rw [ha, div_le_iff₀ (by positivity)]
    linarith
  have hda : dist (c 0) (c 1) = 2 * (S * a) := by rw [ha]; field_simp
  rw [hda] at hce
  set s := a ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg a
  have hs1 : s ≤ 25 / 49 := by
    have := pow_le_pow_left₀ ha0 ha1 2
    norm_num at this
    exact this
  set P := 1 + 3 / 5 * s with hP
  set B := 1 - 2 / 5 * s with hB
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by linarith
  set m := (1 / 2 : ℝ) • (c 0 + c 1) with hm
  have hc0 : c 0 = m + (S * a) • e := by
    have : (S * a) • e = (1 / 2 : ℝ) • (c 0 - c 1) := by rw [hce, smul_smul]; congr 1; ring
    rw [this, hm]
    module
  have hc1 : c 1 = m + (-(S * a)) • e := by
    have : (-(S * a)) • e = (-(1 / 2) : ℝ) • (c 0 - c 1) := by rw [hce, smul_smul]; congr 1; ring
    rw [this, hm]
    module
  set L := axial e (S * B) (S * P - S * B)
  set M := axial e (1 / (S * B)) (1 / (S * P) - 1 / (S * B))
  have hSB : S * B ≠ 0 := by positivity
  have hSP : S * P ≠ 0 := by positivity
  have hLM : ∀ v, L (M v) = v := axial_axial he (by field_simp) (by
    rw [add_sub_cancel, add_sub_cancel]; field_simp)
  have hdetM : LinearMap.det (M : E3 →ₗ[ℝ] E3) = (1 / (S * B)) ^ 2 * (1 / (S * P)) := by
    rw [det_axial he (by positivity), add_sub_cancel]
  have hdet0 : 0 < (1 / (S * B)) ^ 2 * (1 / (S * P)) := by positivity
  have hJ : |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| = S ^ 3 * B ^ 2 * P := by
    rw [hdetM, abs_of_pos (inv_pos.2 hdet0)]
    field_simp
  have hMe : ∀ b : ℝ, |b| ≤ S * a → ‖M (b • e)‖ < 1 := fun b hb => by
    have h1 : M (b • e) = (b / (S * P)) • e := by
      simp only [M, axial_apply, real_inner_smul_right, hee, smul_smul, ← add_smul]
      congr 1
      ring
    rw [h1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < S * P), div_lt_one (by positivity)]
    calc |b| ≤ S * a := hb
      _ ≤ S * (5 / 7) := by gcongr
      _ < S * P := by gcongr; linarith
  have hcM : ∀ i, ‖M (c i - m)‖ < 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hc0, add_sub_cancel_left]
      exact hMe _ (abs_of_nonneg (by positivity)).le
    · simp only [Fin.mk_one, hc1, add_sub_cancel_left]
      exact hMe _ (by rw [abs_neg, abs_of_nonneg (by positivity)])
  have ht : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω => by
    have := abs_real_inner_le_norm e (ω : E3)
    rw [he, norm_eq_of_mem_sphere ω, one_mul] at this
    exact abs_le.1 this
  have hdist : ∀ (ω : sphere (0 : E3) 1) (σ : ℝ), σ ^ 2 = 1 →
      ‖m + L ω - (m + (σ * (S * a)) • e)‖ = S * √(distSq s (a * (σ * ⟪e, (ω : E3)⟫))) := by
    intro ω σ hσ
    have h1 : m + L ω - (m + (σ * (S * a)) • e) = L ω - (σ * (S * a)) • e := by abel
    have h2 : ⟪L ω, e⟫ = S * P * ⟪e, (ω : E3)⟫ := by
      rw [real_inner_comm]
      simp only [L, axial_apply, inner_add_right, real_inner_smul_right, hee]
      ring
    have h3 : ‖L ω - (σ * (S * a)) • e‖ ^ 2
        = S ^ 2 * distSq s (a * (σ * ⟪e, (ω : E3)⟫)) := by
      rw [norm_sub_sq_real, norm_axial_sq he, norm_eq_of_mem_sphere ω, real_inner_smul_right, h2,
        norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, distSq]
      simp only [hP, hB, hs]
      linear_combination (S ^ 2 * a ^ 2 - S ^ 2 * (2 + a ^ 2 / 5) * a ^ 2 * ⟪e, (ω : E3)⟫ ^ 2) * hσ
    rw [h1, ← sqrt_sq (norm_nonneg (L ω - (σ * (S * a)) • e)), h3,
      sqrt_mul (sq_nonneg S), sqrt_sq hS.le]
  have hσt : ∀ (ω : sphere (0 : E3) 1) (σ : ℝ), σ = 1 ∨ σ = -1 →
      σ * ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := by
    rintro ω σ (rfl | rfl)
    · simpa using ht ω
    · have := ht ω
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hd0 : ∀ ω : sphere (0 : E3) 1,
      ‖m + L ω - c 0‖ = S * √(distSq s (a * (1 * ⟪e, (ω : E3)⟫))) := fun ω => by
    rw [hc0]
    simpa using hdist ω 1 (by norm_num)
  have hd1 : ∀ ω : sphere (0 : E3) 1,
      ‖m + L ω - c 1‖ = S * √(distSq s (a * (-1 * ⟪e, (ω : E3)⟫))) := fun ω => by
    have := hdist ω (-1) (by norm_num)
    rwa [neg_one_mul, ← hc1] at this
  have hcont : ∀ ω : sphere (0 : E3) 1,
      ContinuousAt (brillLindquist (fun _ => α) c) (m + L ω) := by
    intro ω
    have h0 := (inv_sqrt_distSq_le ha0 ha1 (hσt ω 1 (Or.inl rfl))).1
    have h1 := (inv_sqrt_distSq_le ha0 ha1 (hσt ω (-1) (Or.inr rfl))).1
    refine brillLindquist_continuousAt fun i => ?_
    fin_cases i
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.zero_eta, hd0]
      exact (mul_pos hS (sqrt_pos.2 h0)).ne'
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.mk_one, hd1]
      exact (mul_pos hS (sqrt_pos.2 h1)).ne'
  refine (hA.le_linear (brillLindquist_measurable _ c) hLM (axial_symm e _ _)
    (hdetM ▸ hdet0.ne') m hcM hcont).trans ?_
  have hψ0 : ∀ x, 0 ≤ brillLindquist (fun _ => α) c x := fun x =>
    add_nonneg zero_le_one (sum_nonneg fun i _ => div_nonneg hα.le (norm_nonneg _))
  have hpt : ∀ ω : sphere (0 : E3) 1, |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| * ‖M ω‖
      * brillLindquist (fun _ => α) c (m + L ω) ^ 4
      ≤ S ^ 2 * (stretchBound s (s * ⟪e, (ω : E3)⟫ ^ 2)
        * (1 + evenPart s (s * ⟪e, (ω : E3)⟫ ^ 2)) ^ 4) := by
    intro ω
    set t := ⟪e, (ω : E3)⟫
    have hτ1 : t ^ 2 ≤ 1 := by
      have := ht ω
      nlinarith [this.1, this.2]
    obtain ⟨hQ0, hQ⟩ := stretch_le hs0 hs1 (sq_nonneg t) hτ1
    have h1 : S ^ 3 * B ^ 2 * P * ‖M ω‖ ≤ S ^ 2 * stretchBound s (s * t ^ 2) := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      have h2 : (S ^ 3 * B ^ 2 * P * ‖M ω‖) ^ 2
          = S ^ 4 * (B ^ 2 * (P ^ 2 - (P ^ 2 - B ^ 2) * t ^ 2)) := by
        rw [mul_pow, norm_axial_sq he, norm_eq_of_mem_sphere ω]
        field_simp
        ring
      have h3 : P ^ 2 - B ^ 2 = (2 + s / 5) * s := by rw [hP, hB]; ring
      have h5 : (S ^ 2 * stretchBound s (s * t ^ 2)) ^ 2
          = S ^ 4 * stretchBound s (s * t ^ 2) ^ 2 := by ring
      rw [h2, h3, h5, mul_assoc (2 + s / 5)]
      exact mul_le_mul_of_nonneg_left hQ (by positivity)
    have h4 : brillLindquist (fun _ => α) c (m + L ω) ≤ 1 + evenPart s (s * t ^ 2) := by
      have h5 := (inv_sqrt_distSq_le ha0 ha1 (hσt ω 1 (Or.inl rfl))).2
      have h6 := (inv_sqrt_distSq_le ha0 ha1 (hσt ω (-1) (Or.inr rfl))).2
      have h7 : ∀ r : ℝ, α / (S * r) = 1 / 2 * (1 / r) := fun r => by
        rw [hSdef]
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · field_simp
      rw [brillLindquist, Fin.sum_univ_two, hd0, hd1, h7, h7]
      have h8 : distBound s (a * (1 * t)) + distBound s (a * (-1 * t))
          = 2 * evenPart s (s * t ^ 2) := by
        have h9 : (a * (1 * t)) ^ 2 = s * t ^ 2 := by rw [hs]; ring
        have h10 : (a * (-1 * t)) ^ 2 = s * t ^ 2 := by rw [hs]; ring
        rw [distBound, distBound, h9, h10]
        ring
      linarith
    rw [hJ, ← mul_assoc]
    exact mul_le_mul h1 (pow_le_pow_left₀ (hψ0 _) h4 4) (pow_nonneg (hψ0 _) 4)
      (by positivity)
  have hup : Integrable (fun ω : sphere (0 : E3) 1 => S ^ 2 *
      (stretchBound s (s * ⟪e, (ω : E3)⟫ ^ 2) * (1 + evenPart s (s * ⟪e, (ω : E3)⟫ ^ 2)) ^ 4))
      (volume : Measure E3).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    unfold stretchBound evenPart
    fun_prop
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hup
    (Eventually.of_forall hpt)).trans ?_
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (pow_nonneg (hψ0 _) 4)
  · rw [integral_const_mul, mul_comm (64 * π)]
    exact mul_le_mul_of_nonneg_left (integral_mean_le he hs0 hs1) (sq_nonneg S)

/-- **Two equal black holes, any distance: the sharp Penrose bound for the capacity.** The mass is
`2 (α + α)`. -/
theorem two_holes_capacity {α : ℝ} (hα : 0 < α) (c : Fin 2 → E3) :
    penroseMass (enclosingCapacity (brillLindquist (fun _ => α) c) c).toReal ≤ 2 * (α + α) := by
  rcases le_total (√2 * (α + α)) (dist (c 0) (c 1)) with h | h
  · have h1 := capacity_penrose_closer (α := fun _ : Fin 2 => α) (c := c) (fun _ => hα) ?_
    · rwa [Fin.sum_univ_two] at h1
    · intro i j hij
      rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.trans_eq (dist_comm _ _)
      · exact absurd rfl hij
  · have h2 : √2 ≤ 10 / 7 := (sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3 : dist (c 0) (c 1) ≤ 10 / 7 * (2 * α) := by
      refine h.trans ?_
      rw [← two_mul]
      gcongr
    have h4 := (isCoareaFloor_capacity (brillLindquist (fun _ => α) c) c).two_holes_le hα h3
    rw [penroseMass_le_iff (by positivity)]
    linarith

/-- **Two equal black holes, any distance: the sharp Penrose bound for the least enclosing
perimeter.** -/
theorem two_holes_perimeter {α : ℝ} (hα : 0 < α) (c : Fin 2 → E3) :
    penroseMass (enclosingPerimeter (brillLindquist (fun _ => α) c) c).toReal ≤ 2 * (α + α) :=
  (penroseMass_perimeter_le fun _ => hα).trans (two_holes_capacity hα c)

end Penrose

end
