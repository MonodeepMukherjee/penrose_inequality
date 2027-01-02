/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.TwoHoles

/-!
# Star-shaped surfaces around the black holes

A coarea floor is at most the conformal area of a star-shaped surface around the punctures.

* `IsCoareaFloor.le_star`: the surface is `{m + y | F y = 1}`, `F` positively homogeneous of degree
  one, that is `r = 1 / F(ω)` in polar coordinates about `m`;
* `IsCoareaFloor.le_axial_star`: `r = 1 / p(t)`, `t` the cosine of the angle to an axis that
  contains the punctures. For a polynomial `p` this gives egg-shaped surfaces.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Homogeneous functions -/

section Homogeneous

variable {F : E3 → ℝ}

/-- The derivative of a homogeneous function of degree one is constant on rays. -/
theorem fderiv_homogeneous (hF : ∀ s : ℝ, 0 < s → ∀ y, F (s • y) = s * F y) {s : ℝ} (hs : 0 < s)
    (y : E3) : fderiv ℝ F (s • y) = fderiv ℝ F y := by
  have h1 : fderiv ℝ (fun y => F (s • y)) y = s • fderiv ℝ F (s • y) :=
    fderiv_comp_smul (f := F) s
  have h2 : (fun y => F (s • y)) = fun y => s • F y := funext fun y => hF s hs y
  have h3 : fderiv ℝ (fun y => s • F y) y = s • fderiv ℝ F y :=
    congrFun (fderiv_const_smul_field (f := F) s) y
  rw [h2, h3] at h1
  exact (smul_right_injective _ hs.ne' h1).symm

theorem homogeneous_eq (hF : ∀ s : ℝ, 0 < s → ∀ y, F (s • y) = s * F y) {y : E3} (hy : y ≠ 0) :
    F y = ‖y‖ * F (‖y‖⁻¹ • y) := by
  have h : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [← hF _ h, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- A coarea floor is at most the area of the surface `{m + y | F y = 1}`. `N` bounds `|∇F|` on
the unit sphere. -/
theorem IsCoareaFloor.le_star {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : Measurable ψ) {K : ℝ≥0} (hL : LipschitzWith K F)
    (hF : ∀ s : ℝ, 0 < s → ∀ y, F (s • y) = s * F y) (hpos : ∀ y, ‖y‖ = 1 → 0 < F y)
    {N : E3 → ℝ} (hNc : Continuous N) (hN0 : ∀ y, 0 ≤ N y)
    (hN : ∀ y, ‖y‖ = 1 → ‖fderiv ℝ F y‖ ≤ N y) (m : E3) (hc : ∀ i, F (c i - m) < 1)
    (hcont : ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (m + (F ω)⁻¹ • (ω : E3))) :
    A ≤ ∫ ω : sphere (0 : E3) 1, N ω / F ω ^ 3 * ψ (m + (F ω)⁻¹ • (ω : E3)) ^ 4
      ∂(volume : Measure E3).toSphere := by
  have hFc := hL.continuous
  set n : E3 → E3 := fun y => ‖y‖⁻¹ • y with hn
  have hnm : Measurable n := by fun_prop
  have hnω : ∀ (ω : sphere (0 : E3) 1) (s : ℝ), 0 < s → n (s • (ω : E3)) = ω := fun ω s hs => by
    rw [hn]
    simp only [norm_smul, norm_eq_of_mem_sphere ω, mul_one, norm_of_nonneg hs.le, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  have hFω : ∀ ω : sphere (0 : E3) 1, 0 < F ω := fun ω => hpos _ (norm_eq_of_mem_sphere ω)
  set q : E3 → ℝ := fun y => |N (n y) / F (n y) ^ 3| with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => abs_nonneg _
  have hqω : ∀ (ω : sphere (0 : E3) 1) (s : ℝ), 0 < s → q (s • (ω : E3)) = N ω / F ω ^ 3 :=
    fun ω s hs => by
      simp only [hq, hnω ω s hs]
      exact abs_of_nonneg (div_nonneg (hN0 _) (pow_pos (hFω ω) 3).le)
  set φ : E3 → ℝ := fun y => ψ (m + (F (n y))⁻¹ • y) * √√(q y) with hφ
  have hφ4 : ∀ y, φ y ^ 4 = q y * ψ (m + (F (n y))⁻¹ • y) ^ 4 := fun y => by
    have h1 : √√(q y) ^ 4 = q y := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt (hq0 y)]
    rw [hφ, mul_pow, h1, mul_comm]
  have hFn : Measurable fun y => F (n y) := hFc.measurable.comp hnm
  have hNn : Measurable fun y => N (n y) := hNc.measurable.comp hnm
  have hφc : ∀ ω : sphere (0 : E3) 1, ContinuousAt φ (0 + (1 : ℝ) • (ω : E3)) := by
    intro ω
    rw [zero_add, one_smul]
    have h0 : ‖(ω : E3)‖ ≠ 0 := by rw [norm_eq_of_mem_sphere ω]; exact one_ne_zero
    have hn1 : n ω = ω := by simpa using hnω ω 1 one_pos
    have hnc : ContinuousAt n ω := (continuous_norm.continuousAt.inv₀ h0).smul continuousAt_id
    have h1 : ContinuousAt (fun y => F (n y)) ω := hFc.continuousAt.comp hnc
    have h2 : ContinuousAt (fun y => N (n y)) ω := hNc.continuousAt.comp hnc
    have h3 : F (n ω) ≠ 0 := by rw [hn1]; exact (hFω ω).ne'
    have h4 : ContinuousAt (fun y : E3 => m + (F (n y))⁻¹ • y) ω :=
      continuousAt_const.add ((h1.inv₀ h3).smul continuousAt_id)
    have h5 : ContinuousAt (fun y : E3 => ψ (m + (F (n y))⁻¹ • y)) ω :=
      ContinuousAt.comp (f := fun y : E3 => m + (F (n y))⁻¹ • y) (by rw [hn1]; exact hcont ω) h4
    have h6 : ContinuousAt q ω := (h2.div (h1.pow 3) (pow_ne_zero 3 h3)).abs
    exact h5.mul h6.sqrt.sqrt
  have harea : conformalSphereArea φ 0 1 = ∫ ω : sphere (0 : E3) 1, N ω / F ω ^ 3
      * ψ (m + (F ω)⁻¹ • (ω : E3)) ^ 4 ∂(volume : Measure E3).toSphere := by
    rw [conformalSphereArea]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [zero_add, one_pow, one_mul, hφ4, hqω ω 1 one_pos, hnω ω 1 one_pos]
    rw [one_smul]
  have hint : Integrable (fun ω : sphere (0 : E3) 1 => φ ((1 : ℝ) • (ω : E3)) ^ 4)
      (volume : Measure E3).toSphere := by
    have h : Continuous fun ω : sphere (0 : E3) 1 => φ (0 + (1 : ℝ) • (ω : E3)) :=
      continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
        (f := fun ω : sphere (0 : E3) 1 => 0 + (1 : ℝ) • (ω : E3)) (hφc ω) (by fun_prop)
    simp only [zero_add] at h
    exact (h.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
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
      s ^ 2 * φ (s • (ω : E3)) ^ 4 ≤ φ ((1 : ℝ) • (ω : E3)) ^ 4 + δ := fun ω s hs => by
    have h := (hclose (y := s) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      have : ε < η := half_lt_self hη
      linarith [hs.2]) ω).le
    simpa only [zero_add, one_pow, one_mul] using h
  set G : E3 → ℝ := fun x => -F (x - m) with hG
  have hGlip : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := hL.dist_le_mul (x - m) (y - m)
    rwa [dist_sub_right, ← dist_neg_neg] at h
  have hGc := hGlip.continuous
  set f := bandCut G (-(1 + ε)) ε with hf
  have hlip : ∃ K, LipschitzWith K f := ⟨_, bandCut_lipschitz hGlip _ hε⟩
  obtain ⟨μ, hμ, hμF⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ y : E3, μ * ‖y‖ ≤ F y := by
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) hFc.continuousOn
    have h1 : ‖y₀‖ = 1 := by simpa using hy₀
    have h0 : F 0 = 0 := by
      have := hF 2 two_pos 0
      rw [smul_zero] at this
      linarith
    refine ⟨F y₀, hpos _ h1, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp [h0]
    · rw [homogeneous_eq hF hy, mul_comm]
      refine mul_le_mul_of_nonneg_left (hmin ?_) (norm_nonneg y)
      simp [norm_smul, norm_ne_zero_iff.2 hy]
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall m ((1 + ε) / μ)) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm, not_le, div_lt_iff₀ hμ] at hx
    have h2 := hμF (x - m)
    have h3 : (G x - -(1 + ε)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [hG]; linarith) hε.le
    exact max_eq_left ((min_le_right _ _).trans h3)
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := by
    intro i
    have h1 : -1 < G (c i) := by simp only [hG]; linarith [hc i]
    filter_upwards [hGc.continuousAt.eventually_const_lt h1] with x hx
    have h3 : 1 ≤ (G x - -(1 + ε)) / ε := (one_le_div hε).2 (by linarith)
    rw [hf, bandCut, min_eq_left h3, max_eq_right zero_le_one]
  set T : Set E3 := {x | F (x - m) ∈ Icc 1 (1 + ε)} with hT
  have hTm : MeasurableSet T :=
    measurableSet_Icc.preimage (hFc.comp (continuous_id.sub continuous_const)).measurable
  set H : E3 → ℝ≥0∞ := T.indicator
    fun x => ENNReal.ofReal (ψ x ^ 4 * N (n (x - m)) / ε) with hH
  have hHm : Measurable H := by
    have h2 : Measurable fun x : E3 => N (n (x - m)) := hNn.comp (measurable_id.sub_const m)
    exact (((hψ.pow_const 4).mul h2).div_const ε).ennreal_ofReal.indicator hTm
  have hpt : ∀ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≤ H x := by
    intro x
    have h4 : 0 ≤ ψ x ^ 4 := by positivity
    have h1 := norm_fderiv_bandCut_le hGc (-(1 + ε)) hε x
    by_cases hx : x ∈ {x | G x ∈ Ioc (-(1 + ε)) (-(1 + ε) + ε)}
    · have hx1 : 1 ≤ F (x - m) ∧ F (x - m) ≤ 1 + ε := by
        have h5 : -(1 + ε) < G x := hx.1
        have h6 : G x ≤ -(1 + ε) + ε := hx.2
        simp only [hG] at h5 h6
        constructor <;> linarith
      have hne : x - m ≠ 0 := fun h => by
        have h0 := hF 2 two_pos 0
        rw [smul_zero] at h0
        rw [h] at hx1
        linarith [hx1.1]
      have h0 : 0 < ‖x - m‖ := norm_pos_iff.2 hne
      have hgrad : ‖fderiv ℝ G x‖ ≤ N (n (x - m)) := by
        rw [hG, fderiv_fun_neg, norm_neg, fderiv_comp_sub (f := F) (x := x) m,
          ← fderiv_homogeneous hF (inv_pos.2 h0)]
        exact hN _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])
      rw [indicator_of_mem hx] at h1
      rw [hH, indicator_of_mem (show x ∈ T from hx1)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) h4
      gcongr
    · rw [indicator_of_notMem hx] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hin : ∀ ω : sphere (0 : E3) 1, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
      H (m + s • (ω : E3)) ≤ ENNReal.ofReal (φ ((1 : ℝ) • (ω : E3)) ^ 4 + δ) := by
    intro ω
    have ha := hFω ω
    set a := F ω
    set B := φ ((1 : ℝ) • (ω : E3)) ^ 4 + δ
    have hB : 0 ≤ B := by positivity
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), (Icc (1 / a) ((1 + ε) / a)).indicator
            (fun _ => ENNReal.ofReal (a * B / ε)) s := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          have hs0 : 0 < s := hs
          have h1 : F (m + s • (ω : E3) - m) = s * a := by rw [add_sub_cancel_left, hF s hs0]
          by_cases h : s ∈ Icc (1 / a) ((1 + ε) / a)
          · have h2 : s * a ∈ Icc 1 (1 + ε) :=
              ⟨(div_le_iff₀ ha).1 h.1, (le_div_iff₀ ha).1 h.2⟩
            rw [indicator_of_mem h, hH, indicator_of_mem (by rwa [hT, mem_ofPred_eq, h1]),
              ← ENNReal.ofReal_mul (sq_nonneg s), add_sub_cancel_left, hnω ω s hs0]
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 := hcl ω (s * a) h2
            have hsa : 0 < s * a := mul_pos hs0 ha
            have h4 : a⁻¹ • (s * a) • (ω : E3) = s • (ω : E3) := by
              rw [smul_smul]
              congr 1
              field_simp
            rw [hφ4, hqω ω _ hsa, hnω ω _ hsa, h4] at h3
            have h5 : s ^ 2 * (ψ (m + s • (ω : E3)) ^ 4 * N ω / ε)
                = a * ((s * a) ^ 2 * (N ω / a ^ 3 * ψ (m + s • (ω : E3)) ^ 4)) / ε := by
              field_simp
            rw [h5]
            gcongr
          · have h2 : m + s • (ω : E3) ∉ T := fun h2 => h (by
              rw [hT, mem_ofPred_eq, h1] at h2
              exact ⟨(div_le_iff₀ ha).2 h2.1, (le_div_iff₀ ha).2 h2.2⟩)
            rw [indicator_of_notMem h, hH, indicator_of_notMem h2, mul_zero]
      _ ≤ ∫⁻ s, (Icc (1 / a) ((1 + ε) / a)).indicator
            (fun _ => ENNReal.ofReal (a * B / ε)) s := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal B := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  have hfin : ENNReal.ofReal A ≤ ENNReal.ofReal (conformalSphereArea φ 0 1 + 4 * π * δ) := by
    refine (hA f hlip hsupp hone).trans ((lintegral_mono hpt).trans ?_)
    rw [lintegral_polar m hHm]
    refine (lintegral_mono hin).trans ?_
    have hi2 : Integrable (fun ω : sphere (0 : E3) 1 => φ ((1 : ℝ) • (ω : E3)) ^ 4 + δ)
        (volume : Measure E3).toSphere := hint.add (integrable_const δ)
    rw [← ofReal_integral_eq_lintegral_ofReal hi2
      (Eventually.of_forall fun ω => by positivity), integral_add hint (integrable_const _),
      integral_const, sphere_measure_univ, smul_eq_mul, conformalSphereArea]
    simp only [zero_add, one_pow, one_mul, le_refl]
  have h0 : 0 ≤ conformalSphereArea φ 0 1 := integral_nonneg fun ω => by positivity
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

end Homogeneous

/-! ### Surfaces of revolution `r = 1 / p(t)` -/

section Axial

variable {e : E3} {p p' : ℝ → ℝ}

/-- The homogeneous function with values `p(t)` on the unit sphere, `t = ⟪e, ω⟫`. -/
noncomputable def axialGauge (e : E3) (p : ℝ → ℝ) (y : E3) : ℝ := ‖y‖ * p (⟪e, y⟫ / ‖y‖)

/-- The norm of the gradient of `axialGauge` on the unit sphere. -/
noncomputable def axialSlope (p p' : ℝ → ℝ) (t : ℝ) : ℝ := √(p t ^ 2 + (1 - t ^ 2) * p' t ^ 2)

theorem axialGauge_smul (e : E3) (p : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (y : E3) :
    axialGauge e p (s • y) = s * axialGauge e p y := by
  rw [axialGauge, axialGauge, norm_smul, norm_of_nonneg hs.le, real_inner_smul_right,
    mul_div_mul_left _ _ hs.ne', mul_assoc]

theorem axialGauge_unit {y : E3} (hy : ‖y‖ = 1) : axialGauge e p y = p ⟪e, y⟫ := by
  rw [axialGauge, hy, one_mul, div_one]

theorem cos_mem (he : ‖e‖ = 1) (y : E3) : ⟪e, y⟫ / ‖y‖ ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_div_norm_mul_norm_le_one e y
  rw [he, one_mul] at h
  exact abs_le.1 h

theorem norm_mul_cos_sub_le (he : ‖e‖ = 1) {x y : E3} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖y‖ * |⟪e, x⟫ / ‖x‖ - ⟪e, y⟫ / ‖y‖| ≤ 2 * ‖x - y‖ := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : ‖y‖ * (⟪e, x⟫ / ‖x‖ - ⟪e, y⟫ / ‖y‖)
      = ⟪e, x⟫ / ‖x‖ * (‖y‖ - ‖x‖) + ⟪e, x - y⟫ := by
    rw [inner_sub_right]
    field_simp
    ring
  have h2 : |⟪e, x⟫ / ‖x‖| ≤ 1 := abs_le.2 (cos_mem he x)
  have h3 : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have h4 : |⟪e, x - y⟫| ≤ ‖x - y‖ := by
    have := abs_real_inner_le_norm e (x - y)
    rwa [he, one_mul] at this
  calc ‖y‖ * |⟪e, x⟫ / ‖x‖ - ⟪e, y⟫ / ‖y‖|
      = |⟪e, x⟫ / ‖x‖ * (‖y‖ - ‖x‖) + ⟪e, x - y⟫| := by
        rw [← h1, abs_mul, abs_of_nonneg (norm_nonneg y)]
    _ ≤ |⟪e, x⟫ / ‖x‖| * |‖y‖ - ‖x‖| + |⟪e, x - y⟫| := by
        rw [← abs_mul]
        exact abs_add_le _ _
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by gcongr
    _ = 2 * ‖x - y‖ := by ring

theorem axialGauge_lipschitz (he : ‖e‖ = 1) (hp : ∀ t, HasDerivAt p (p' t) t)
    (hp' : Continuous p') : ∃ K, LipschitzWith K (axialGauge e p) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    hpc.continuousOn
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    hp'.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  have hzero : axialGauge e p 0 = 0 := by rw [axialGauge, norm_zero, zero_mul]
  have hle : ∀ y, |axialGauge e p y| ≤ B * ‖y‖ := fun y => by
    rw [axialGauge, abs_mul, abs_of_nonneg (norm_nonneg y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ (cos_mem he y)) (norm_nonneg y)
  refine ⟨Real.toNNReal (B + D * 2), LipschitzWith.of_dist_le' fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero, zero_sub, abs_neg, zero_sub, norm_neg]
    refine (hle y).trans ?_
    gcongr
    linarith
  rcases eq_or_ne y 0 with rfl | hy
  · rw [hzero, sub_zero, sub_zero]
    refine (hle x).trans ?_
    gcongr
    linarith
  set a := ⟪e, x⟫ / ‖x‖ with ha
  set b := ⟪e, y⟫ / ‖y‖ with hb
  have h1 : |p a - p b| ≤ D * |a - b| :=
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hp t).hasDerivWithinAt) hD (cos_mem he y) (cos_mem he x)
  have h2 : axialGauge e p x - axialGauge e p y = (‖x‖ - ‖y‖) * p a + ‖y‖ * (p a - p b) := by
    rw [axialGauge, axialGauge]
    ring
  calc |axialGauge e p x - axialGauge e p y|
      ≤ |‖x‖ - ‖y‖| * |p a| + ‖y‖ * |p a - p b| := by
        rw [h2]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg y)]
    _ ≤ ‖x - y‖ * B + ‖y‖ * (D * |a - b|) := by
        gcongr
        · exact abs_norm_sub_norm_le x y
        · exact hB _ (cos_mem he x)
    _ = B * ‖x - y‖ + D * (‖y‖ * |a - b|) := by ring
    _ ≤ B * ‖x - y‖ + D * (2 * ‖x - y‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_mul_cos_sub_le he hx hy) hD0)
    _ = (B + D * 2) * ‖x - y‖ := by ring

/-- The gradient of `axialGauge` at a unit vector. -/
theorem hasFDerivAt_axialGauge {y : E3} (hy : ‖y‖ = 1) (hp : HasDerivAt p (p' ⟪e, y⟫) ⟪e, y⟫) :
    HasFDerivAt (axialGauge e p)
      (innerSL ℝ (p ⟪e, y⟫ • y + p' ⟪e, y⟫ • (e - ⟪e, y⟫ • y))) y := by
  have h0 : HasFDerivAt (fun y : E3 => ‖y‖) (innerSL ℝ y) y := by
    have h := (hasFDerivAt_id y).norm_sq.sqrt (by simp [hy])
    simp only [id, sqrt_sq (norm_nonneg _), hy] at h
    refine h.congr_fderiv ?_
    ext v
    simp
  have h1 : HasFDerivAt (fun y : E3 => ⟪e, y⟫) (innerSL ℝ e) y := (innerSL ℝ e).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => ‖y‖⁻¹) (-innerSL ℝ y) y := by
    have h := (hasDerivAt_inv (x := ‖y‖) (by rw [hy]; exact one_ne_zero)).comp_hasFDerivAt y h0
    refine h.congr_fderiv ?_
    rw [hy]
    simp
  have h3 := h1.mul h2
  have h4 : ⟪e, y⟫ * ‖y‖⁻¹ = ⟪e, y⟫ := by rw [hy, inv_one, mul_one]
  have h5 : HasDerivAt p (p' ⟪e, y⟫) (⟪e, y⟫ * ‖y‖⁻¹) := by rwa [h4]
  have h6 := h0.mul (h5.comp_hasFDerivAt y h3)
  have h7 : axialGauge e p = fun y => ‖y‖ * p (⟪e, y⟫ * ‖y‖⁻¹) := by
    ext z
    rw [axialGauge, div_eq_mul_inv]
  rw [h7]
  refine h6.congr_fderiv ?_
  ext v
  simp only [Function.comp_apply, Pi.mul_apply, hy, inv_one, innerSL_apply_apply,
    smul_eq_mul, one_smul, _root_.add_apply, _root_.smul_apply, _root_.neg_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

theorem norm_fderiv_axialGauge (he : ‖e‖ = 1) {y : E3} (hy : ‖y‖ = 1)
    (hp : HasDerivAt p (p' ⟪e, y⟫) ⟪e, y⟫) :
    ‖fderiv ℝ (axialGauge e p) y‖ = axialSlope p p' ⟪e, y⟫ := by
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [(hasFDerivAt_axialGauge hy hp).fderiv, innerSL_apply_norm, axialSlope,
    ← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
  congr 1
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hyy, hee, real_inner_comm e y]
  ring

/-- Distance from a point of the surface to the point `β` of the axis. -/
theorem norm_surface_sub (he : ‖e‖ = 1) {y : E3} (hy : ‖y‖ = 1) {a : ℝ} (ha : 0 < a) (β : ℝ) :
    ‖a⁻¹ • y - β • e‖ = √(1 - 2 * β * a * ⟪e, y⟫ + (β * a) ^ 2) / a := by
  rw [eq_div_iff ha.ne', ← sqrt_sq (mul_nonneg (norm_nonneg _) ha.le), mul_pow,
    norm_sub_sq_real, norm_smul, norm_smul, he, hy, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e y, mul_one, mul_one, norm_inv, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, abs_of_pos ha]
  congr 1
  field_simp

/-- **Area of an egg around black holes on a line.** The holes lie at `m + β i e` inside the
surface `r = 1 / p(t)`, `t` the cosine of the angle to `e`. A coarea floor is at most the integral
over the unit sphere of `√(p² + (1 - t²) p'²) / p³ (1 + ∑ α p / √(1 - 2 β p t + β² p²))⁴`. -/
theorem IsCoareaFloor.le_axial_star {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) (he : ‖e‖ = 1)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hp' : Continuous p')
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < p t) {m : E3} {β : ι → ℝ} (hc : ∀ i, c i = m + β i • e)
    (hin : ∀ i, axialGauge e p (β i • e) < 1) :
    A ≤ ∫ ω : sphere (0 : E3) 1, axialSlope p p' ⟪e, (ω : E3)⟫ / p ⟪e, (ω : E3)⟫ ^ 3
      * (1 + ∑ i, α i * p ⟪e, (ω : E3)⟫ / √(1 - 2 * β i * p ⟪e, (ω : E3)⟫ * ⟪e, (ω : E3)⟫
        + (β i * p ⟪e, (ω : E3)⟫) ^ 2)) ^ 4 ∂(volume : Measure E3).toSphere := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hp t).continuousAt
  have hcos : ∀ y : E3, ‖y‖ = 1 → ⟪e, y⟫ ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    have := cos_mem he y
    rwa [hy, div_one] at this
  have hF : ∀ y : E3, ‖y‖ = 1 → 0 < axialGauge e p y := fun y hy => by
    rw [axialGauge_unit hy]
    exact hpos _ (hcos y hy)
  obtain ⟨K, hK⟩ := axialGauge_lipschitz he hp hp'
  have hne : ∀ (ω : sphere (0 : E3) 1) (i : ι),
      m + (axialGauge e p ω)⁻¹ • (ω : E3) ≠ c i := fun ω i h => by
    have h0 := hF ω (norm_eq_of_mem_sphere ω)
    rw [hc, add_right_inj] at h
    have h1 := hin i
    rw [← h, axialGauge_smul e p (inv_pos.2 h0), inv_mul_cancel₀ h0.ne'] at h1
    exact lt_irrefl _ h1
  have h := hA.le_star (brillLindquist_measurable α c) hK (fun s hs y => axialGauge_smul e p hs y)
    hF (N := fun y => axialSlope p p' ⟪e, y⟫) (by unfold axialSlope; fun_prop)
    (fun y => sqrt_nonneg _) (fun y hy => (norm_fderiv_axialGauge he hy (hp _)).le) m
    (fun i => by rw [hc, add_sub_cancel_left]; exact hin i)
    (fun ω => brillLindquist_continuousAt (hne ω))
  refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  have hω := norm_eq_of_mem_sphere ω
  have h0 := hpos _ (hcos ω hω)
  simp only [axialGauge_unit hω, brillLindquist, hc, add_sub_add_left_eq_sub,
    norm_surface_sub he hω h0, div_div_eq_mul_div]

/-- On the axis, `axialGauge` is `|β| p(±1)`. This decides which holes are inside. -/
theorem axialGauge_axis (he : ‖e‖ = 1) {β : ℝ} (hβ : 0 ≤ β) :
    axialGauge e p (β • e) = β * p 1 ∧ axialGauge e p (-β • e) = β * p (-1) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rcases hβ.eq_or_lt with rfl | h
  · simp [axialGauge]
  · rw [axialGauge, axialGauge, norm_smul, norm_smul, he, real_inner_smul_right,
      real_inner_smul_right, hee, norm_neg, norm_of_nonneg hβ]
    simp [h.ne']

end Axial

end Penrose

end
