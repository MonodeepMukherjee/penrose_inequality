/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Perimeter
public import PenroseInequality.SphericalMean

/-!
# Surfaces of revolution bound the least enclosing area

Let `r` be a positive `C¹` function on `[-1, 1]`. The surface `|x - m| = r(cos θ)`, `θ` the angle
to a unit vector `e`, is star-shaped about `m`. If it encloses the punctures, then a coarea floor
`A` is at most its area in the metric `ψ⁴ δ` (`IsCoareaFloor.le_revolution`).

The test function is a cut-off of `N(x) = |x - m| / r(cos θ)`, which is `1` on the surface. It is
Lipschitz, and its gradient on the ray at angle `θ` has norm `√(r² + (1 - t²) r'²) / r²`,
`t = cos θ`. Polar coordinates about `m` give the area as the width of the cut-off tends to `0`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Homogeneous functions of degree one -/

/-- Cosine of the angle between `y` and `e`. -/
noncomputable def cosTo (e y : E3) : ℝ := ⟪e, y⟫ / ‖y‖

theorem cosTo_mem {e : E3} (he : ‖e‖ = 1) (y : E3) : cosTo e y ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [cosTo, abs_div, abs_norm]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  simpa [he] using abs_real_inner_le_norm e y

theorem norm_mul_cosTo (e y : E3) : ‖y‖ * cosTo e y = ⟪e, y⟫ := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · rw [cosTo, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem cosTo_smul {e : E3} {s : ℝ} (hs : 0 < s) (ω : sphere (0 : E3) 1) :
    cosTo e (s • (ω : E3)) = ⟪e, (ω : E3)⟫ := by
  rw [cosTo, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
    norm_of_nonneg hs.le, mul_div_cancel_left₀ _ hs.ne']

/-- The function of degree one with values `h(cos θ)` on the unit sphere. -/
noncomputable def coneFun (h : ℝ → ℝ) (e y : E3) : ℝ := ‖y‖ * h (cosTo e y)

theorem abs_coneFun_sub_le {h : ℝ → ℝ} {e : E3} (he : ‖e‖ = 1) {H K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ t ∈ Icc (-1 : ℝ) 1, |h t| ≤ H)
    (hL : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |h s - h t| ≤ K * |s - t|) (x y : E3) :
    |coneFun h e x - coneFun h e y| ≤ (H + 2 * K) * ‖x - y‖ := by
  have hx := cosTo_mem he x
  have hy := cosTo_mem he y
  have h1 : coneFun h e x - coneFun h e y = (‖x‖ - ‖y‖) * h (cosTo e x)
      + ‖y‖ * (h (cosTo e x) - h (cosTo e y)) := by
    rw [coneFun, coneFun]
    ring
  have h2 := abs_norm_sub_norm_le x y
  have h3 : ‖y‖ * |cosTo e x - cosTo e y| ≤ 2 * ‖x - y‖ := by
    have e1 : ‖y‖ * (cosTo e x - cosTo e y)
        = (‖y‖ - ‖x‖) * cosTo e x + ⟪e, x - y⟫ := by
      rw [inner_sub_right, ← norm_mul_cosTo e x, ← norm_mul_cosTo e y]
      ring
    have e2 : ‖y‖ * |cosTo e x - cosTo e y| = |‖y‖ * (cosTo e x - cosTo e y)| := by
      rw [abs_mul, abs_norm]
    have e3 : |⟪e, x - y⟫| ≤ ‖x - y‖ := by simpa [he] using abs_real_inner_le_norm e (x - y)
    have e4 : |(‖y‖ - ‖x‖) * cosTo e x| ≤ ‖x - y‖ := by
      rw [abs_mul, abs_sub_comm]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hx)).trans h2
    rw [e2, e1]
    exact (abs_add_le _ _).trans (by linarith)
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_norm]
  have h4 : |‖x‖ - ‖y‖| * |h (cosTo e x)| ≤ ‖x - y‖ * H :=
    mul_le_mul h2 (hH _ hx) (abs_nonneg _) (norm_nonneg _)
  have h5 : ‖y‖ * |h (cosTo e x) - h (cosTo e y)| ≤ K * (2 * ‖x - y‖) :=
    calc _ ≤ ‖y‖ * (K * |cosTo e x - cosTo e y|) :=
          mul_le_mul_of_nonneg_left (hL _ hx _ hy) (norm_nonneg _)
      _ = K * (‖y‖ * |cosTo e x - cosTo e y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK
  linarith

/-- The gradient of `coneFun h e` has norm at most `√(h² + (1 - t²) h'²)`. -/
theorem norm_fderiv_coneFun_le {h : ℝ → ℝ} {e m x : E3} (he : ‖e‖ = 1) (hx : x - m ≠ 0) {d : ℝ}
    (hd : HasDerivAt h d (cosTo e (x - m))) :
    ‖fderiv ℝ (fun x => coneFun h e (x - m)) x‖
      ≤ √(h (cosTo e (x - m)) ^ 2 + (1 - cosTo e (x - m) ^ 2) * d ^ 2) := by
  by_cases hdiff : DifferentiableAt ℝ (fun x => coneFun h e (x - m)) x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    exact sqrt_nonneg _
  set y := x - m with hy
  set t := cosTo e y with ht
  have hρ : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set u := ‖y‖⁻¹ • y with hu
  have huu : ⟪u, u⟫ = 1 := by
    rw [hu, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have heu : ⟪e, u⟫ = t := by
    rw [hu, real_inner_smul_right, ht, cosTo]
    ring
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set w := h t • u + d • (e - t • u) with hw
  have hww : ‖w‖ = √(h t ^ 2 + (1 - t ^ 2) * d ^ 2) := by
    rw [← sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq]
    congr 1
    simp only [hw, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, huu, hee, heu, real_inner_comm e u]
    ring
  rw [← hww]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hn : HasDerivAt (fun s : ℝ => ‖y + s • v‖) ⟪u, v⟫ 0 := by
    have h1 := hline.norm_sq.sqrt (by simpa using hx)
    simp only [sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h1
    refine h1.congr_deriv ?_
    rw [hu, real_inner_smul_left]
    field_simp
  have hi : HasDerivAt (fun s : ℝ => ⟪e, y + s • v⟫) ⟪e, v⟫ 0 := by
    have h1 : (fun s : ℝ => ⟪e, y + s • v⟫) = fun s => ⟪e, y⟫ + s * ⟪e, v⟫ := by
      ext s
      rw [inner_add_right, real_inner_smul_right]
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪e, v⟫).const_add ⟪e, y⟫
  have hc : HasDerivAt (fun s : ℝ => cosTo e (y + s • v)) ((⟪e, v⟫ - t * ⟪u, v⟫) / ‖y‖) 0 := by
    have h1 := hi.fun_div hn (by simpa using hx)
    simp only [zero_smul, add_zero] at h1
    refine h1.congr_deriv ?_
    rw [ht, cosTo]
    field_simp
  have hN : HasDerivAt (fun s : ℝ => coneFun h e (y + s • v)) ⟪w, v⟫ 0 := by
    have hd' : HasDerivAt h d (cosTo e (y + (0 : ℝ) • v)) := by simpa using hd
    have h1 := hn.fun_mul (hd'.comp (0 : ℝ) hc)
    simp only [Function.comp_apply, zero_smul, add_zero] at h1
    refine h1.congr_deriv ?_
    simp only [hw, inner_add_left, inner_sub_left, real_inner_smul_left]
    rw [← ht]
    field_simp
  have hN2 : HasDerivAt (fun s : ℝ => coneFun h e (y + s • v))
      (fderiv ℝ (fun x => coneFun h e (x - m)) x v) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt (fun x => coneFun h e (x - m))
        (fderiv ℝ (fun x => coneFun h e (x - m)) x) (x + (0 : ℝ) • v) := by
      simpa using hdiff.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, hy]
    congr 1
    abel
  rw [hN2.unique hN]
  exact norm_inner_le_norm _ _

/-! ### The area bound -/

/-- **A coarea floor is at most the area of an enclosing star-shaped surface of revolution.** -/
theorem IsCoareaFloor.le_revolution {ι : Type*} {ψ : E3 → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor ψ c A) (hψ : Measurable ψ) {e : E3} (he : ‖e‖ = 1) (m : E3)
    {r r' : ℝ → ℝ} (hr' : Continuous r') (hr : ∀ t, HasDerivAt r (r' t) t)
    (hpos : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < r t) (hc : ∀ i, ‖c i - m‖ < r (cosTo e (c i - m)))
    (hcont : ∀ ω : sphere (0 : E3) 1,
      ContinuousAt ψ (m + r ⟪e, (ω : E3)⟫ • (ω : E3))) :
    A ≤ ∫ ω : sphere (0 : E3) 1, ψ (m + r ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4
      * (r ⟪e, (ω : E3)⟫ * √(r ⟪e, (ω : E3)⟫ ^ 2
        + (1 - ⟪e, (ω : E3)⟫ ^ 2) * r' ⟪e, (ω : E3)⟫ ^ 2))
      ∂(volume : Measure E3).toSphere := by
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  have hmem : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω =>
    abs_le.1 (abs_inner_sphere_le he ω)
  set h : ℝ → ℝ := fun t => (r t)⁻¹ with hh
  have hhd : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt h (-r' t / r t ^ 2) t := fun t ht =>
    (hr t).fun_inv (hpos t ht).ne'
  -- bounds on `[-1, 1]`
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hrc.continuousOn.inv₀ fun t ht => (hpos t ht).ne' : ContinuousOn h (Icc (-1) 1))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hr'.neg.continuousOn.div (hrc.pow 2).continuousOn fun t ht =>
      pow_ne_zero 2 (hpos t ht).ne' : ContinuousOn (fun t => -r' t / r t ^ 2) (Icc (-1) 1))
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hrc.continuousOn : ContinuousOn r (Icc (-1) 1))
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h00)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH 0 h00)
  have hL : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |h s - h t| ≤ K * |s - t| :=
    fun s hs t ht => (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hhd z hz).hasDerivWithinAt) hK ht hs
  -- the level function and the density
  set F : E3 → ℝ := fun x => -coneFun h e (x - m) with hF
  have hFlip : LipschitzWith (Real.toNNReal (H + 2 * K)) F := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    rw [Real.dist_eq, hF, neg_sub_neg, abs_sub_comm, dist_eq_norm,
      ← sub_sub_sub_cancel_right x y m]
    exact abs_coneFun_sub_le he hK0 hH hL _ _
  have hFc := hFlip.continuous
  set G : ℝ → ℝ := fun t => √(h t ^ 2 + (1 - t ^ 2) * (-r' t / r t ^ 2) ^ 2) with hG
  have hG0 : ∀ t, 0 ≤ G t := fun t => sqrt_nonneg _
  have hGr : ∀ t ∈ Icc (-1 : ℝ) 1, r t ^ 2 * G t = √(r t ^ 2 + (1 - t ^ 2) * r' t ^ 2) := by
    intro t ht
    have h1 := (hpos t ht).ne'
    rw [hG, ← sqrt_sq (sq_nonneg (r t))]
    simp only
    rw [← sqrt_mul (by positivity)]
    congr 1
    rw [hh, sqrt_sq (sq_nonneg _)]
    field_simp
  have hGc : Continuous fun ω : sphere (0 : E3) 1 => r ⟪e, (ω : E3)⟫ * G ⟪e, (ω : E3)⟫ := by
    have h1 : ContinuousOn (fun t => r t * G t) (Icc (-1) 1) := by
      refine hrc.continuousOn.mul (ContinuousOn.sqrt (((hrc.continuousOn.inv₀ fun t ht =>
        (hpos t ht).ne').pow 2).add ((by fun_prop : ContinuousOn (fun t : ℝ => 1 - t ^ 2)
          (Icc (-1) 1)).mul ((hr'.neg.continuousOn.div (hrc.pow 2).continuousOn fun t ht =>
            pow_ne_zero 2 (hpos t ht).ne').pow 2))))
    exact h1.comp_continuous (by fun_prop) hmem
  have hψc : Continuous fun ω : sphere (0 : E3) 1 => ψ (m + r ⟪e, (ω : E3)⟫ • (ω : E3)) :=
    continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
      (f := fun ω : sphere (0 : E3) 1 => m + r ⟪e, (ω : E3)⟫ • (ω : E3)) (hcont ω)
      (by fun_prop)
  set b : sphere (0 : E3) 1 → ℝ := fun ω => r ⟪e, (ω : E3)⟫ * G ⟪e, (ω : E3)⟫ with hb
  have hb0 : ∀ ω, 0 ≤ b ω := fun ω => mul_nonneg (hpos _ (hmem ω)).le (hG0 _)
  set B : sphere (0 : E3) 1 → ℝ := fun ω => r ⟪e, (ω : E3)⟫ ^ 2
    * ψ (m + r ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4 with hB
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => by positivity
  have hBc : Continuous B := ((hrc.comp (by fun_prop)).pow 2).mul (hψc.pow 4)
  have hi1 : Integrable (fun ω => B ω * b ω) (volume : Measure E3).toSphere :=
    sphere_integrable (hBc.mul hGc)
  have hi2 : Integrable b (volume : Measure E3).toSphere := sphere_integrable hGc
  have hgoal : ∫ ω : sphere (0 : E3) 1, ψ (m + r ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4
      * (r ⟪e, (ω : E3)⟫ * √(r ⟪e, (ω : E3)⟫ ^ 2
        + (1 - ⟪e, (ω : E3)⟫ ^ 2) * r' ⟪e, (ω : E3)⟫ ^ 2))
      ∂(volume : Measure E3).toSphere
      = ∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hB, hb]
    rw [← hGr _ (hmem ω)]
    ring
  rw [hgoal]
  suffices key : ∀ δ : ℝ, 0 < δ → A ≤ ∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere
      + δ * ∫ ω, b ω ∂(volume : Measure E3).toSphere by
    have hlim : Tendsto (fun δ : ℝ => ∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere
        + δ * ∫ ω, b ω ∂(volume : Measure E3).toSphere) (𝓝[>] 0)
        (𝓝 (∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere)) := by
      have hc : Continuous fun δ : ℝ => ∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere
        + δ * ∫ ω, b ω ∂(volume : Measure E3).toSphere := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)
  intro δ hδ
  -- a width on which `ψ` changes little
  set φ : E3 → ℝ := fun y => ψ (m + r (cosTo e y) • y) * √(r (cosTo e y)) with hφ
  have hφs : ∀ ω : sphere (0 : E3) 1, ∀ s : ℝ, 0 < s → φ (0 + s • (ω : E3)) ^ 4
      = r ⟪e, (ω : E3)⟫ ^ 2 * ψ (m + (r ⟪e, (ω : E3)⟫ * s) • (ω : E3)) ^ 4 := by
    intro ω s hs
    simp only [hφ, zero_add, cosTo_smul hs, smul_smul]
    rw [mul_pow, show √(r ⟪e, (ω : E3)⟫) ^ 4 = (√(r ⟪e, (ω : E3)⟫) ^ 2) ^ 2 by ring,
      sq_sqrt (hpos _ (hmem ω)).le]
    ring
  have hφc : ∀ ω : sphere (0 : E3) 1, ContinuousAt φ (0 + (1 : ℝ) • (ω : E3)) := by
    intro ω
    rw [zero_add, one_smul]
    have h0 : ‖(ω : E3)‖ ≠ 0 := by rw [norm_eq_of_mem_sphere ω]; exact one_ne_zero
    have h1 : ContinuousAt (cosTo e) (ω : E3) := by
      unfold cosTo
      exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
    have h2 : cosTo e (ω : E3) = ⟪e, (ω : E3)⟫ := by
      rw [cosTo, norm_eq_of_mem_sphere ω, div_one]
    have h3 : ContinuousAt (fun y => r (cosTo e y)) (ω : E3) :=
      ContinuousAt.comp (f := cosTo e) hrc.continuousAt h1
    have h4 : ContinuousAt (fun y => ψ (m + r (cosTo e y) • y)) (ω : E3) := by
      refine ContinuousAt.comp (f := fun y => m + r (cosTo e y) • y) ?_
        (continuousAt_const.add (h3.smul continuousAt_id))
      simpa only [h2] using hcont ω
    exact h4.mul h3.sqrt
  obtain ⟨η, hη, hclose⟩ := Metric.eventually_nhds_iff.1 (exists_shell_close hδ hφc)
  set ε := η / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hcl : ∀ ω : sphere (0 : E3) 1, ∀ s ∈ Icc (1 : ℝ) (1 + ε),
      s ^ 2 * (r ⟪e, (ω : E3)⟫ ^ 2 * ψ (m + (r ⟪e, (ω : E3)⟫ * s) • (ω : E3)) ^ 4)
        ≤ B ω + δ := by
    intro ω s hs
    have h1 := (hclose (y := s) (by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, half_lt_self hη]) ω).le
    rw [hφs ω s (by linarith [hs.1]), hφs ω 1 one_pos, mul_one] at h1
    simpa [hB] using h1
  -- the test function
  set f := bandCut F (-(1 + ε)) ε with hf
  have hlip : ∃ K, LipschitzWith K f := ⟨_, bandCut_lipschitz hFlip _ hε⟩
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall m (R * (1 + ε))) fun x hx => ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    have h1 := hpos _ (cosTo_mem he (x - m))
    have h2 := (le_abs_self _).trans (hR _ (cosTo_mem he (x - m)))
    have h4 : 1 + ε ≤ coneFun h e (x - m) := by
      rw [coneFun, hh, ← div_eq_mul_inv, le_div_iff₀ h1]
      nlinarith
    have h3 : (F x - -(1 + ε)) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [hF]; linarith) hε.le
    exact max_eq_left ((min_le_right _ _).trans h3)
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := by
    intro i
    have h1 : -1 < F (c i) := by
      have h2 : coneFun h e (c i - m) < 1 := by
        rw [coneFun, hh, ← div_eq_mul_inv, div_lt_one (hpos _ (cosTo_mem he _))]
        exact hc i
      simp only [hF]
      linarith
    filter_upwards [hFc.continuousAt.eventually_const_lt h1] with x hx
    have h3 : 1 ≤ (F x - -(1 + ε)) / ε := (one_le_div hε).2 (by linarith)
    rw [hf, bandCut, min_eq_left h3, max_eq_right zero_le_one]
  -- its energy density
  set Q : E3 → ℝ≥0∞ := {x | coneFun h e (x - m) ∈ Icc 1 (1 + ε)}.indicator
    fun x => ENNReal.ofReal (ψ x ^ 4 * (G (cosTo e (x - m)) / ε)) with hQ
  have hcm : Measurable fun x : E3 => cosTo e (x - m) := by
    unfold cosTo
    fun_prop
  have hGm : Measurable G := by
    have h1 := hrc.measurable
    have h2 := hr'.measurable
    fun_prop
  have hNm : Measurable fun x : E3 => coneFun h e (x - m) := by
    have h1 : Continuous fun x => -F x := hFc.neg
    simpa [hF] using h1.measurable
  have hQm : Measurable Q := by
    have h1 : Measurable fun x : E3 => G (cosTo e (x - m)) := hGm.comp hcm
    exact ((hψ.pow_const 4).mul (h1.div_const ε)).ennreal_ofReal.indicator
      (hNm measurableSet_Icc)
  have hpt : ∀ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≤ Q x := by
    intro x
    have h4 : 0 ≤ ψ x ^ 4 := by positivity
    have h1 := norm_fderiv_bandCut_le hFc (-(1 + ε)) hε x
    by_cases hx : x ∈ {x | F x ∈ Ioc (-(1 + ε)) (-(1 + ε) + ε)}
    · have hx1 : coneFun h e (x - m) ∈ Icc 1 (1 + ε) := by
        have h5 : -(1 + ε) < F x := hx.1
        have h6 : F x ≤ -(1 + ε) + ε := hx.2
        simp only [hF] at h5 h6
        constructor <;> linarith
      have hne : x - m ≠ 0 := by
        intro h0
        rw [h0, coneFun, norm_zero, zero_mul] at hx1
        linarith [hx1.1]
      rw [indicator_of_mem hx] at h1
      rw [hQ, indicator_of_mem (by exact hx1)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h1.trans ?_) h4)
      gcongr
      rw [hF, fderiv_fun_neg, norm_neg]
      exact norm_fderiv_coneFun_le he hne (hhd _ (cosTo_mem he _))
    · rw [indicator_of_notMem hx] at h1
      rw [le_antisymm h1 (norm_nonneg _), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hray : ∀ ω : sphere (0 : E3) 1, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2)
      * Q (m + s • (ω : E3)) ≤ ENNReal.ofReal (B ω * b ω + δ * b ω) := by
    intro ω
    set t := ⟪e, (ω : E3)⟫ with ht
    have hrt : 0 < r t := hpos _ (hmem ω)
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), (Icc (r t) (r t * (1 + ε))).indicator
          (fun _ => ENNReal.ofReal ((B ω + δ) * (G t / ε))) s := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          have hs0 : 0 < s := hs
          have hN : coneFun h e (m + s • (ω : E3) - m) = s / r t := by
            rw [add_sub_cancel_left, coneFun, cosTo_smul hs0, norm_smul,
              norm_eq_of_mem_sphere ω, mul_one, norm_of_nonneg hs0.le, hh, div_eq_mul_inv]
          by_cases hm : s ∈ Icc (r t) (r t * (1 + ε))
          · have hsr : s / r t ∈ Icc (1 : ℝ) (1 + ε) :=
              ⟨(one_le_div hrt).2 hm.1, (div_le_iff₀' hrt).2 hm.2⟩
            have hx1 : m + s • (ω : E3) ∈ {x | coneFun h e (x - m) ∈ Icc 1 (1 + ε)} := by
              rw [mem_ofPred_eq, hN]
              exact hsr
            rw [indicator_of_mem hm, hQ, indicator_of_mem hx1, add_sub_cancel_left,
              cosTo_smul hs0, ← ENNReal.ofReal_mul (sq_nonneg s)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hcl ω _ hsr
            rw [← ht, mul_div_cancel₀ _ hrt.ne'] at h1
            have h2 : (s / r t) ^ 2 * (r t ^ 2 * ψ (m + s • (ω : E3)) ^ 4)
                = s ^ 2 * ψ (m + s • (ω : E3)) ^ 4 := by field_simp
            rw [h2] at h1
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h1 (div_nonneg (hG0 _) hε.le)
          · have hx1 : m + s • (ω : E3) ∉ {x | coneFun h e (x - m) ∈ Icc 1 (1 + ε)} := by
              rw [mem_ofPred_eq, hN]
              exact fun h1 => hm ⟨(one_le_div hrt).1 h1.1, (div_le_iff₀' hrt).1 h1.2⟩
            rw [indicator_of_notMem hm, hQ, indicator_of_notMem hx1, mul_zero]
      _ ≤ ∫⁻ s, (Icc (r t) (r t * (1 + ε))).indicator
          (fun _ => ENNReal.ofReal ((B ω + δ) * (G t / ε))) s := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (B ω * b ω + δ * b ω) := by
          have h1 : 0 ≤ (B ω + δ) * (G t / ε) :=
            mul_nonneg (by linarith [hB0 ω]) (div_nonneg (hG0 _) hε.le)
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            ← ENNReal.ofReal_mul h1]
          congr 1
          simp only [hb, ← ht]
          field_simp
          ring
  have hI0 : 0 ≤ ∫ ω, B ω * b ω ∂(volume : Measure E3).toSphere
      + δ * ∫ ω, b ω ∂(volume : Measure E3).toSphere :=
    add_nonneg (integral_nonneg fun ω => mul_nonneg (hB0 ω) (hb0 ω))
      (mul_nonneg hδ.le (integral_nonneg hb0))
  refine (ENNReal.ofReal_le_ofReal_iff hI0).1 ((hA f hlip hsupp hone).trans
    ((lintegral_mono hpt).trans ?_))
  rw [lintegral_polar m hQm]
  refine (lintegral_mono hray).trans (le_of_eq ?_)
  have hi3 : Integrable (fun ω => B ω * b ω + δ * b ω) (volume : Measure E3).toSphere :=
    hi1.add (hi2.const_mul δ)
  rw [← ofReal_integral_eq_lintegral_ofReal hi3 (Eventually.of_forall fun ω =>
      add_nonneg (mul_nonneg (hB0 ω) (hb0 ω)) (mul_nonneg hδ.le (hb0 ω))),
    integral_add hi1 (hi2.const_mul δ), integral_const_mul]

end Penrose

end
