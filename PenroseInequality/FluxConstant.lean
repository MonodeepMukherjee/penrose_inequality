/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CapacitySum
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Many black holes at any distance: the constant from the exact flux

For Brill–Lindquist data with any number of punctures, any positive masses and **no condition on
the distances**, `enclosingCapacity ≤ (27 √7 / 64) · 16π M²`. As a mass the constant is
`√(27 √7 / 64) < 1.0566`, which improves the `1.1453` of `capacity_penrose_any_distance`. It is
not sharp: Bray's theorem has the constant `1` for these data and is not proved here.

Let `u = ψ - 1` and `S = ∑ α`. The test function is `f = F u` with `F' u` proportional to
`(u - 1 / 2)₊ (1 + u)⁻⁸`, truncated at height `T`. Two facts replace the bound
`|∇u| ≤ ∑ α / r²`.

* `integral_radial_fderiv`: `∫ ∇f · (x - p) / |x - p|³ = -4π` if `f = 1` near `p`. Summed over
  the punctures this gives `∫ F'(u) |∇u|² = 4π S` exactly.
* `excess_le`: `(u - 1 / 2)₊ ≤ ∑ (α / S) (S / r - 1 / 2)₊`, by convexity.

The inequality `2ab ≤ a² + b²` combines them.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-! ### The flux of a test function through all spheres -/

/-- Polar coordinates about `c`, for integrable functions. -/
theorem integral_polar (c : E3) {F : E3 → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ ω : sphere (0 : E3) 1, (∫ s in Set.Ioi (0 : ℝ),
      s ^ 2 * F (c + s • (ω : E3))) ∂(volume : Measure E3).toSphere := by
  have h3 : Module.finrank ℝ E3 - 1 = 2 := by simp
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
  set G : sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => F (c + (p.2 : ℝ) • (p.1 : E3)) with hG
  have hpt : ∀ x : ({0}ᶜ : Set E3), G (homeomorphUnitSphereProd E3 x) = F (c + x) := by
    intro x
    have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [hG, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hF' : Integrable fun x => F (c + x) := hF.comp_add_left c
  have hGi : Integrable G ((volume : Measure E3).toSphere.prod
      (.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have h1 : G ∘ homeomorphUnitSphereProd E3 = (fun x => F (c + x)) ∘ Subtype.val :=
      funext hpt
    rw [h1, ← (MeasurableEmbedding.subtype_coe
      (measurableSet_singleton (0 : E3)).compl).integrable_map_iff, map_comap_subtype_coe
      (measurableSet_singleton (0 : E3)).compl]
    exact hF'.integrableOn
  have he : ∫ x, F (c + x) = ∫ x in ({0}ᶜ : Set E3), F (c + x) := by
    rw [restrict_compl_singleton]
  rw [← integral_add_left_eq_self F c, he,
    ← integral_subtype_comap (measurableSet_singleton (0 : E3)).compl fun x => F (c + x)]
  have h2 := hmp.integral_comp hemb G
  simp only [hpt] at h2
  rw [h2, integral_prod _ hGi, h3]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Measure.volumeIoiPow]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_subtype_comap measurableSet_Ioi fun s : ℝ => s ^ 2 * F (c + s • (ω : E3))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hG, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The radial part of the gradient of `f`, over the squared distance to `p`. -/
noncomputable def radialFlux (f : E3 → ℝ) (p x : E3) : ℝ :=
  fderiv ℝ f x ((‖x - p‖ ^ 3)⁻¹ • (x - p))

theorem measurable_radialFlux (f : E3 → ℝ) (p : E3) : Measurable (radialFlux f p) := by
  have h : Measurable fun x : E3 => (‖x - p‖ ^ 3)⁻¹ • (x - p) := by fun_prop
  exact (ContinuousLinearMap.measurable_apply₂ (E := E3) (F := ℝ)).comp
    ((measurable_fderiv ℝ f).prodMk h)

theorem integrable_radialFlux {f : E3 → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hs : HasCompactSupport f) {p : E3} (hp : ∀ᶠ x in 𝓝 p, f x = 1) :
    Integrable (radialFlux f p) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hp
  have hzero : ∀ x ∈ ball p ε, fderiv ℝ f x = 0 := fun x hx => by
    have : f =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hball y hy
    rw [this.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have hb : ∀ x, ‖radialFlux f p x‖ ≤ K * (ε ^ 2)⁻¹ := by
    intro x
    by_cases hx : x ∈ ball p ε
    · rw [radialFlux, hzero x hx, zero_apply, norm_zero]
      positivity
    · have hx' : ε ≤ ‖x - p‖ := by simpa [dist_eq_norm] using hx
      have h0 : 0 < ‖x - p‖ := hε.trans_le hx'
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 : ‖(‖x - p‖ ^ 3)⁻¹ • (x - p)‖ = (‖x - p‖ ^ 2)⁻¹ := by
        rw [norm_smul, norm_of_nonneg (by positivity)]
        field_simp
      rw [h1]
      have := norm_fderiv_le_of_lipschitz ℝ hf (x₀ := x)
      gcongr
  have hsupp : Function.support (radialFlux f p) ⊆ tsupport f := fun x hx => by
    refine support_fderiv_subset ℝ fun h => hx ?_
    rw [radialFlux, h, zero_apply]
  have hon : IntegrableOn (radialFlux f p) (tsupport f) :=
    Measure.integrableOn_of_bounded hs.isCompact.measure_lt_top.ne
      (measurable_radialFlux f p).aestronglyMeasurable (Eventually.of_forall hb)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).1 hon

/-- **The exact flux.** If `f` is Lipschitz with compact support and `1` near `p`, then
`∫ ∇f · (x - p) / |x - p|³ = -4π`. -/
theorem integral_radial_fderiv {f : E3 → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hs : HasCompactSupport f) {p : E3} (hp : ∀ᶠ x in 𝓝 p, f x = 1) :
    ∫ x, radialFlux f p x = -(4 * π) := by
  rw [integral_polar p (integrable_radialFlux hf hs hp)]
  obtain ⟨R, hR⟩ := (hs.isCompact.isBounded).subset_closedBall p
  have key : ∀ᵐ ω : sphere (0 : E3) 1 ∂(volume : Measure E3).toSphere,
      ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * radialFlux f p (p + s • (ω : E3)) = -1 := by
    filter_upwards [ae_ray_differentiableAt hf p] with ω hω
    have hn : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω
    have hray : LipschitzWith 1 fun s : ℝ => p + s • (ω : E3) :=
      LipschitzWith.of_dist_le_mul fun s t => by
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, NNReal.coe_one,
          one_mul, dist_eq_norm]
    set g : ℝ → ℝ := f ∘ fun s : ℝ => p + s • (ω : E3) with hg
    have hfar : ∀ s, max R 0 < s → g s = 0 := by
      intro s hs1
      change f (p + s • (ω : E3)) = 0
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have h := hR hmem
      rw [mem_closedBall, dist_self_add_left, norm_smul, hn, mul_one,
        norm_of_nonneg ((le_max_right R 0).trans hs1.le)] at h
      linarith [le_max_left R 0]
    have h1 : ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * radialFlux f p (p + s • (ω : E3))
        = ∫ s in Set.Ioi (0 : ℝ), deriv g s := by
      refine integral_congr_ae ?_
      filter_upwards [hω, ae_restrict_mem measurableSet_Ioi] with s hd hs0
      have hs0 : 0 < s := hs0
      have hline : HasDerivAt (fun s : ℝ => p + s • (ω : E3)) (ω : E3) s := by
        simpa using ((hasDerivAt_id s).smul_const (ω : E3)).const_add p
      have hder : deriv g s = fderiv ℝ f (p + s • (ω : E3)) (ω : E3) :=
        (hd.hasFDerivAt.comp_hasDerivAt s hline).deriv
      rw [hder, radialFlux, add_sub_cancel_left, norm_smul, hn, mul_one,
        norm_of_nonneg hs0.le, smul_smul, map_smul, smul_eq_mul]
      field_simp
    have hM : (0 : ℝ) ≤ max R 0 + 1 := by positivity
    have h2 : ∫ s in Set.Ioi (0 : ℝ), deriv g s = ∫ s in Set.Ioc 0 (max R 0 + 1), deriv g s := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioc_subset_Ioi_self fun s hs1 => ?_
      have hs2 : max R 0 < s := by
        by_contra! h
        exact hs1.2 ⟨hs1.1, by linarith⟩
      have : g =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds hs2] with t ht using hfar t ht
      rw [this.deriv_eq, deriv_const]
    have h3 := ((hf.comp hray).lipschitzOnWith
      (s := uIcc 0 (max R 0 + 1))).absolutelyContinuousOnInterval |>.integral_deriv_eq_sub
    rw [h1, h2, ← intervalIntegral.integral_of_le hM]
    refine h3.trans ?_
    have h4 : g 0 = 1 := by simpa [hg] using hp.self_of_nhds
    change g (max R 0 + 1) - g 0 = -1
    rw [hfar _ (by linarith), h4]
    norm_num
  rw [integral_congr_ae key, integral_const, sphere_measure_univ, smul_eq_mul]
  ring

/-! ### The convex kernel -/

/-- The kernel `S / r - 1 / 2`, cut off where it becomes negative, at `r = 2 S`. -/
noncomputable def excessKernel (S r : ℝ) : ℝ := max 0 (S / r - 1 / 2)

theorem excessKernel_nonneg (S r : ℝ) : 0 ≤ excessKernel S r := le_max_left _ _

theorem sq_mul_excessKernel {S r : ℝ} (hr : 0 < r) :
    r ^ 2 * excessKernel S r
      = (Ioc 0 (2 * S)).indicator (fun y => S * y - 1 / 2 * y ^ 2) r := by
  have h : S / r - 1 / 2 = (2 * S - r) / (2 * r) := by
    field_simp
  by_cases hrS : r ≤ 2 * S
  · rw [indicator_of_mem (show r ∈ Ioc 0 (2 * S) from ⟨hr, hrS⟩), excessKernel, max_eq_right]
    · field_simp
    · rw [h]
      exact div_nonneg (by linarith) (by positivity)
  · rw [indicator_of_notMem (fun h' : r ∈ Ioc 0 (2 * S) => hrS h'.2), excessKernel, max_eq_left,
      mul_zero]
    rw [h]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem integrable_excessKernel (S : ℝ) (c : E3) :
    Integrable (fun x : E3 => excessKernel S ‖x - c‖) := by
  have h : Integrable (fun x : E3 => excessKernel S ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := excessKernel S)]
    have : IntegrableOn (fun r => r ^ 2 * excessKernel S r) (Ioi 0) := by
      rw [integrableOn_congr_fun (fun r hr => sq_mul_excessKernel hr) measurableSet_Ioi]
      refine Integrable.integrableOn ?_
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    simpa using this
  exact h.comp_sub_right c

theorem integral_excessKernel {S : ℝ} (hS : 0 < S) (c : E3) :
    ∫ x : E3, excessKernel S ‖x - c‖ = 8 / 3 * π * S ^ 3 := by
  have h1 := sphere_measure_univ
  rw [Measure.toSphere_real_apply_univ] at h1
  rw [integral_sub_right_eq_self (fun x : E3 => excessKernel S ‖x‖) c,
    integral_fun_norm_addHaar (volume : Measure E3) (excessKernel S), nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, h1]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Nat.add_one_sub_one]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ 2 * excessKernel S r = 2 / 3 * S ^ 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => sq_mul_excessKernel hr),
      setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le (by positivity)]
    have hd : ∀ x ∈ uIcc 0 (2 * S), HasDerivAt (fun y => S / 2 * y ^ 2 - 1 / 6 * y ^ 3)
        (S * x - 1 / 2 * x ^ 2) x := by
      intro x _
      refine (((hasDerivAt_pow 2 x).const_mul _).sub
        ((hasDerivAt_pow 3 x).const_mul _)).congr_deriv ?_
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  rw [h2]
  ring

/-- Convexity of `(u - 1 / 2)₊`: the potential is an average of the `S / r`. -/
theorem excess_le {α r : ι → ℝ} (hα : ∀ i, 0 < α i) (hS : 0 < ∑ k, α k) :
    ∑ i, α i / r i - 1 / 2 ≤ ∑ i, α i / (∑ k, α k) * excessKernel (∑ k, α k) (r i) := by
  set S := ∑ k, α k with hSdef
  have h1 : ∑ i, α i / S * (S / r i - 1 / 2) ≤ ∑ i, α i / S * excessKernel S (r i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _)
      (div_nonneg (hα i).le hS.le)
  have h2 : ∑ i, α i / S * (S / r i - 1 / 2) = ∑ i, α i / r i - 1 / 2 := by
    have h3 : ∑ i, α i / S = 1 := by rw [← sum_div, ← hSdef, div_self hS.ne']
    calc _ = ∑ i, (α i / r i - α i / S * (1 / 2)) :=
          sum_congr rfl fun i _ => by field_simp
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, h3, one_mul]
  linarith

/-! ### The height function -/

/-- `(u - 1 / 2) (1 + u)⁻⁸`, the derivative of the height function. -/
noncomputable def fluxSlope (u : ℝ) : ℝ := (u - 1 / 2) / (1 + u) ^ 8

/-- The integral of `fluxSlope` from `1 / 2` to `u`. Its limit is `32 / 15309`. -/
noncomputable def fluxHeight (u : ℝ) : ℝ :=
  32 / 15309 - (1 / 6 * ((1 + u)⁻¹) ^ 6 - 3 / 14 * ((1 + u)⁻¹) ^ 7)

theorem fluxHeight_half : fluxHeight (1 / 2) = 0 := by norm_num [fluxHeight]

theorem hasDerivAt_fluxHeight {u : ℝ} (hu : 0 < 1 + u) :
    HasDerivAt fluxHeight (fluxSlope u) u := by
  have h2 := ((hasDerivAt_id' u).const_add 1).fun_inv hu.ne'
  refine ((((h2.fun_pow 6).const_mul (1 / 6)).sub
    ((h2.fun_pow 7).const_mul (3 / 14))).const_sub (32 / 15309)).congr_deriv ?_
  rw [fluxSlope]
  push_cast
  field_simp
  ring

theorem fluxSlope_nonneg {u : ℝ} (hu : 1 / 2 ≤ u) : 0 ≤ fluxSlope u :=
  div_nonneg (by linarith) (pow_nonneg (by linarith) _)

theorem fluxSlope_le_one {u : ℝ} (hu : 1 / 2 ≤ u) : fluxSlope u ≤ 1 := by
  have h1 : 1 + u ≤ (1 + u) ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem fluxHeight_strictMonoOn : StrictMonoOn fluxHeight (Ici (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun u hu => ?_) fun u hu => ?_
  · have hu' : 1 / 2 ≤ u := hu
    exact (hasDerivAt_fluxHeight (by linarith)).continuousAt.continuousWithinAt
  · rw [interior_Ici] at hu
    have hu' : 1 / 2 < u := hu
    rw [(hasDerivAt_fluxHeight (by linarith)).deriv]
    exact div_pos (by linarith) (pow_pos (by linarith) _)

theorem fluxHeight_pos {T : ℝ} (hT : 1 / 2 < T) : 0 < fluxHeight T := by
  rw [← fluxHeight_half]
  exact fluxHeight_strictMonoOn self_mem_Ici hT.le hT

theorem fluxHeight_mono {s t : ℝ} (hs : 1 / 2 ≤ s) (hst : s ≤ t) :
    fluxHeight s ≤ fluxHeight t :=
  fluxHeight_strictMonoOn.monotoneOn hs (hs.trans hst) hst

theorem abs_fluxHeight_sub_le {s t : ℝ} (hs : 1 / 2 ≤ s) (ht : 1 / 2 ≤ t) :
    |fluxHeight s - fluxHeight t| ≤ |s - t| := by
  have h := (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (f := fluxHeight) (f' := fluxSlope) (x := t) (y := s)
    (fun u hu => (hasDerivAt_fluxHeight
      (by linarith [show 1 / 2 ≤ u from hu])).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_nonneg (fluxSlope_nonneg hu)]
      exact fluxSlope_le_one hu) ht hs
  simpa using h

theorem tendsto_fluxHeight : Tendsto fluxHeight atTop (𝓝 (32 / 15309)) := by
  have h1 : Tendsto (fun u : ℝ => (1 + u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)
  have h2 := (((h1.pow 6).const_mul (1 / 6)).sub
    ((h1.pow 7).const_mul (3 / 14))).const_sub (32 / 15309)
  norm_num only [mul_zero, sub_zero] at h2
  exact h2

/-! ### The test function -/

/-- The test function: `0` where the potential is at most `1 / 2`, `1` where it is at least
`T`, and a normalized `fluxHeight` of the potential in between. -/
noncomputable def fluxTestFun (α : ι → ℝ) (c : ι → E3) (T : ℝ) (x : E3) : ℝ :=
  fluxHeight (min T (max (1 / 2) (cutPotential α c T x))) / fluxHeight T

section

variable {α : ι → ℝ} {c : ι → E3} {T : ℝ}

theorem fluxTestFun_nonneg (hT : 1 / 2 < T) (x : E3) : 0 ≤ fluxTestFun α c T x := by
  refine div_nonneg ?_ (fluxHeight_pos hT).le
  rw [← fluxHeight_half]
  exact fluxHeight_mono le_rfl (le_min hT.le (le_max_left _ _))

theorem fluxTestFun_le_one (hT : 1 / 2 < T) (x : E3) : fluxTestFun α c T x ≤ 1 := by
  refine (div_le_one (fluxHeight_pos hT)).2 (fluxHeight_mono ?_ (min_le_left _ _))
  exact le_min hT.le (le_max_left _ _)

theorem fluxTestFun_eq_zero (hT : 1 / 2 < T) {x : E3} (h : cutPotential α c T x ≤ 1 / 2) :
    fluxTestFun α c T x = 0 := by
  rw [fluxTestFun, max_eq_left h, min_eq_right hT.le, fluxHeight_half, zero_div]

theorem fluxTestFun_eq_one (hT : 1 / 2 < T) {x : E3} (h : T ≤ cutPotential α c T x) :
    fluxTestFun α c T x = 1 := by
  rw [fluxTestFun, min_eq_left (h.trans (le_max_right _ _)), div_self (fluxHeight_pos hT).ne']

theorem fluxTestFun_lipschitz (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) :
    ∃ K, LipschitzWith K (fluxTestFun α c T) := by
  obtain ⟨K, hK⟩ := cutPotential_lipschitz (c := c) hα (by linarith : 0 < T)
  have hp := fluxHeight_pos hT
  refine ⟨_, LipschitzWith.of_dist_le' (K := K / fluxHeight T) fun x y => ?_⟩
  have h0 : ∀ z, 1 / 2 ≤ min T (max (1 / 2) (cutPotential α c T z)) := fun z =>
    le_min hT.le (le_max_left _ _)
  have h1 := ((hK.const_max (1 / 2)).const_min T).dist_le_mul x y
  rw [Real.dist_eq] at h1
  rw [Real.dist_eq, fluxTestFun, fluxTestFun, ← sub_div, abs_div, abs_of_pos hp,
    div_mul_eq_mul_div]
  gcongr
  exact (abs_fluxHeight_sub_le (h0 x) (h0 y)).trans h1

theorem fluxTestFun_hasCompactSupport (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T)
    (hS : 0 < ∑ k, α k) : HasCompactSupport (fluxTestFun α c T) := by
  refine HasCompactSupport.intro
    (isCompact_iUnion fun i => isCompact_closedBall (c i) (2 * ∑ k, α k)) fun x hx => ?_
  refine fluxTestFun_eq_zero hT ?_
  simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm] at hx
  calc cutPotential α c T x ≤ ∑ i, α i / (2 * ∑ k, α k) := by
        refine sum_le_sum fun i _ => ?_
        have := (hα i).le
        gcongr
        exact (hx i).le.trans (le_max_left _ _)
    _ = 1 / 2 := by
        rw [← sum_div]
        field_simp

/-- Within `α i / T` of a puncture the cut potential is at least `T`. -/
theorem le_cutPotential (hα : ∀ i, 0 < α i) (hT : 0 < T) {i : ι} {x : E3}
    (hx : ‖x - c i‖ ≤ α i / T) : T ≤ cutPotential α c T x := by
  have h1 : α i / max ‖x - c i‖ (α i / T) = T := by
    rw [max_eq_right hx]
    have := (hα i).ne'
    field_simp
  have h2 := single_le_sum (f := fun j => α j / max ‖x - c j‖ (α j / T))
    (fun j _ => div_nonneg (hα j).le ((norm_nonneg _).trans (le_max_left _ _)))
    (Finset.mem_univ i)
  simp only [h1] at h2
  exact h2

theorem fluxTestFun_eventually_eq_one (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) (i : ι) :
    ∀ᶠ x in 𝓝 (c i), fluxTestFun α c T x = 1 := by
  have hT0 : 0 < T := by linarith
  filter_upwards [ball_mem_nhds (c i) (div_pos (hα i) hT0)] with x hx
  rw [mem_ball, dist_eq_norm] at hx
  exact fluxTestFun_eq_one hT (le_cutPotential hα hT0 hx.le)

/-- The field `∑ α (x - c) / |x - c|³`, which is minus the gradient of the potential. -/
noncomputable def coulombField (α : ι → ℝ) (c : ι → E3) (x : E3) : E3 :=
  ∑ i, α i • (‖x - c i‖ ^ 3)⁻¹ • (x - c i)

theorem hasFDerivAt_potential {x : E3} (hx : ∀ i, x - c i ≠ 0) :
    HasFDerivAt (fun y => ∑ i, α i / ‖y - c i‖) (-innerSL ℝ (coulombField α c x)) x := by
  have h : ∀ i, HasFDerivAt (fun y => α i / ‖y - c i‖)
      (-innerSL ℝ (α i • (‖x - c i‖ ^ 3)⁻¹ • (x - c i))) x := by
    intro i
    have h0 : 0 < ‖x - c i‖ := norm_pos_iff.2 (hx i)
    have h1 : HasFDerivAt (fun y : E3 => ‖y - c i‖ ^ 2) (2 • innerSL ℝ (x - c i)) x := by
      have h2 := (hasStrictFDerivAt_norm_sq (x - c i)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const (c i))
      rwa [ContinuousLinearMap.comp_id] at h2
    have h2 := (h1.sqrt (by positivity))
    simp only [sqrt_sq (norm_nonneg _)] at h2
    have h3 := ((hasDerivAt_inv h0.ne').const_mul (α i)).comp_hasFDerivAt x h2
    refine h3.congr_fderiv ?_
    ext v
    simp
    field_simp
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).congr_fderiv ?_
  rw [coulombField, map_sum, sum_neg_distrib]

/-- The pointwise estimate: `2ab ≤ a² + b²` splits `ψ⁴ |∇f|` into the excess of the potential
over `1 / 2` and the flux term `F'(u) |∇u|²`. -/
theorem flux_weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T) (hS : 0 < ∑ k, α k)
    {l : ℝ} (hl : 0 < l) (x : E3) :
    brillLindquist α c x ^ 4 * ‖fderiv ℝ (fluxTestFun α c T) x‖
      ≤ l / (2 * fluxHeight T) *
          ∑ i, α i / (∑ k, α k) * excessKernel (∑ k, α k) ‖x - c i‖
        + 1 / (2 * l) * ∑ i, α i * -radialFlux (fluxTestFun α c T) (c i) x := by
  have hT0 : 0 < T := by linarith
  have hp := fluxHeight_pos hT
  have hR : 0 ≤ l / (2 * fluxHeight T) *
      ∑ i, α i / (∑ k, α k) * excessKernel (∑ k, α k) ‖x - c i‖ :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (hα i).le hS.le) (excessKernel_nonneg _ _))
  have hflat : fderiv ℝ (fluxTestFun α c T) x = 0 →
      brillLindquist α c x ^ 4 * ‖fderiv ℝ (fluxTestFun α c T) x‖
      ≤ l / (2 * fluxHeight T) *
          ∑ i, α i / (∑ k, α k) * excessKernel (∑ k, α k) ‖x - c i‖
        + 1 / (2 * l) * ∑ i, α i * -radialFlux (fluxTestFun α c T) (c i) x := fun h => by
    simpa [radialFlux, h] using hR
  rcases le_or_gt (cutPotential α c T x) (1 / 2) with h | h
  · have hmin : IsLocalMin (fluxTestFun α c T) x := Eventually.of_forall fun y => by
      rw [fluxTestFun_eq_zero hT h]
      exact fluxTestFun_nonneg hT y
    exact hflat hmin.fderiv_eq_zero
  rcases le_or_gt T (cutPotential α c T x) with h' | h'
  · have hmax : IsLocalMax (fluxTestFun α c T) x := Eventually.of_forall fun y => by
      rw [fluxTestFun_eq_one hT h']
      exact fluxTestFun_le_one hT y
    exact hflat hmax.fderiv_eq_zero
  have hfar : ∀ i, α i / T < ‖x - c i‖ := fun i => by
    by_contra! hle
    exact absurd h' (not_lt.2 (le_cutPotential hα hT0 hle))
  have hne : ∀ i, x - c i ≠ 0 := fun i =>
    norm_pos_iff.1 ((div_pos (hα i) hT0).trans (hfar i))
  set u : E3 → ℝ := fun y => ∑ i, α i / ‖y - c i‖ with hu
  have hcut : ∀ᶠ y in 𝓝 x, cutPotential α c T y = u y := by
    have : ∀ᶠ y in 𝓝 x, ∀ i, α i / T < ‖y - c i‖ := eventually_all.2 fun i =>
      (Continuous.tendsto (f := fun y : E3 => ‖y - c i‖) (by fun_prop) x).eventually_const_lt
        (hfar i)
    filter_upwards [this] with y hy
    exact sum_congr rfl fun i _ => by rw [max_eq_left (hy i).le]
  have hux : cutPotential α c T x = u x := hcut.self_of_nhds
  have hL : HasFDerivAt u (-innerSL ℝ (coulombField α c x)) x := hasFDerivAt_potential hne
  rw [hux] at h h'
  have h1u : 0 < 1 + u x := by linarith
  have heq : fluxTestFun α c T =ᶠ[𝓝 x] fun y => fluxHeight (u y) / fluxHeight T := by
    filter_upwards [hcut, hL.continuousAt.eventually_const_lt h,
      hL.continuousAt.eventually_lt_const h'] with y h1 h2 h3
    rw [fluxTestFun, h1, max_eq_right h2.le, min_eq_right h3.le]
  have hd := (hasDerivAt_fluxHeight h1u).div_const (fluxHeight T)
  have hf := (hd.comp_hasFDerivAt x hL).congr_of_eventuallyEq heq
  have hψ : brillLindquist α c x = 1 + u x := rfl
  have hs := fluxSlope_nonneg h.le
  set g := ‖coulombField α c x‖ with hg
  have hfl : ∑ i, α i * -radialFlux (fluxTestFun α c T) (c i) x
      = fluxSlope (u x) / fluxHeight T * g ^ 2 := by
    have h1 : ∑ i, α i * -radialFlux (fluxTestFun α c T) (c i) x
        = -fderiv ℝ (fluxTestFun α c T) x (coulombField α c x) := by
      rw [coulombField, map_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, radialFlux, mul_neg]
    rw [h1, hf.fderiv]
    simp [hg]
  have hex : u x - 1 / 2 ≤ ∑ i, α i / (∑ k, α k) * excessKernel (∑ k, α k) ‖x - c i‖ :=
    excess_le hα hS
  rw [hfl, hf.fderiv, norm_smul, norm_neg, innerSL_apply_norm, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), hψ, ← hg]
  have hv : fluxSlope (u x) = (u x - 1 / 2) * (((1 + u x) ^ 4)⁻¹) ^ 2 := by
    rw [fluxSlope, div_eq_mul_inv, inv_pow, ← pow_mul]
  set v := ((1 + u x) ^ 4)⁻¹ with hvdef
  have hv1 : (1 + u x) ^ 4 * v = 1 := mul_inv_cancel₀ (by positivity)
  have hq : 0 ≤ u x - 1 / 2 := by linarith
  calc (1 + u x) ^ 4 * (fluxSlope (u x) / fluxHeight T * g)
      = ((1 + u x) ^ 4 * v) * ((u x - 1 / 2) * (v * g)) / fluxHeight T := by rw [hv]; ring
    _ = (u x - 1 / 2) / fluxHeight T * (v * g) := by rw [hv1]; ring
    _ ≤ (u x - 1 / 2) / fluxHeight T * (l / 2 + 1 / (2 * l) * (v * g) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : l / 2 + 1 / (2 * l) * (v * g) ^ 2 - v * g = (l - v * g) ^ 2 / (2 * l) := by
          field_simp
          ring
        have h2 : 0 ≤ (l - v * g) ^ 2 / (2 * l) := by positivity
        linarith
    _ = l / (2 * fluxHeight T) * (u x - 1 / 2)
          + 1 / (2 * l) * (fluxSlope (u x) / fluxHeight T * g ^ 2) := by
        rw [hv]
        field_simp
    _ ≤ _ := by gcongr

theorem flux_lintegral_weighted_gradient_le (hα : ∀ i, 0 < α i) (hT : 1 / 2 < T)
    (hS : 0 < ∑ k, α k) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, ENNReal.ofReal (brillLindquist α c x ^ 4 * ‖fderiv ℝ (fluxTestFun α c T) x‖)
      ≤ ENNReal.ofReal (l / (2 * fluxHeight T) * (8 / 3 * π * (∑ k, α k) ^ 3)
        + 1 / (2 * l) * (4 * π * ∑ k, α k)) := by
  obtain ⟨K, hK⟩ := fluxTestFun_lipschitz (c := c) hα hT
  have hs := fluxTestFun_hasCompactSupport (c := c) hα hT hS
  have h1 := fluxTestFun_eventually_eq_one (c := c) hα hT
  have hi1 : ∀ i, Integrable fun x : E3 =>
      α i / (∑ k, α k) * excessKernel (∑ k, α k) ‖x - c i‖ := fun i =>
    (integrable_excessKernel _ (c i)).const_mul _
  have hi2 : ∀ i, Integrable fun x : E3 => α i * -radialFlux (fluxTestFun α c T) (c i) x :=
    fun i => (integrable_radialFlux hK hs (h1 i)).neg.const_mul _
  have hj1 := (integrable_finsetSum Finset.univ fun i _ => hi1 i).const_mul
    (l / (2 * fluxHeight T))
  have hj2 := (integrable_finsetSum Finset.univ fun i _ => hi2 i).const_mul (1 / (2 * l))
  have hj := hj1.add hj2
  have hval := integral_add hj1 hj2
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hi1 i,
    integral_finsetSum _ fun i _ => hi2 i] at hval
  simp only [integral_const_mul, integral_neg, integral_excessKernel hS,
    integral_radial_fderiv hK hs (h1 _), neg_neg] at hval
  rw [← sum_mul, ← sum_mul, ← sum_div, div_self hS.ne', one_mul,
    mul_comm (∑ k, α k) (4 * π)] at hval
  have hnn : ∀ x, 0 ≤ brillLindquist α c x ^ 4 * ‖fderiv ℝ (fluxTestFun α c T) x‖ :=
    fun x => by positivity
  rw [← hval]
  refine le_of_le_of_eq ?_ (ofReal_integral_eq_lintegral_ofReal hj
    (Eventually.of_forall fun x =>
      (hnn x).trans (flux_weighted_gradient_le hα hT hS hl x))).symm
  exact lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (flux_weighted_gradient_le hα hT hS hl x)

end

/-! ### The theorem -/

/-- **Upper bound for the capacity at any distance**, with `M = 2 ∑ α`:
`enclosingCapacity ≤ (27 √7 / 64) · 16π M²`. The constant is not sharp. -/
theorem enclosingCapacity_le_flux [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → E3) :
    enclosingCapacity (brillLindquist α c) c
      ≤ ENNReal.ofReal (27 * √7 / 64 * (16 * π * (2 * ∑ i, α i) ^ 2)) := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  have h7 : 0 < √7 := by positivity
  have h77 : √7 ^ 2 = 7 := sq_sqrt (by norm_num)
  set l := 4 / (27 * √7 * S) with hldef
  have hl : 0 < l := by positivity
  have hlim : Tendsto (fun T => ENNReal.ofReal (l / (2 * fluxHeight T) * (8 / 3 * π * S ^ 3)
      + 1 / (2 * l) * (4 * π * S))) atTop
      (𝓝 (ENNReal.ofReal (27 * √7 / 64 * (16 * π * (2 * S) ^ 2)))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h := (((tendsto_const_nhds (x := l)).div (tendsto_fluxHeight.const_mul 2)
      (by norm_num)).mul_const
      (8 / 3 * π * S ^ 3)).add_const (1 / (2 * l) * (4 * π * S))
    refine h.trans_eq (congrArg 𝓝 ?_)
    rw [hldef]
    field_simp
    rw [h77]
    ring
  refine ge_of_tendsto hlim ((eventually_gt_atTop (1 / 2)).mono fun T hT => ?_)
  refine le_trans ?_ (flux_lintegral_weighted_gradient_le (c := c) hα hT hS hl)
  exact iInf_le_of_le _ <| iInf_le_of_le (fluxTestFun_lipschitz hα hT) <|
    iInf_le_of_le (fluxTestFun_hasCompactSupport hα hT hS) <|
    iInf_le_of_le (fluxTestFun_eventually_eq_one hα hT) le_rfl

/-- The same bound as a mass, for any number of black holes at any distance:
`penroseMass C ≤ √(27 √7 / 64) M` with `M = 2 ∑ α`. The constant is not sharp: this is weaker
than Bray's theorem. -/
theorem capacity_penrose_flux [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ √(27 * √7 / 64) * (2 * ∑ i, α i) := by
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [penroseMass_le_iff (by positivity), mul_pow, sq_sqrt (by positivity)]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (enclosingCapacity_le_flux hα c)).trans_eq ?_
  ring

/-- The same bound for every area `A` below all the test integrals. -/
theorem brillLindquist_penrose_flux [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {A M : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(27 * √7 / 64) * M := by
  have : (Bornology.cobounded E3).NeBot := inferInstance
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have h1 : ENNReal.ofReal A ≤ enclosingCapacity (brillLindquist α c) c :=
    le_iInf fun f => le_iInf fun h1 => le_iInf fun h2 => le_iInf fun h3 => hA f h1 h2 h3
  rw [hM']
  exact (penroseMass_mono ((ENNReal.ofReal_le_iff_le_toReal (enclosingCapacity_ne_top hα)).1
    h1)).trans (capacity_penrose_flux hα)

/-- The constant is below `1.0566`. -/
theorem flux_constant_lt : √(27 * √7 / 64) < 1.0566 := by
  have h : √7 < 2.6458 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  rw [sqrt_lt' (by norm_num)]
  norm_num at h ⊢
  linarith

end Penrose.Area

end
