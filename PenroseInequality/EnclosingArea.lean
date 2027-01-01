/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.OuterContent
public import PenroseInequality.AnyDistance
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The least enclosing area, and the coarea floor proved for it

The least area enclosing the punctures is defined here as the infimum of the outer Minkowski
content, with weight `ψ⁴`, over compact sets that contain a neighbourhood of every puncture.
We prove that it is finite and that it satisfies `IsCoareaFloor`, which the area bounds in
`AnyDistance`, `NearSharp` and `Punctures` take as a hypothesis.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ι : Type*}

/-- Infimum of the weighted content over compact neighbourhoods of the punctures. -/
noncomputable def enclosingContent (w : E3 → ℝ≥0∞) (c : ι → E3) : ℝ≥0∞ :=
  ⨅ (K : Set E3) (_ : IsCompact K ∧ ∀ i, K ∈ 𝓝 (c i)), outerContent w K

/-- The area density `ψ⁴` of the metric `ψ⁴ δ`. -/
noncomputable def areaWeight (ψ : E3 → ℝ) (x : E3) : ℝ≥0∞ := ENNReal.ofReal (ψ x ^ 4)

/-- **The least area enclosing the punctures** in the metric `ψ⁴ δ`. -/
noncomputable def enclosingArea (ψ : E3 → ℝ) (c : ι → E3) : ℝ :=
  (enclosingContent (areaWeight ψ) c).toReal

/-- The weight has finite integral over compact sets that avoid the punctures. -/
def FiniteAwayFrom (w : E3 → ℝ≥0∞) (c : ι → E3) : Prop :=
  ∀ C : Set E3, IsCompact C → (∀ i, c i ∉ C) → ∫⁻ x in C, w x ≠ ∞

section

variable {w : E3 → ℝ≥0∞} {g : E3 → ℝ} {c : ι → E3}

/-- Pointwise limit of the difference quotients. -/
theorem limsup_quotient_le {x : E3} (hwt : w x ≠ ∞) (hx : DifferentiableAt ℝ g x) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝[>] 0)) :
    limsup (fun n => w x * ENNReal.ofReal (ballSup g (u n) x - g x) / ENNReal.ofReal (u n))
      atTop ≤ w x * ENNReal.ofReal ‖fderiv ℝ g x‖ := by
  have h1 : ∀ ε : ℝ, 0 < ε →
      limsup (fun n => w x * ENNReal.ofReal (ballSup g (u n) x - g x) / ENNReal.ofReal (u n))
        atTop ≤ w x * ENNReal.ofReal (‖fderiv ℝ g x‖ + ε) := by
    intro ε hε
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hu.eventually (eventually_ballSup_sub_le hx hε)] with n hn
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
  have h2 : Tendsto (fun ε : ℝ => w x * ENNReal.ofReal (‖fderiv ℝ g x‖ + ε)) (𝓝[>] 0)
      (𝓝 (w x * ENNReal.ofReal (‖fderiv ℝ g x‖ + 0))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hwt)
    exact ((ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto
      0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono h1)

/-- Reverse Fatou: the difference quotients give at most `∫ w |∇g|`. -/
theorem liminf_quotient_le (hw : Measurable w) (hwt : ∀ x, w x ≠ ∞) {L : ℝ≥0}
    (hL : LipschitzWith L g) {C : Set E3} (hCm : MeasurableSet C) (hC : ∫⁻ x in C, w x ≠ ∞)
    (hout : ∀ x ∉ C, ∀ h : ℝ, 0 < h → h ≤ 1 → ballSup g h x ≤ g x) :
    liminf (fun h : ℝ =>
      (∫⁻ x, w x * ENNReal.ofReal (ballSup g h x - g x)) / ENNReal.ofReal h) (𝓝[>] 0)
      ≤ ∫⁻ x, w x * ENNReal.ofReal ‖fderiv ℝ g x‖ := by
  have hg := hL.continuous
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hudef
  have hu0 : ∀ n, 0 < u n := fun n => by simp only [hudef]; positivity
  have hu1 : ∀ n, u n ≤ 1 := fun n => by
    simp only [hudef]
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  have hu : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hu0⟩
  have hqm : ∀ h : ℝ, Measurable fun x => w x * ENNReal.ofReal (ballSup g h x - g x) :=
    fun h => hw.mul ((ballSup_continuous hg).sub hg).measurable.ennreal_ofReal
  have hfin : ∫⁻ x, C.indicator (fun x => w x * L) x ≠ ∞ := by
    rw [lintegral_indicator hCm, lintegral_mul_const _ hw]
    exact ENNReal.mul_ne_top hC ENNReal.coe_ne_top
  refine hu.liminf_le_liminf_comp.trans ((liminf_le_limsup).trans ?_)
  have h1 : ∀ n, (∫⁻ x, w x * ENNReal.ofReal (ballSup g (u n) x - g x)) / ENNReal.ofReal (u n)
      = ∫⁻ x, w x * ENNReal.ofReal (ballSup g (u n) x - g x) / ENNReal.ofReal (u n) := by
    intro n
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hqm _)]
  simp only [Function.comp_def, h1]
  refine (limsup_lintegral_le _ (fun n => (hqm _).div_const _)
    (fun n => Eventually.of_forall fun x => ?_) hfin).trans ?_
  · by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
      gcongr
      rw [sub_le_iff_le_add]
      refine ballSup_le (hu0 n).le fun y hy => ?_
      have h2 := hL.dist_le_mul (x + y) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h2
      have h3 := (le_abs_self _).trans h2
      have h4 : (L : ℝ) * ‖y‖ ≤ L * u n := by gcongr
      linarith
    · have h2 := hout x hx (u n) (hu0 n) (hu1 n)
      have h3 : ENNReal.ofReal (ballSup g (u n) x - g x) = 0 :=
        ENNReal.ofReal_of_nonpos (sub_nonpos.2 h2)
      simp only [h3, mul_zero, ENNReal.zero_div]
      exact bot_le
  · refine lintegral_mono_ae ?_
    filter_upwards [hL.ae_differentiableAt (μ := volume)] with x hx
    exact limsup_quotient_le (hwt x) hx hu

/-- **Coarea inequality** for the outer content: `∫₀¹ content {g ≥ s} ds ≤ ∫ w |∇g|`. -/
theorem lintegral_outerContent_le (hw : Measurable w) (hwt : ∀ x, w x ≠ ∞)
    (hwc : FiniteAwayFrom w c) {L : ℝ≥0} (hL : LipschitzWith L g) (hs : HasCompactSupport g)
    (h1 : ∀ x, g x ≤ 1) (hc : ∀ i, ∀ᶠ x in 𝓝 (c i), g x = 1) :
    ∫⁻ s in Ioc (0 : ℝ) 1, outerContent w {x | s ≤ g x}
      ≤ ∫⁻ x, w x * ENNReal.ofReal ‖fderiv ℝ g x‖ := by
  set C : Set E3 := cthickening 1 (tsupport g) \ interior {x | g x = 1} with hCdef
  have hCc : IsCompact C := hs.isCompact.cthickening.diff isOpen_interior
  refine (lintegral_outerContent_le_liminf hw hL.continuous hs).trans
    (liminf_quotient_le hw hwt hL hCc.measurableSet
      (hwc C hCc fun i hi => hi.2 (mem_interior_iff_mem_nhds.2 (hc i))) ?_)
  intro x hx h hh0 hh1
  refine ballSup_le hh0.le fun y hy => ?_
  by_cases hx1 : x ∈ interior {x | g x = 1}
  · have h2 : g x = 1 := interior_subset hx1
    rw [h2]
    exact h1 _
  · have hxB : x ∉ cthickening 1 (tsupport g) := fun h2 => hx ⟨h2, hx1⟩
    have h3 : ∀ y : E3, ‖y‖ ≤ 1 → g (x + y) = 0 := by
      intro y hy
      by_contra hxy
      refine hxB (mem_cthickening_of_dist_le x (x + y) 1 _ (subset_tsupport g hxy) ?_)
      simpa [dist_eq_norm] using hy
    have h4 := h3 0 (by simp)
    rw [add_zero] at h4
    rw [h3 y (hy.trans hh1), h4]

/-- Cutting `f` off at `0` and `1` does not increase the gradient. -/
theorem norm_fderiv_clamp_le {f : E3 → ℝ} (hf : Continuous f) (x : E3) :
    ‖fderiv ℝ (fun x => max 0 (min 1 (f x))) x‖ ≤ ‖fderiv ℝ f x‖ := by
  rcases le_or_gt (f x) 0 with h0 | h0
  · have hm : IsLocalMin (fun x => max 0 (min 1 (f x))) x := Eventually.of_forall fun y => by
      simp only
      rw [max_eq_left ((min_le_right _ _).trans h0)]
      exact le_max_left _ _
    rw [hm.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _
  rcases le_or_gt 1 (f x) with h1 | h1
  · have hm : IsLocalMax (fun x => max 0 (min 1 (f x))) x := Eventually.of_forall fun y => by
      simp only
      rw [min_eq_left h1, max_eq_right zero_le_one]
      exact max_le zero_le_one (min_le_left _ _)
    rw [hm.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _
  · have he : (fun x => max 0 (min 1 (f x))) =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.eventually_const_lt h0,
        hf.continuousAt.eventually_lt_const h1] with y h2 h3
      rw [min_eq_right h3.le, max_eq_right h2.le]
    rw [he.fderiv_eq]

/-- The least enclosing content is at most `∫ w |∇f|` for every admissible `f`. -/
theorem enclosingContent_le (hw : Measurable w) (hwt : ∀ x, w x ≠ ∞)
    (hwc : FiniteAwayFrom w c) {f : E3 → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (hs : HasCompactSupport f) (hc : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) :
    enclosingContent w c ≤ ∫⁻ x, w x * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
  set g : E3 → ℝ := fun x => max 0 (min 1 (f x)) with hgdef
  have hgL : LipschitzWith L g := (hL.const_min 1).const_max 0
  have hgs : HasCompactSupport g := hs.comp_left (g := fun t : ℝ => max 0 (min 1 t)) (by simp)
  have hg1 : ∀ x, g x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hgc : ∀ i, ∀ᶠ x in 𝓝 (c i), g x = 1 := fun i => (hc i).mono fun x hx => by
    simp [hgdef, hx]
  calc enclosingContent w c = ∫⁻ _s in Ioc (0 : ℝ) 1, enclosingContent w c := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, outerContent w {x | s ≤ g x} := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs' => iInf₂_le _ ⟨?_, fun i => ?_⟩
        · refine hgs.isCompact.of_isClosed_subset
            (isClosed_le continuous_const hgL.continuous) fun x hx => ?_
          refine subset_tsupport g fun h0 => ?_
          have h1 : s ≤ g x := hx
          linarith [hs'.1]
        · filter_upwards [hgc i] with x hx
          exact hs'.2.trans_eq hx.symm
    _ ≤ ∫⁻ x, w x * ENNReal.ofReal ‖fderiv ℝ g x‖ :=
        lintegral_outerContent_le hw hwt hwc hgL hgs hg1 hgc
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        gcongr
        exact norm_fderiv_clamp_le hL.continuous x

/-- The least enclosing content is finite. -/
theorem enclosingContent_ne_top [Finite ι] (hw : Measurable w) (hwt : ∀ x, w x ≠ ∞)
    (hwc : FiniteAwayFrom w c) : enclosingContent w c ≠ ∞ := by
  obtain ⟨R, hR, hsub⟩ := (Set.finite_range c).isBounded.subset_ball_lt 0 0
  let f : ContDiffBump (0 : E3) := ⟨R, R + 1, hR, by linarith⟩
  have hfs : HasCompactSupport f := f.hasCompactSupport
  have hfd : ContDiff ℝ 1 f := f.contDiff
  have hfc : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := fun i => by
    filter_upwards [isOpen_ball.mem_nhds (hsub (mem_range_self i))] with x hx
    exact f.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfs hfd one_ne_zero
  set C : Set E3 := tsupport f \ interior {x | f x = 1} with hCdef
  have hCc : IsCompact C := hfs.isCompact.diff isOpen_interior
  have hCf := hwc C hCc fun i hi => hi.2 (mem_interior_iff_mem_nhds.2 (hfc i))
  refine ne_top_of_le_ne_top ?_ (enclosingContent_le hw hwt hwc hL hfs hfc)
  have hfin : ∫⁻ x, C.indicator (fun x => w x * L) x ≠ ∞ := by
    rw [lintegral_indicator hCc.measurableSet, lintegral_mul_const _ hw]
    exact ENNReal.mul_ne_top hCf ENNReal.coe_ne_top
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun x => ?_)
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hL)
  · have h0 : fderiv ℝ f x = 0 := by
      by_cases hx1 : x ∈ interior {x | f x = 1}
      · have he : (f : E3 → ℝ) =ᶠ[𝓝 x] fun _ => 1 := mem_interior_iff_mem_nhds.1 hx1
        rw [he.fderiv_eq, fderiv_fun_const]
        rfl
      · by_contra h2
        exact hx ⟨support_fderiv_subset ℝ h2, hx1⟩
    rw [h0]
    simp

end

/-- **The least enclosing area satisfies the coarea floor.** The only conditions are that `ψ`
is measurable and that `ψ⁴` has finite integral over compact sets avoiding the punctures. -/
theorem isCoareaFloor_enclosingArea {ψ : E3 → ℝ} {c : ι → E3} (hψ : Measurable ψ)
    (hfin : FiniteAwayFrom (areaWeight ψ) c) : IsCoareaFloor ψ c (enclosingArea ψ c) := by
  rintro f ⟨L, hL⟩ hs hc
  refine ENNReal.ofReal_toReal_le.trans ((enclosingContent_le
    (hψ.pow_const 4).ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top) hfin hL hs hc).trans
    (lintegral_mono fun x => ?_))
  exact (ENNReal.ofReal_mul (by positivity)).ge

end Penrose

end
