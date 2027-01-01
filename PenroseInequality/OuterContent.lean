/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Isoperimetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weighted outer Minkowski content and a coarea inequality

For a weight `w ≥ 0` and a set `K ⊆ ℝ³`, the outer Minkowski content is

`liminf_{h → 0+} (1 / h) ∫_{K_h \ K} w`, `K_h` the closed `h`-neighbourhood of `K`.

For compact `K` with smooth boundary and continuous `w` it is the area integral of `w` over
`∂K`. (That sentence is on paper; balls are treated in `PenroseInequality.ContentBall`.)
We prove the coarea inequality `∫₀¹ content {f ≥ s} ds ≤ ∫ w |∇f|` for Lipschitz `f`. The
neighbourhood of `{f ≥ s}` lies in `{f_h ≥ s}`, `f_h` the supremum of `f` over balls of radius
`h`; Tonelli, Fatou and Rademacher's theorem give the rest.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-- Outer Minkowski content of `K` with weight `w`. -/
noncomputable def outerContent (w : E3 → ℝ≥0∞) (K : Set E3) : ℝ≥0∞ :=
  liminf (fun h : ℝ => (∫⁻ x in cthickening h K \ K, w x) / ENNReal.ofReal h) (𝓝[>] 0)

/-- The points whose value jumps over `s` when `g` is replaced by its supremum over balls. -/
def strip (g : E3 → ℝ) (h s : ℝ) : Set E3 := {x | g x < s ∧ s ≤ ballSup g h x}

section

variable {w : E3 → ℝ≥0∞} {g : E3 → ℝ}

theorem cthickening_sdiff_subset_strip (hg : Continuous g) {h s : ℝ} (hh : 0 ≤ h)
    (hK : IsCompact {x | s ≤ g x}) :
    cthickening h {x | s ≤ g x} \ {x | s ≤ g x} ⊆ strip g h s := by
  rintro x ⟨hx, hxs⟩
  refine ⟨not_le.1 hxs, ?_⟩
  rw [hK.cthickening_eq_biUnion_closedBall hh] at hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  have h1 := le_ballSup (h := h) hg x (y := y - x)
    (by rwa [mem_closedBall, dist_comm, dist_eq_norm] at hxy)
  rw [add_sub_cancel] at h1
  exact le_trans hy h1

theorem measurableSet_stripGraph (hg : Continuous g) (h : ℝ) :
    MeasurableSet {p : ℝ × E3 | g p.2 < p.1 ∧ p.1 ≤ ballSup g h p.2} := by
  have hm : Continuous (ballSup g h) := ballSup_continuous hg
  exact (measurableSet_lt (hg.comp continuous_snd).measurable measurable_fst).inter
    (measurableSet_le measurable_fst (hm.comp continuous_snd).measurable)

theorem measurableSet_strip (hg : Continuous g) (h s : ℝ) : MeasurableSet (strip g h s) :=
  (measurableSet_lt hg.measurable measurable_const).inter
    (measurableSet_le measurable_const (ballSup_continuous hg).measurable)

theorem measurable_stripKernel (hw : Measurable w) (hg : Continuous g) (h : ℝ) :
    Measurable fun p : ℝ × E3 => (strip g h p.1).indicator w p.2 :=
  (hw.comp measurable_snd).indicator (measurableSet_stripGraph hg h)

theorem measurable_lintegral_strip (hw : Measurable w) (hg : Continuous g) (h : ℝ) :
    Measurable fun s : ℝ => ∫⁻ x in strip g h s, w x := by
  simp only [← lintegral_indicator (measurableSet_strip hg h _)]
  exact (measurable_stripKernel hw hg h).lintegral_prod_right'

/-- Tonelli: the layers of the strips add up to the increment of `g`. -/
theorem lintegral_strip_le (hw : Measurable w) (hg : Continuous g) (h : ℝ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in strip g h s, w x
      ≤ ∫⁻ x, w x * ENNReal.ofReal (ballSup g h x - g x) := by
  refine (setLIntegral_le_lintegral _ _).trans ?_
  simp only [← lintegral_indicator (measurableSet_strip hg h _)]
  rw [lintegral_lintegral_swap (measurable_stripKernel hw hg h).aemeasurable]
  refine lintegral_mono fun x => le_of_eq ?_
  have h1 : ∀ s, (strip g h s).indicator w x
      = (Ioc (g x) (ballSup g h x)).indicator (fun _ => w x) s := by
    intro s
    by_cases hs : s ∈ Ioc (g x) (ballSup g h x)
    · rw [indicator_of_mem hs, indicator_of_mem (show x ∈ strip g h s from hs)]
    · rw [indicator_of_notMem hs, indicator_of_notMem (show x ∉ strip g h s from hs)]
  simp only [h1]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]

/-- Fatou: the contents of the superlevel sets are bounded by difference quotients. -/
theorem lintegral_outerContent_le_liminf (hw : Measurable w) (hg : Continuous g)
    (hs : HasCompactSupport g) :
    ∫⁻ s in Ioc (0 : ℝ) 1, outerContent w {x | s ≤ g x} ≤
      liminf (fun h : ℝ =>
        (∫⁻ x, w x * ENNReal.ofReal (ballSup g h x - g x)) / ENNReal.ofReal h) (𝓝[>] 0) := by
  calc ∫⁻ s in Ioc (0 : ℝ) 1, outerContent w {x | s ≤ g x}
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, liminf (fun h : ℝ =>
          (∫⁻ x in strip g h s, w x) / ENNReal.ofReal h) (𝓝[>] 0) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs' => ?_
        have hK : IsCompact {x | s ≤ g x} := by
          refine hs.isCompact.of_isClosed_subset (isClosed_le continuous_const hg) fun x hx => ?_
          refine subset_tsupport g fun h0 => ?_
          have h1 : s ≤ g x := hx
          linarith [hs'.1]
        refine liminf_le_liminf (eventually_mem_nhdsWithin.mono fun h hh => ?_)
        gcongr
        exact cthickening_sdiff_subset_strip hg (le_of_lt hh) hK
    _ ≤ liminf (fun h : ℝ => ∫⁻ s in Ioc (0 : ℝ) 1,
          (∫⁻ x in strip g h s, w x) / ENNReal.ofReal h) (𝓝[>] 0) :=
        lintegral_liminf_le fun h => (measurable_lintegral_strip hw hg h).div_const _
    _ ≤ _ := by
        refine liminf_le_liminf (Eventually.of_forall fun h => ?_)
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ (measurable_lintegral_strip hw hg h)]
        gcongr
        exact lintegral_strip_le hw hg h

/-- At a point of differentiability the difference quotients are at most `|∇g| + ε`. -/
theorem eventually_ballSup_sub_le {x : E3} (hx : DifferentiableAt ℝ g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ballSup g h x - g x ≤ (‖fderiv ℝ g x‖ + ε) * h := by
  have h1 := hx.hasFDerivAt.isLittleO.def hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  rw [sub_le_iff_le_add]
  refine ballSup_le hh.1.le fun y hy => ?_
  have h3 := h2 (y := x + y) (by simpa [dist_eq_norm] using hy.trans_lt hh.2)
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h3
  have h4 := (le_abs_self _).trans h3
  have h5 := (le_abs_self _).trans ((fderiv ℝ g x).le_opNorm y)
  have h6 : (‖fderiv ℝ g x‖ + ε) * ‖y‖ ≤ (‖fderiv ℝ g x‖ + ε) * h := by gcongr
  linarith

end

end Penrose

end
