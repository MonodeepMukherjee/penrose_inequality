/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrunnMinkowski.Space
public import PenroseInequality.BrillLindquist
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A sharp isoperimetric inequality for functions

For a compactly supported `C¹` function `0 ≤ f ≤ I` on `ℝ³`,

`3 (4π/3)^{1/3} |{f ≥ I}|^{2/3} I ≤ ∫ |∇f|`.

By the coarea formula this is the isoperimetric inequality applied to every level set of `f`.
The proof here uses no coarea formula and no surface area. It compares `f` with its supremum
over balls of radius `h`: the superlevel sets of that supremum contain `{f ≥ s} + B_h`, the
Brunn–Minkowski inequality bounds their volume from below, and `h → 0`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric
open scoped Pointwise

/-- The radius factor `(4π/3)^{1/3}`. -/
noncomputable def ballConst : ℝ := (4 * π / 3) ^ (1 / 3 : ℝ)

theorem ballConst_pos : 0 < ballConst := by unfold ballConst; positivity

theorem ballConst_cube : ballConst ^ 3 = 4 * π / 3 :=
  BrunnMinkowski3D.rpow_third_cube (by positivity)

theorem volume_real_closedBall (c : E3) {h : ℝ} (hh : 0 ≤ h) :
    volume.real (closedBall c h) = 4 * π / 3 * h ^ 3 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Brunn–Minkowski in `E3`, cube form. -/
theorem brunnMinkowski_E3 {A B : Set E3} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (volume.real A ^ (1 / 3 : ℝ) + volume.real B ^ (1 / 3 : ℝ)) ^ 3 ≤ volume.real (A + B) := by
  have hc : Continuous (WithLp.ofLp : E3 → Fin 3 → ℝ) := PiLp.continuous_ofLp 2 _
  have hv : ∀ S : Set E3, volume (WithLp.ofLp '' S : Set (Fin 3 → ℝ)) = volume S := by
    intro S
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin 3)).measure_preimage_equiv (WithLp.ofLp '' S)
    rw [← h]
    congr 1
    exact preimage_image_eq S (WithLp.ofLp_injective 2)
  have hadd : (WithLp.ofLp '' (A + B) : Set (Fin 3 → ℝ))
      = WithLp.ofLp '' A + WithLp.ofLp '' B := by
    ext q
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, rfl⟩
  have h := BrunnMinkowski3D.brunnMinkowski3D_cube (hA.image hc) (hB.image hc)
    (hAne.image _) (hBne.image _)
  rwa [← hadd, hv, hv, hv] at h

/-- Adding a ball of radius `h` adds at least `3 (4π/3)^{1/3} |K|^{2/3} h` to the volume. -/
theorem volume_add_closedBall_ge {K : Set E3} (hK : IsCompact K) (hne : K.Nonempty) {h : ℝ}
    (hh : 0 ≤ h) : volume.real K + 3 * ballConst * (volume.real K ^ (1 / 3 : ℝ)) ^ 2 * h
      ≤ volume.real (K + closedBall 0 h) := by
  refine le_trans ?_ (brunnMinkowski_E3 hK (isCompact_closedBall 0 h) hne
    (nonempty_closedBall.2 hh))
  have h1 : volume.real (closedBall (0 : E3) h) ^ (1 / 3 : ℝ) = ballConst * h := by
    rw [volume_real_closedBall 0 hh, mul_rpow (by positivity) (by positivity),
      BrunnMinkowski3D.cube_rpow_third hh, ballConst]
  rw [h1]
  have h2 := BrunnMinkowski3D.rpow_third_cube (measureReal_nonneg (μ := volume) (s := K))
  have h3 : 0 ≤ volume.real K ^ (1 / 3 : ℝ) := by positivity
  have h4 := ballConst_pos.le
  set v := volume.real K ^ (1 / 3 : ℝ)
  rw [← h2]
  have : 0 ≤ 3 * v * (ballConst * h) ^ 2 + (ballConst * h) ^ 3 := by positivity
  nlinarith

/-- Supremum of `f` over the closed ball of radius `h`. -/
noncomputable def ballSup (f : E3 → ℝ) (h : ℝ) (x : E3) : ℝ :=
  sSup ((fun y => f (x + y)) '' closedBall 0 h)

section

variable {f : E3 → ℝ} {h : ℝ}

theorem ballSup_continuous (hf : Continuous f) : Continuous (ballSup f h) :=
  (isCompact_closedBall (0 : E3) h).continuous_sSup (f := fun x y => f (x + y))
    (by fun_prop)

theorem le_ballSup (hf : Continuous f) (x : E3) {y : E3} (hy : ‖y‖ ≤ h) :
    f (x + y) ≤ ballSup f h x :=
  le_csSup ((isCompact_closedBall (0 : E3) h).image (by fun_prop)).bddAbove
    ⟨y, by simpa using hy, rfl⟩

theorem ballSup_le (hh : 0 ≤ h) {x : E3} {b : ℝ} (hb : ∀ y : E3, ‖y‖ ≤ h → f (x + y) ≤ b) :
    ballSup f h x ≤ b := by
  refine csSup_le ((nonempty_closedBall.2 hh).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hb y (by simpa using hy)

end

/-- **Sharp isoperimetric inequality for functions**, without the coarea formula. -/
theorem isoperimetric_fun {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) {I : ℝ} (hI : 0 ≤ I) (h1 : ∀ x, f x ≤ I) :
    3 * ballConst * (volume.real {x | I ≤ f x} ^ (1 / 3 : ℝ)) ^ 2 * I
      ≤ ∫ x, ‖fderiv ℝ f x‖ := by
  have hfc := hf.continuous
  have hdc := hf.continuous_fderiv one_ne_zero
  have hds : HasCompactSupport (fderiv ℝ f) := hs.fderiv (𝕜 := ℝ)
  rcases (Set.eq_empty_or_nonempty {x | I ≤ f x}) with he | hne
  · rw [he]
    simp only [measureReal_empty]
    rw [Real.zero_rpow (by norm_num)]
    simpa using integral_nonneg fun x => norm_nonneg (fderiv ℝ f x)
  set B : Set E3 := cthickening 1 (tsupport f) with hB
  have hBc : IsCompact B := hs.isCompact.cthickening
  have hout : ∀ x ∉ B, ∀ y : E3, ‖y‖ ≤ 1 → f (x + y) = 0 := by
    intro x hx y hy
    by_contra hxy
    refine hx (mem_cthickening_of_dist_le x (x + y) 1 _ (subset_tsupport f hxy) ?_)
    simpa [dist_eq_norm] using hy
  have huc : UniformContinuous (fderiv ℝ f) := hds.uniformContinuous_of_continuous hdc
  have hgi : Integrable fun x => ‖fderiv ℝ f x‖ :=
    (hdc.integrable_of_hasCompactSupport hds).norm
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hs
  have key : ∀ ε > 0, 3 * ballConst * (volume.real {x | I ≤ f x} ^ (1 / 3 : ℝ)) ^ 2 * I
      ≤ (∫ x, ‖fderiv ℝ f x‖) + ε * volume.real B := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 huc ε hε
    set h := min 1 (δ / 2) with hh
    have hh0 : 0 < h := lt_min one_pos (by positivity)
    have hh1 : h ≤ 1 := min_le_left _ _
    have hhd : h < δ := (min_le_right _ _).trans_lt (by linarith)
    set m := ballSup f h with hm
    have hmc : Continuous m := ballSup_continuous hfc
    have hm0 : ∀ x, 0 ≤ m x := fun x =>
      (h0 (x + 0)).trans (le_ballSup hfc x (by simpa using hh0.le))
    have hmI : ∀ x, m x ≤ I := fun x => ballSup_le hh0.le fun y _ => h1 _
    have hmB : ∀ x ∉ B, m x = 0 := fun x hx =>
      le_antisymm (ballSup_le hh0.le fun y hy => (hout x hx y (hy.trans hh1)).le) (hm0 x)
    have hmi : Integrable m :=
      hmc.integrable_of_hasCompactSupport (HasCompactSupport.intro hBc hmB)
    -- the increment is at most `h (|∇f| + ε)`
    have hup : ∀ x, m x ≤ f x + h * (‖fderiv ℝ f x‖ + B.indicator (fun _ => ε) x) := by
      intro x
      by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]
        refine ballSup_le hh0.le fun y hy => ?_
        have hmv := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (f := f) (C := ‖fderiv ℝ f x‖ + ε) (x := x) (y := x + y)
          (fun z _ => hf.differentiable one_ne_zero z) (fun z hz => ?_)
          (mem_closedBall_self hh0.le) (by simpa [dist_eq_norm] using hy)
        · rw [add_sub_cancel_left, Real.norm_eq_abs] at hmv
          have h2 := (le_abs_self _).trans hmv
          have h3 : (‖fderiv ℝ f x‖ + ε) * ‖y‖ ≤ (‖fderiv ℝ f x‖ + ε) * h := by gcongr
          linarith
        · have h2 := hδ' (lt_of_le_of_lt (mem_closedBall.1 hz) hhd)
          rw [dist_eq_norm] at h2
          have h3 := norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f x)
          linarith
      · rw [hmB x hx, indicator_of_notMem hx]
        have := h0 x
        positivity
    have hup' : ∫ x, m x ≤ (∫ x, f x)
        + h * ((∫ x, ‖fderiv ℝ f x‖) + ε * volume.real B) := by
      have hind : Integrable (B.indicator fun _ : E3 => ε) :=
        (integrable_indicator_iff hBc.measurableSet).2
          (integrableOn_const hBc.measure_lt_top.ne)
      have hsum : Integrable fun x => h * (‖fderiv ℝ f x‖ + B.indicator (fun _ => ε) x) :=
        (hgi.add hind).const_mul h
      refine (integral_mono hmi (hfi.add hsum) hup).trans_eq ?_
      change ∫ x, (f x + h * (‖fderiv ℝ f x‖ + B.indicator (fun _ => ε) x)) = _
      rw [integral_add hfi hsum, integral_const_mul, integral_add hgi hind,
        integral_indicator hBc.measurableSet, setIntegral_const, smul_eq_mul, mul_comm ε]
    -- layer cake
    have hlow : (∫ x, f x)
        + h * (3 * ballConst * (volume.real {x | I ≤ f x} ^ (1 / 3 : ℝ)) ^ 2 * I)
        ≤ ∫ x, m x := by
      rw [hfi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall h0)
          (Eventually.of_forall h1),
        hmi.integral_eq_integral_Ioc_meas_le (Eventually.of_forall hm0)
          (Eventually.of_forall hmI)]
      have hfin : ∀ g : E3 → ℝ, Continuous g → (∀ x ∉ B, g x = 0) → ∀ s : ℝ, 0 < s →
          volume {x | s ≤ g x} ≠ ⊤ := by
        intro g _ hg s hs
        refine ((measure_mono fun x hx => ?_).trans_lt hBc.measure_lt_top).ne
        by_contra hxB
        have : s ≤ g x := hx
        rw [hg x hxB] at this
        linarith
      have hfB : ∀ x ∉ B, f x = 0 := fun x hx => by simpa using hout x hx 0 (by simp)
      have hio : ∀ g : E3 → ℝ, Continuous g → (∀ x ∉ B, g x = 0) →
          IntegrableOn (fun s => volume.real {x | s ≤ g x}) (Ioc 0 I) := by
        intro g hgc hg
        have hanti : ∀ s t : ℝ, 0 < s → s ≤ t →
            volume.real {x | t ≤ g x} ≤ volume.real {x | s ≤ g x} := fun s t hs hst =>
          measureReal_mono (fun x hx => hst.trans hx) (hfin g hgc hg s hs)
        have hmeas : AEStronglyMeasurable (fun s => volume.real {x | s ≤ g x})
            (volume.restrict (Ioc 0 I)) := by
          refine (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
            fun s hs t _ hst => hanti s t hs.1 hst).aestronglyMeasurable
        refine Integrable.of_bound hmeas (volume.real B) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg measureReal_nonneg]
        refine measureReal_mono (fun x hx => ?_) hBc.measure_lt_top.ne
        by_contra hxB
        have h2 : s ≤ g x := hx
        rw [hg x hxB] at h2
        linarith [hs.1]
      set D := 3 * ballConst * (volume.real {x | I ≤ f x} ^ (1 / 3 : ℝ)) ^ 2 with hD
      have hconst : h * (D * I) = ∫ _s in Ioc 0 I, h * D := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hI]
        ring
      rw [hconst, ← integral_add (hio f hfc hfB) (integrableOn_const (by simp))]
      refine setIntegral_mono_on ((hio f hfc hfB).add (integrableOn_const (by simp)))
        (hio m hmc hmB) measurableSet_Ioc fun s hs => ?_
      have hKc : IsCompact {x | s ≤ f x} := by
        refine hBc.of_isClosed_subset (isClosed_le continuous_const hfc) fun x hx => ?_
        by_contra hxB
        have h2 : s ≤ f x := hx
        rw [hfB x hxB] at h2
        linarith [hs.1]
      have hsub : {x | I ≤ f x} ⊆ {x | s ≤ f x} := fun x hx => hs.2.trans hx
      have h2 := volume_add_closedBall_ge hKc (hne.mono hsub) hh0.le
      have h3 : volume.real ({x | s ≤ f x} + closedBall 0 h) ≤ volume.real {x | s ≤ m x} := by
        refine measureReal_mono ?_ (hfin m hmc hmB s hs.1)
        rintro _ ⟨x, hx, y, hy, rfl⟩
        have h4 := le_ballSup (h := h) hfc (x + y) (y := -y) (by simpa using hy)
        rw [add_neg_cancel_right] at h4
        exact le_trans hx h4
      have h4 : volume.real {x | I ≤ f x} ≤ volume.real {x | s ≤ f x} :=
        measureReal_mono hsub hKc.measure_lt_top.ne
      have h5 : h * D ≤ 3 * ballConst * (volume.real {x | s ≤ f x} ^ (1 / 3 : ℝ)) ^ 2 * h := by
        rw [mul_comm h, hD]
        have := ballConst_pos.le
        gcongr
      linarith
    have := hlow.trans hup'
    have h6 := le_of_add_le_add_left this
    exact le_of_mul_le_mul_left h6 hh0
  have hlim : Tendsto (fun ε : ℝ => (∫ x, ‖fderiv ℝ f x‖) + ε * volume.real B) (𝓝[>] 0)
      (𝓝 (∫ x, ‖fderiv ℝ f x‖)) := by
    have : Tendsto (fun ε : ℝ => (∫ x, ‖fderiv ℝ f x‖) + ε * volume.real B) (𝓝 0)
        (𝓝 ((∫ x, ‖fderiv ℝ f x‖) + 0 * volume.real B)) := by
      refine Continuous.tendsto ?_ 0
      fun_prop
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

end Penrose

end
