/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CapacityInteraction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The coarea step: the least enclosing perimeter is at most the capacity

`weightedPerimeter w Ω` is De Giorgi's perimeter of `Ω` with weight `w`: the supremum of
`∫_Ω div X` over `C¹` fields with compact support and `|X| ≤ w` almost everywhere.
`enclosingPerimeter ψ c` is its infimum, with `w = ψ⁴`, over bounded open sets that contain
every puncture.

* `enclosingPerimeter_le_capacity`: it is at most `enclosingCapacity ψ c`.
* `perimeter_penrose_closer`, `perimeter_penrose_any_distance`: both bounds, for this area.

The full coarea formula is not needed. For a test function `f`, let `m t = ∫_{f ≤ t} ψ⁴ |∇f|`.
Cutting `f` off to the band `t < f ≤ t + ε` shows that the perimeter of `{f > t}` is at most
`m' t`, and the integral of `m'` over `[0, 1]` is at most `∫ ψ⁴ |∇f|`, so some level is good.

On paper only: for a set with smooth boundary, this perimeter is the area of the boundary in the
metric `ψ⁴ δ` (divergence theorem), and restricting to such sets does not change the infimum
(level sets of smooth functions, by Sard's theorem). These are special cases of, or weaker than,
Bray's theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal

/-- The divergence of a field on `ℝ³`. -/
noncomputable def divergence (X : E3 → E3) (x : E3) : ℝ :=
  ∑ k, fderiv ℝ X x (EuclideanSpace.single k 1) k

/-- De Giorgi's perimeter of `Ω` with weight `w`. -/
noncomputable def weightedPerimeter (w : E3 → ℝ) (Ω : Set E3) : ℝ≥0∞ :=
  ⨆ (X : E3 → E3) (_ : ContDiff ℝ 1 X) (_ : HasCompactSupport X) (_ : ∀ᵐ x, ‖X x‖ ≤ w x),
    ENNReal.ofReal (∫ x in Ω, divergence X x)

/-- The least perimeter, in the metric `ψ⁴ δ`, of a bounded open set containing every `c i`. -/
noncomputable def enclosingPerimeter {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) : ℝ≥0∞ :=
  ⨅ (Ω : Set E3) (_ : IsOpen Ω) (_ : Bornology.IsBounded Ω) (_ : ∀ i, c i ∈ Ω),
    weightedPerimeter (fun x => ψ x ^ 4) Ω

/-! ### Integration by parts against a Lipschitz function -/

section Field

variable {X : E3 → E3}

theorem continuous_divergence (hX : ContDiff ℝ 1 X) : Continuous (divergence X) := by
  have := hX.continuous_fderiv one_ne_zero
  unfold divergence
  fun_prop

theorem hasCompactSupport_divergence (hs : HasCompactSupport X) :
    HasCompactSupport (divergence X) := by
  refine (hs.fderiv (𝕜 := ℝ)).mono fun x hx h => hx ?_
  simp [divergence, h]

theorem integrable_divergence (hX : ContDiff ℝ 1 X) (hs : HasCompactSupport X) :
    Integrable (divergence X) :=
  (continuous_divergence hX).integrable_of_hasCompactSupport (hasCompactSupport_divergence hs)

theorem sum_smul_single (v : E3) : ∑ k, v k • EuclideanSpace.single k (1 : ℝ) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- `∫ g div X = - ∫ ∇g · X` for Lipschitz `g`. -/
theorem integral_mul_divergence {g : E3 → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hX : ContDiff ℝ 1 X) (hs : HasCompactSupport X) :
    ∫ x, g x * divergence X x = -∫ x, fderiv ℝ g x (X x) := by
  have hXk : ∀ k, ContDiff ℝ 1 fun x => X x k := fun k =>
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff.comp hX
  have hsk : ∀ k, HasCompactSupport fun x => X x k := fun k =>
    hs.comp_left (g := fun v : E3 => v k) rfl
  have hder : ∀ k x, lineDeriv ℝ (fun y => X y k) x (-EuclideanSpace.single k 1)
      = -fderiv ℝ X x (EuclideanSpace.single k 1) k := fun k x => by
    have h1 : HasFDerivAt (fun y => X y k)
        ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp (fderiv ℝ X x)) x :=
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp x
        (hX.differentiable one_ne_zero x).hasFDerivAt
    rw [(h1.hasLineDerivAt _).lineDeriv]
    simp
  have hparts : ∀ k, ∫ x, lineDeriv ℝ g x (EuclideanSpace.single k 1) * X x k
      = -∫ x, g x * fderiv ℝ X x (EuclideanSpace.single k 1) k := fun k => by
    obtain ⟨D, hD⟩ := (hXk k).lipschitzWith_of_hasCompactSupport (hsk k) one_ne_zero
    rw [LipschitzWith.integral_lineDeriv_mul_eq hg hD (hsk k), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hder]
    ring
  have hi1 : ∀ k, Integrable fun x => g x * fderiv ℝ X x (EuclideanSpace.single k 1) k :=
    fun k => by
    have h1 := hX.continuous_fderiv one_ne_zero
    have h2 := hg.continuous
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine (hs.fderiv (𝕜 := ℝ)).mono fun x hx h => hx ?_
    simp [h]
  have hi2 : ∀ k, Integrable fun x => lineDeriv ℝ g x (EuclideanSpace.single k 1) * X x k :=
    fun k => by
    have h1 : Integrable fun x => X x k :=
      (hXk k).continuous.integrable_of_hasCompactSupport (hsk k)
    refine h1.bdd_mul (c := K * ‖(EuclideanSpace.single k 1 : E3)‖)
      (measurable_lineDeriv hg.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_lineDeriv_le_of_lipschitz ℝ hg)
  have hsum : ∀ᵐ x, ∑ k, lineDeriv ℝ g x (EuclideanSpace.single k 1) * X x k
      = fderiv ℝ g x (X x) := by
    filter_upwards [hg.ae_differentiableAt] with x hx
    conv_rhs => rw [← sum_smul_single (X x), map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hx.lineDeriv_eq_fderiv, map_smul, smul_eq_mul, mul_comm]
  rw [← integral_congr_ae hsum, integral_finsetSum _ fun k _ => hi2 k]
  simp only [hparts, divergence, mul_sum]
  rw [integral_finsetSum _ fun k _ => hi1 k, sum_neg_distrib, neg_neg]

end Field

/-! ### Cutting `f` off to a thin band of values -/

/-- `0` where `f ≤ t`, `1` where `f ≥ t + ε`, linear in `f` in between. -/
noncomputable def bandCut (f : E3 → ℝ) (t ε : ℝ) (x : E3) : ℝ := max 0 (min 1 ((f x - t) / ε))

theorem bandCut_lipschitz {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : LipschitzWith (Real.toNNReal (K / ε)) (bandCut f t ε) := by
  have h : LipschitzWith (Real.toNNReal (K / ε)) fun x => (f x - t) / ε := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    have h2 : (f x - t) / ε - (f y - t) / ε = (f x - f y) / ε := by ring
    rw [Real.dist_eq, h2, abs_div, abs_of_pos hε, div_mul_eq_mul_div]
    gcongr
    exact hf.dist_le_mul x y
  exact (h.const_min 1).const_max 0

theorem bandCut_mem (f : E3 → ℝ) (t ε : ℝ) (x : E3) : bandCut f t ε x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The gradient of the cutoff lives on the band. -/
theorem norm_fderiv_bandCut_le {f : E3 → ℝ} (hf : Continuous f) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : E3) : ‖fderiv ℝ (bandCut f t ε) x‖
      ≤ {x | f x ∈ Ioc t (t + ε)}.indicator (fun x => ‖fderiv ℝ f x‖ / ε) x := by
  have hnn : 0 ≤ {x | f x ∈ Ioc t (t + ε)}.indicator (fun x => ‖fderiv ℝ f x‖ / ε) x :=
    indicator_nonneg (fun _ _ => by positivity) x
  rcases le_or_gt (f x) t with h1 | h1
  · have h0 : bandCut f t ε x = 0 := by
      have : (f x - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      exact max_eq_left ((min_le_right _ _).trans this)
    have hm : IsLocalMin (bandCut f t ε) x :=
      Eventually.of_forall fun y => h0 ▸ (bandCut_mem f t ε y).1
    rwa [hm.fderiv_eq_zero, norm_zero]
  rcases le_or_gt (t + ε) (f x) with h2 | h2
  · have h0 : bandCut f t ε x = 1 := by
      have : 1 ≤ (f x - t) / ε := (one_le_div hε).2 (by linarith)
      rw [bandCut, min_eq_left this, max_eq_right zero_le_one]
    have hm : IsLocalMax (bandCut f t ε) x :=
      Eventually.of_forall fun y => h0 ▸ (bandCut_mem f t ε y).2
    rwa [hm.fderiv_eq_zero, norm_zero]
  · have hloc : bandCut f t ε =ᶠ[𝓝 x] ε⁻¹ • fun y => f y - t := by
      filter_upwards [hf.continuousAt.eventually_const_lt h1,
        hf.continuousAt.eventually_lt_const h2] with y hy1 hy2
      have h3 : 0 ≤ (f y - t) / ε := div_nonneg (by linarith) hε.le
      have h4 : (f y - t) / ε ≤ 1 := (div_le_one hε).2 (by linarith)
      rw [bandCut, min_eq_right h4, max_eq_right h3, Pi.smul_apply, smul_eq_mul]
      ring
    have hmem : x ∈ {x | f x ∈ Ioc t (t + ε)} := ⟨h1, h2.le⟩
    rw [indicator_of_mem hmem, hloc.fderiv_eq, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_sub_const, norm_smul, norm_inv, norm_of_nonneg hε.le, div_eq_inv_mul]

theorem tendsto_bandCut (f : E3 → ℝ) (t : ℝ) (x : E3) :
    Tendsto (fun ε => bandCut f t ε x) (𝓝[>] 0) (𝓝 ({x | t < f x}.indicator 1 x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : t < f x
  · have hm : x ∈ {x | t < f x} := h
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with ε hε
    have : 1 ≤ (f x - t) / ε := (one_le_div hε.1).2 hε.2.le
    rw [indicator_of_mem hm, bandCut, min_eq_left this, max_eq_right zero_le_one, Pi.one_apply]
  · have hm : x ∉ {x | t < f x} := h
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have : (f x - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hε)
    rw [indicator_of_notMem hm, bandCut, max_eq_left ((min_le_right _ _).trans this)]

/-! ### Perimeters of superlevel sets -/

/-- The weighted gradient integral over `{f ≤ t}`. -/
noncomputable def sublevelEnergy (w f : E3 → ℝ) (t : ℝ) : ℝ :=
  ∫ x in {x | f x ≤ t}, w x * ‖fderiv ℝ f x‖

section Level

variable {w f : E3 → ℝ}

theorem sublevelEnergy_mono (hw : ∀ x, 0 ≤ w x)
    (hint : Integrable fun x => w x * ‖fderiv ℝ f x‖) : Monotone (sublevelEnergy w f) :=
  fun _ _ hst => setIntegral_mono_set hint.integrableOn
    (Eventually.of_forall fun x => mul_nonneg (hw x) (norm_nonneg _))
    (Eventually.of_forall fun _ hx => le_trans hx hst)

theorem sublevelEnergy_sub (hf : Continuous f)
    (hint : Integrable fun x => w x * ‖fderiv ℝ f x‖) {t ε : ℝ} (hε : 0 ≤ ε) :
    ∫ x in {x | f x ∈ Ioc t (t + ε)}, w x * ‖fderiv ℝ f x‖
      = sublevelEnergy w f (t + ε) - sublevelEnergy w f t := by
  have h1 : {x | f x ≤ t + ε} = {x | f x ≤ t} ∪ {x | f x ∈ Ioc t (t + ε)} := by
    ext x
    change f x ≤ t + ε ↔ f x ≤ t ∨ (t < f x ∧ f x ≤ t + ε)
    constructor
    · intro h
      exact (le_or_gt (f x) t).imp id fun h2 => ⟨h2, h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have h2 : Disjoint {x | f x ≤ t} {x | f x ∈ Ioc t (t + ε)} :=
    Set.disjoint_left.2 fun x (hx : f x ≤ t) hx2 => absurd hx2.1 (not_lt.2 hx)
  rw [sublevelEnergy, sublevelEnergy, h1, setIntegral_union h2
    (hf.measurable measurableSet_Ioc) hint.integrableOn hint.integrableOn, add_sub_cancel_left]

/-- The perimeter of `{f > t}` is at most the derivative at `t` of the energy of `{f ≤ t}`. -/
theorem weightedPerimeter_superlevel_le {K : ℝ≥0} (hf : LipschitzWith K f)
    (hint : Integrable fun x => w x * ‖fderiv ℝ f x‖) {t : ℝ}
    (hd : DifferentiableAt ℝ (sublevelEnergy w f) t) :
    weightedPerimeter w {x | t < f x} ≤ ENNReal.ofReal (deriv (sublevelEnergy w f) t) := by
  refine iSup_le fun X => iSup_le fun hX => iSup_le fun hs => iSup_le fun hXw => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hopen : MeasurableSet {x | t < f x} :=
    (isOpen_lt continuous_const hf.continuous).measurableSet
  have hdiv := integrable_divergence hX hs
  have hlim : Tendsto (fun ε => ∫ x, bandCut f t ε x * divergence X x) (𝓝[>] 0)
      (𝓝 (∫ x in {x | t < f x}, divergence X x)) := by
    rw [← integral_indicator hopen]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence X x‖) ?_ ?_
      hdiv.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ((bandCut_lipschitz hf t hε).continuous.mul
        (continuous_divergence hX)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
      have h := bandCut_mem f t ε x
      rw [norm_mul, norm_of_nonneg h.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h.2
    · refine Eventually.of_forall fun x => ?_
      have h := (tendsto_bandCut f t x).mul_const (divergence X x)
      convert h using 2
      by_cases hx : x ∈ {x | t < f x} <;> simp [hx]
  have hslope : Tendsto (fun ε => (sublevelEnergy w f (t + ε) - sublevelEnergy w f t) / ε)
      (𝓝[>] 0) (𝓝 (deriv (sublevelEnergy w f) t)) := by
    have h := hd.hasDerivAt.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  refine le_of_tendsto_of_tendsto hlim hslope ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hband : MeasurableSet {x | f x ∈ Ioc t (t + ε)} :=
    hf.continuous.measurable measurableSet_Ioc
  rw [integral_mul_divergence (bandCut_lipschitz hf t hε) hX hs, ← integral_neg,
    ← sublevelEnergy_sub hf.continuous hint hε.le, ← integral_div, ← integral_indicator hband]
  refine (le_norm_self _).trans (norm_integral_le_of_norm_le ?_ ?_)
  · exact (hint.div_const ε).indicator hband
  · filter_upwards [hXw] with x hx
    rw [norm_neg]
    refine ((fderiv ℝ (bandCut f t ε) x).le_opNorm (X x)).trans ?_
    have hw : 0 ≤ w x := (norm_nonneg _).trans hx
    refine (mul_le_mul (norm_fderiv_bandCut_le hf.continuous t hε x) hx (norm_nonneg _)
      (indicator_nonneg (fun _ _ => by positivity) x)).trans_eq ?_
    by_cases hxb : x ∈ {x | f x ∈ Ioc t (t + ε)}
    · rw [indicator_of_mem hxb, indicator_of_mem hxb]
      ring
    · rw [indicator_of_notMem hxb, indicator_of_notMem hxb, zero_mul]

end Level

/-! ### The coarea step -/

variable {ι : Type*}

theorem enclosingPerimeter_le_lintegral {ψ : E3 → ℝ} (hψ : Measurable ψ) {c : ι → E3}
    {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hs : HasCompactSupport f)
    (hone : ∀ i, f (c i) = 1) :
    enclosingPerimeter ψ c ≤ ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) := by
  set w : E3 → ℝ := fun x => ψ x ^ 4
  have hw : ∀ x, 0 ≤ w x := fun x => by positivity
  have hG0 : ∀ x, 0 ≤ w x * ‖fderiv ℝ f x‖ := fun x => mul_nonneg (hw x) (norm_nonneg _)
  by_cases htop : ∫⁻ x, ENNReal.ofReal (w x * ‖fderiv ℝ f x‖) = ∞
  · exact htop ▸ le_top
  have hmeas : Measurable fun x => w x * ‖fderiv ℝ f x‖ :=
    (hψ.pow_const 4).mul (measurable_fderiv ℝ f).norm
  have hint : Integrable fun x => w x * ‖fderiv ℝ f x‖ :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (Eventually.of_forall hG0)).1 htop
  have hmono := sublevelEnergy_mono hw hint
  have hlevel : ∀ t ∈ Ioc (0 : ℝ) 1, t ≠ 1 → DifferentiableAt ℝ (sublevelEnergy w f) t →
      enclosingPerimeter ψ c ≤ ENNReal.ofReal (deriv (sublevelEnergy w f) t) := by
    intro t ht ht1 hd
    refine le_trans ?_ (weightedPerimeter_superlevel_le hf hint hd)
    refine iInf_le_of_le {x | t < f x} <| iInf_le_of_le
      (isOpen_lt continuous_const hf.continuous) <| iInf_le_of_le ?_ <| iInf_le_of_le ?_ le_rfl
    · refine hs.isCompact.isBounded.subset fun x hx => subset_tsupport f ?_
      exact (ht.1.trans hx).ne'
    · intro i
      change t < f (c i)
      rw [hone i]
      exact lt_of_le_of_ne ht.2 ht1
  have h01 : ∫ t in (0 : ℝ)..1, deriv (sublevelEnergy w f) t
      ≤ sublevelEnergy w f 1 - sublevelEnergy w f 0 := by
    have h := (hmono.monotoneOn (uIcc 0 1)).intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.2 (hmono zero_le_one))] at h
    exact h.2
  have hdi : IntegrableOn (deriv (sublevelEnergy w f)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (hmono.monotoneOn (uIcc 0 1)).intervalIntegrable_deriv
  calc enclosingPerimeter ψ c
      = ∫⁻ _t in Ioc (0 : ℝ) 1, enclosingPerimeter ψ c := by simp
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (deriv (sublevelEnergy w f) t) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae hmono.ae_differentiableAt,
          ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with t h1 h2 h3
        exact hlevel t h1 h3 h2
    _ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, deriv (sublevelEnergy w f) t) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hdi
            (Eventually.of_forall fun t => hmono.deriv_nonneg)]
    _ ≤ ENNReal.ofReal (∫ x, w x * ‖fderiv ℝ f x‖) := by
        refine ENNReal.ofReal_le_ofReal (h01.trans ?_)
        have h1 : sublevelEnergy w f 1 ≤ ∫ x, w x * ‖fderiv ℝ f x‖ :=
          setIntegral_le_integral hint (Eventually.of_forall hG0)
        have h0 : 0 ≤ sublevelEnergy w f 0 := integral_nonneg hG0
        linarith
    _ = _ := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hG0)

/-- **The coarea step.** The least enclosing perimeter is at most the capacity. -/
theorem enclosingPerimeter_le_capacity {ψ : E3 → ℝ} (hψ : Measurable ψ) (c : ι → E3) :
    enclosingPerimeter ψ c ≤ enclosingCapacity ψ c :=
  le_iInf fun _ => le_iInf fun ⟨_, hK⟩ => le_iInf fun hs => le_iInf fun hone =>
    enclosingPerimeter_le_lintegral hψ hK hs fun i => (hone i).self_of_nhds

/-! ### Both theorems for the least enclosing perimeter -/

variable [Fintype ι] {α : ι → ℝ} {c : ι → E3}

theorem enclosingPerimeter_ne_top [Nonempty ι] (hα : ∀ i, 0 < α i) :
    enclosingPerimeter (brillLindquist α c) c ≠ ∞ :=
  ne_top_of_le_ne_top (enclosingCapacity_ne_top hα)
    (enclosingPerimeter_le_capacity (brillLindquist_measurable α c) c)

theorem penroseMass_perimeter_le [Nonempty ι] (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ penroseMass (enclosingCapacity (brillLindquist α c) c).toReal :=
  penroseMass_mono (ENNReal.toReal_mono (enclosingCapacity_ne_top hα)
    (enclosingPerimeter_le_capacity (brillLindquist_measurable α c) c))

/-- **Sharp Penrose bound for the least enclosing perimeter**, punctures at mutual distance at
least `√2 ∑ α = M / √2`. -/
theorem perimeter_penrose_closer [Nonempty ι] (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_closer hα hsep)

/-- Penrose bound for the least enclosing perimeter at any distance, with a constant below
`1.1453`. -/
theorem perimeter_penrose_any_distance [Nonempty ι] (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_any_distance hα)

end Penrose

end
