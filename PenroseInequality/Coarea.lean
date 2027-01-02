/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.AreaDefinition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The least enclosing area is at most the capacity

`leastEnclosingArea_le_capacity`: for every `ψ` and every set of punctures,
`leastEnclosingArea ψ c ≤ enclosingCapacity ψ c`. This is the half of the coarea formula that
the capacity bounds need. No measurability or continuity of `ψ` is used.

For a test function `f` let `m t = ∫_{f ≤ t} ψ⁴ |∇f|`. Testing the perimeter of `{f > t}` with
a field `X` and replacing its indicator by the ramp `clamp ((f - t) / h)`, integration by parts
gives `∫_{f > t} div X ≤ m' t` wherever `m` is differentiable, so almost everywhere. Since `m`
is monotone, the integral of `m'` over `[0, 1]` is at most `m 1 - m 0 ≤ ∫ ψ⁴ |∇f|`.
-/

@[expose] public section

namespace Penrose.Area

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

/-! ### The ramp -/

/-- `0` where `f ≤ t`, `1` where `f ≥ t + h`, linear in `f` in between. -/
noncomputable def ramp (f : E3 → ℝ) (t h : ℝ) (x : E3) : ℝ :=
  max 0 (min 1 (h⁻¹ * (f x - t)))

theorem ramp_nonneg (f : E3 → ℝ) (t h : ℝ) (x : E3) : 0 ≤ ramp f t h x := le_max_left _ _

theorem ramp_le_one (f : E3 → ℝ) (t h : ℝ) (x : E3) : ramp f t h x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem ramp_eq_zero {f : E3 → ℝ} {t h : ℝ} (hh : 0 < h) {x : E3} (hx : f x ≤ t) :
    ramp f t h x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hh.le) (by linarith)))

theorem ramp_eq_one {f : E3 → ℝ} {t h : ℝ} (hh : 0 < h) {x : E3} (hx : t + h ≤ f x) :
    ramp f t h x = 1 := by
  have : 1 ≤ h⁻¹ * (f x - t) := by
    rw [← inv_mul_cancel₀ hh.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hh.le)
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]

theorem ramp_lipschitz {f : E3 → ℝ} {K : NNReal} (hf : LipschitzWith K f) (t : ℝ) {h : ℝ}
    (hh : 0 < h) : LipschitzWith (Real.toNNReal (h⁻¹ * K)) (ramp f t h) := by
  have h1 : LipschitzWith (Real.toNNReal (h⁻¹ * K)) fun x : E3 => h⁻¹ * (f x - t) := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    have h2 := hf.dist_le_mul x y
    rw [Real.dist_eq] at h2 ⊢
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 hh), mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hh.le)
  exact (h1.const_min 1).const_max 0

/-- The gradient of the ramp lives on `{t < f ≤ t + h}`. No differentiability is assumed. -/
theorem norm_fderiv_ramp_le {f : E3 → ℝ} (hf : Continuous f) (t : ℝ) {h : ℝ} (hh : 0 < h)
    (x : E3) : ‖fderiv ℝ (ramp f t h) x‖
      ≤ {x | t < f x ∧ f x ≤ t + h}.indicator (fun x => h⁻¹ * ‖fderiv ℝ f x‖) x := by
  have hn : 0 ≤ {x | t < f x ∧ f x ≤ t + h}.indicator (fun x => h⁻¹ * ‖fderiv ℝ f x‖) x :=
    indicator_nonneg (fun _ _ => by positivity) x
  rcases le_or_gt (f x) t with h1 | h1
  · have : IsLocalMin (ramp f t h) x := Eventually.of_forall fun y => by
      rw [ramp_eq_zero hh h1]
      exact ramp_nonneg f t h y
    rwa [this.fderiv_eq_zero, norm_zero]
  rcases le_or_gt (t + h) (f x) with h2 | h2
  · have : IsLocalMax (ramp f t h) x := Eventually.of_forall fun y => by
      rw [ramp_eq_one hh h2]
      exact ramp_le_one f t h y
    rwa [this.fderiv_eq_zero, norm_zero]
  have hloc : ramp f t h =ᶠ[𝓝 x] fun y => h⁻¹ * (f y - t) := by
    filter_upwards [hf.continuousAt.eventually_const_lt h1,
      hf.continuousAt.eventually_lt_const h2] with y hy1 hy2
    have h3 : 0 ≤ h⁻¹ * (f y - t) := mul_nonneg (inv_nonneg.2 hh.le) (by linarith)
    have h4 : h⁻¹ * (f y - t) ≤ 1 := by
      rw [← inv_mul_cancel₀ hh.ne']
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hh.le)
    rw [ramp, min_eq_right h4, max_eq_right h3]
  have hx : x ∈ {x | t < f x ∧ f x ≤ t + h} := ⟨h1, h2.le⟩
  rw [indicator_of_mem hx, hloc.fderiv_eq]
  have h5 : fderiv ℝ (fun y => h⁻¹ * (f y - t)) x = h⁻¹ • fderiv ℝ f x := by
    have := congrFun (fderiv_const_smul_field (𝕜 := ℝ) h⁻¹ (f := fun y => f y - t)) x
    rw [Pi.smul_apply, fderiv_sub_const] at this
    exact this
  rw [h5, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]

/-! ### Integration by parts -/

theorem IsCalibrating.continuous_partial {ψ : E3 → ℝ} {X : E3 → E3} (hX : IsCalibrating ψ X)
    (k : Fin 3) : Continuous fun x => fderiv ℝ X x (EuclideanSpace.single k 1) k := by
  have h1 : Continuous fun x => fderiv ℝ X x (EuclideanSpace.single k 1) :=
    (hX.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp h1

theorem IsCalibrating.partial_hasCompactSupport {ψ : E3 → ℝ} {X : E3 → E3}
    (hX : IsCalibrating ψ X) (k : Fin 3) :
    HasCompactSupport fun x => fderiv ℝ X x (EuclideanSpace.single k 1) k :=
  (hX.hasCompactSupport.fderiv ℝ).comp_left
    (g := fun L : E3 →L[ℝ] E3 => L (EuclideanSpace.single k 1) k) rfl

theorem IsCalibrating.integrable_divergence {ψ : E3 → ℝ} {X : E3 → E3}
    (hX : IsCalibrating ψ X) : Integrable (divergence X) :=
  integrable_finsetSum _ fun k _ =>
    (hX.continuous_partial k).integrable_of_hasCompactSupport (hX.partial_hasCompactSupport k)

/-- `∫ g div X = -∫ ∇g · X` for Lipschitz `g`. -/
theorem integral_mul_divergence {ψ : E3 → ℝ} {X : E3 → E3} (hX : IsCalibrating ψ X)
    {g : E3 → ℝ} {K : NNReal} (hg : LipschitzWith K g) :
    ∫ x, g x * divergence X x = ∫ x, -(fderiv ℝ g x (X x)) := by
  set e : Fin 3 → E3 := fun k => EuclideanSpace.single k 1
  have hd : ∀ x, DifferentiableAt ℝ X x := hX.contDiff.differentiable one_ne_zero
  have hc : ∀ k : Fin 3, ContDiff ℝ 1 fun x => X x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hX.contDiff
  have hs : ∀ k : Fin 3, HasCompactSupport fun x => X x k := fun k =>
    hX.hasCompactSupport.comp_left (g := fun v : E3 => v k) rfl
  have hk : ∀ k : Fin 3, ∫ x, g x * fderiv ℝ X x (e k) k
      = ∫ x, -(lineDeriv ℝ g x (e k) * X x k) := by
    intro k
    obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs k) (hc k) one_ne_zero
    rw [integral_neg, hg.integral_lineDeriv_mul_eq hD (hs k), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : fderiv ℝ (fun x => X x k) x
        = (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ X x) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
    have h2 := ((hc k).differentiable one_ne_zero x).lineDeriv_eq_fderiv (v := -e k)
    have h3 : EuclideanSpace.proj (𝕜 := ℝ) k (fderiv ℝ X x (e k)) = fderiv ℝ X x (e k) k := rfl
    simp only [h2, h1, map_neg, ContinuousLinearMap.comp_apply, h3]
    ring
  have hi1 : ∀ k ∈ Finset.univ, Integrable fun x => g x * fderiv ℝ X x (e k) k := fun k _ =>
    (hg.continuous.mul (hX.continuous_partial k)).integrable_of_hasCompactSupport
      (hX.partial_hasCompactSupport k).mul_left
  have hi2 : ∀ k ∈ Finset.univ, Integrable fun x => -(lineDeriv ℝ g x (e k) * X x k) :=
    fun k _ => (((hc k).continuous.integrable_of_hasCompactSupport (hs k)).smul_of_top_right
      (hg.memLp_lineDeriv (e k))).neg
  calc ∫ x, g x * divergence X x = ∫ x, ∑ k, g x * fderiv ℝ X x (e k) k := by
        simp only [divergence, Finset.mul_sum, e]
    _ = ∫ x, ∑ k, -(lineDeriv ℝ g x (e k) * X x k) := by
        rw [integral_finsetSum _ hi1, integral_finsetSum _ hi2]
        exact Finset.sum_congr rfl fun k _ => hk k
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hg.ae_differentiableAt (μ := volume)] with x hx
        have h3 : X x = ∑ k, X x k • e k := by
          ext j
          simp [e, Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [h3, map_sum]
        rw [Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hx.lineDeriv_eq_fderiv, map_smul, smul_eq_mul, mul_comm]

/-! ### The level sets -/

/-- `∫_{f ≤ t} ψ⁴ |∇f|`. -/
noncomputable def sublevelEnergy (ψ f : E3 → ℝ) (t : ℝ) : ℝ :=
  (∫⁻ x in {x | f x ≤ t}, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)).toReal

section

variable {ψ f : E3 → ℝ}

theorem sublevelEnergy_lt_top (hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞)
    (s : Set E3) : ∫⁻ x in s, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞ :=
  ne_top_of_le_ne_top hJ (setLIntegral_le_lintegral _ _)

theorem sublevelEnergy_mono (hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞) :
    Monotone (sublevelEnergy ψ f) := fun _ _ hst =>
  ENNReal.toReal_mono (sublevelEnergy_lt_top hJ _)
    (lintegral_mono_set fun _ hx => le_trans hx hst)

/-- The energy between two levels. -/
theorem sublevelEnergy_sub (hf : Continuous f)
    (hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞) {t h : ℝ} (hh : 0 < h) :
    (∫⁻ x in {x | t < f x ∧ f x ≤ t + h}, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)).toReal
      = sublevelEnergy ψ f (t + h) - sublevelEnergy ψ f t := by
  have hm : MeasurableSet {x | t < f x ∧ f x ≤ t + h} :=
    (measurableSet_lt measurable_const hf.measurable).inter
      (measurableSet_le hf.measurable measurable_const)
  have hu : {x | f x ≤ t + h} = {x | f x ≤ t} ∪ {x | t < f x ∧ f x ≤ t + h} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · intro hx
      rcases le_or_gt (f x) t with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hx⟩
    · rintro (hx | hx)
      · linarith
      · exact hx.2
  have hd : Disjoint {x | f x ≤ t} {x | t < f x ∧ f x ≤ t + h} :=
    Set.disjoint_left.2 fun x hx hy => absurd hy.1 (not_lt.2 hx)
  rw [sublevelEnergy, sublevelEnergy, hu, lintegral_union hm hd,
    ENNReal.toReal_add (sublevelEnergy_lt_top hJ _) (sublevelEnergy_lt_top hJ _),
    add_sub_cancel_left]

/-- The ramp tested against `div X` is at most a difference quotient of the energy. -/
theorem integral_ramp_mul_divergence_le {K : NNReal} (hf : LipschitzWith K f)
    (hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞) {X : E3 → E3}
    (hX : IsCalibrating ψ X) {t h : ℝ} (hh : 0 < h) :
    ∫ x, ramp f t h x * divergence X x
      ≤ h⁻¹ • (sublevelEnergy ψ f (t + h) - sublevelEnergy ψ f t) := by
  have hm : MeasurableSet {x | t < f x ∧ f x ≤ t + h} :=
    (measurableSet_lt measurable_const hf.continuous.measurable).inter
      (measurableSet_le hf.continuous.measurable measurable_const)
  rw [integral_mul_divergence hX (ramp_lipschitz hf t hh), ← sublevelEnergy_sub
      hf.continuous hJ hh,
    smul_eq_mul, ← ENNReal.toReal_ofReal (inv_nonneg.2 hh.le), ← ENNReal.toReal_mul]
  refine (Real.le_norm_self _).trans ?_
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sublevelEnergy_lt_top hJ _)) ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hm]
  refine lintegral_mono_ae ?_
  filter_upwards [hX.norm_le] with x hXx
  have h1 := norm_fderiv_ramp_le hf.continuous t hh x
  have h2 : ‖-(fderiv ℝ (ramp f t h) x (X x))‖ ≤ ‖fderiv ℝ (ramp f t h) x‖ * ψ x ^ 4 := by
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hXx (norm_nonneg _))
  have h4 : 0 ≤ ψ x ^ 4 := by positivity
  by_cases hx : x ∈ {x | t < f x ∧ f x ≤ t + h}
  · rw [indicator_of_mem hx] at h1 ⊢
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hh.le)]
    refine ENNReal.ofReal_le_ofReal (h2.trans ((mul_le_mul_of_nonneg_right h1 h4).trans_eq ?_))
    ring
  · rw [indicator_of_notMem hx] at h1 ⊢
    rw [ENNReal.ofReal_eq_zero.2]
    exact h2.trans ((mul_le_mul_of_nonneg_right h1 h4).trans_eq (zero_mul _))

/-- The perimeter of `{f > t}` is at most the derivative of the energy. -/
theorem weightedPerimeter_superlevel_le {K : NNReal} (hf : LipschitzWith K f)
    (hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ≠ ∞) {t : ℝ}
    (ht : DifferentiableAt ℝ (sublevelEnergy ψ f) t) :
    weightedPerimeter ψ {x | t < f x} ≤ ENNReal.ofReal (deriv (sublevelEnergy ψ f) t) := by
  refine iSup₂_le fun X hX => ENNReal.ofReal_le_ofReal ?_
  have hm : MeasurableSet {x | t < f x} := measurableSet_lt measurable_const
    hf.continuous.measurable
  have hdiv := hX.integrable_divergence
  have hlim : Tendsto (fun h : ℝ => ∫ x, ramp f t h x * divergence X x) (𝓝[>] 0)
      (𝓝 (∫ x in {x | t < f x}, divergence X x)) := by
    rw [← integral_indicator hm]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖divergence X x‖)
      ?_ ?_ hdiv.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (ramp_lipschitz hf t hh).continuous.aestronglyMeasurable.mul hdiv.1
    · refine Eventually.of_forall fun h => Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg f t h x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ramp_le_one f t h x)
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      rcases le_or_gt (f x) t with h1 | h1
      · filter_upwards [self_mem_nhdsWithin] with h hh
        rw [ramp_eq_zero hh h1, zero_mul, indicator_of_notMem (by simpa using h1)]
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h1)] with h hh
        rw [ramp_eq_one hh.1 (by linarith [hh.2]), one_mul, indicator_of_mem (by simpa using h1)]
  refine le_of_tendsto_of_tendsto hlim ht.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact integral_ramp_mul_divergence_le hf hJ hX hh

end

/-- The sets `{f > t}`, `0 ≤ t < 1`, enclose the punctures. -/
theorem encloses_superlevel {ι : Type*} {c : ι → E3} {f : E3 → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (h1 : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) : Encloses c {x | t < f x} where
  measurableSet := measurableSet_lt measurable_const hf.measurable
  isBounded := hs.isCompact.isBounded.subset fun x hx =>
    subset_tsupport f (ne_of_gt (lt_of_le_of_lt ht0 hx))
  mem_nhds i := (h1 i).mono fun x hx => by
    rwa [hx]

/-- **The coarea step.** The least enclosing area is at most the capacity. -/
theorem leastEnclosingArea_le_capacity {ι : Type*} (ψ : E3 → ℝ) (c : ι → E3) :
    leastEnclosingArea ψ c ≤ enclosingCapacity ψ c := by
  refine le_iInf fun f => le_iInf fun hlip => le_iInf fun hs => le_iInf fun h1 => ?_
  obtain ⟨K, hf⟩ := hlip
  by_cases hJ : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) = ∞
  · rw [hJ]
    exact le_top
  have hmono := sublevelEnergy_mono hJ
  have hae : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      leastEnclosingArea ψ c ≤ ENNReal.ofReal (deriv (sublevelEnergy ψ f) t) := by
    filter_upwards [hmono.ae_differentiableAt] with t ht hmem
    exact (iInf₂_le _ (encloses_superlevel hf.continuous hs h1 hmem.1.le hmem.2)).trans
      (weightedPerimeter_superlevel_le hf hJ ht)
  have hfin : leastEnclosingArea ψ c ≠ ∞ := by
    intro htop
    have h0 : ∀ᵐ t : ℝ, t ∉ Ioo (0 : ℝ) 1 := by
      filter_upwards [hae] with t ht hmem
      exact ENNReal.ofReal_ne_top (top_le_iff.1 (htop ▸ ht hmem))
    have h2 : volume (Ioo (0 : ℝ) 1) = 0 := by
      have := ae_iff.1 h0
      simpa only [not_not, ofPred_mem_eq] using this
    simp [Real.volume_Ioo] at h2
  have hmon : MonotoneOn (sublevelEnergy ψ f) (uIcc 0 1) := hmono.monotoneOn _
  have hle : ∫ _ in (0 : ℝ)..1, (leastEnclosingArea ψ c).toReal
      ≤ ∫ t in (0 : ℝ)..1, deriv (sublevelEnergy ψ f) t := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
      hmon.intervalIntegrable_deriv ?_
    rw [EventuallyLE, ← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht hmem
    exact ENNReal.toReal_le_of_le_ofReal hmono.deriv_nonneg (ht hmem)
  have hub := hmon.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.2 (hmono zero_le_one))] at hub
  have h0 : 0 ≤ sublevelEnergy ψ f 0 := ENNReal.toReal_nonneg
  have hJ1 : sublevelEnergy ψ f 1 ≤ (∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)).toReal :=
    ENNReal.toReal_mono hJ (setLIntegral_le_lintegral _ _)
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
  exact (ENNReal.toReal_le_toReal hfin hJ).1 (by linarith [hub.2])

end Penrose.Area

end
