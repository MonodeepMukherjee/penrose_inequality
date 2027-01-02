/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CloserHoles
public import PenroseInequality.SharperConstant
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# One area for both theorems, defined by test functions

`enclosingCapacity ψ c` is the infimum of `∫ ψ⁴ |∇f|` over Lipschitz `f` with compact support
that are `1` near every puncture. It is an explicit quantity, so the theorems below have no
hypothesis about an area.

* `IsCoareaFloor.isEnclosingAreaFloor`: the hypothesis used at any distance implies the one
  used for separated punctures. The test function drops from `1` to `0` in a thin shell
  around each sphere.
* `capacity_penrose_closer` and `capacity_penrose_any_distance`: both bounds, for the capacity.

By the coarea formula the least area enclosing the punctures is at most `enclosingCapacity`:
`leastEnclosingArea_le_capacity` in `PenroseInequality.Coarea`.
These are special cases of, or weaker than, Bray's theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- The infimum of `∫ ψ⁴ |∇f|` over Lipschitz `f` with compact support, `1` near every
puncture. -/
noncomputable def enclosingCapacity (ψ : E3 → ℝ) (c : ι → E3) : ℝ≥0∞ :=
  ⨅ (f : E3 → ℝ) (_ : ∃ K, LipschitzWith K f) (_ : HasCompactSupport f)
    (_ : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1),
    ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)

omit [Fintype ι] in
theorem isCoareaFloor_capacity (ψ : E3 → ℝ) (c : ι → E3) :
    IsCoareaFloor ψ c (enclosingCapacity ψ c).toReal := fun f h1 h2 h3 =>
  ENNReal.ofReal_toReal_le.trans <|
    iInf_le_of_le f <| iInf_le_of_le h1 <| iInf_le_of_le h2 <| iInf_le_of_le h3 le_rfl

/-! ### The shell cutoff -/

/-- `1` on the ball of radius `r`, `0` outside radius `r + ε`, linear in between. -/
noncomputable def shellCut (c : E3) (r ε : ℝ) (x : E3) : ℝ :=
  max 0 (min 1 (1 - (‖x - c‖ - r) / ε))

theorem shellCut_eq_one {c x : E3} {r ε : ℝ} (hε : 0 < ε) (h : ‖x - c‖ ≤ r) :
    shellCut c r ε x = 1 := by
  have : (‖x - c‖ - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [shellCut, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem shellCut_eq_zero {c x : E3} {r ε : ℝ} (hε : 0 < ε) (h : r + ε ≤ ‖x - c‖) :
    shellCut c r ε x = 0 := by
  have : 1 ≤ (‖x - c‖ - r) / ε := (one_le_div hε).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem shellCut_lipschitz (c : E3) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε)) (shellCut c r ε) := by
  have h : LipschitzWith (Real.toNNReal (1 / ε)) fun x : E3 => 1 - (‖x - c‖ - r) / ε := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    have h1 := abs_norm_sub_norm_le (x - c) (y - c)
    rw [sub_sub_sub_cancel_right] at h1
    have h2 : 1 - (‖x - c‖ - r) / ε - (1 - (‖y - c‖ - r) / ε)
        = -((‖x - c‖ - ‖y - c‖) / ε) := by ring
    rw [Real.dist_eq, h2, abs_neg, abs_div, abs_of_pos hε, dist_eq_norm, one_div_mul_eq_div]
    gcongr
  exact (h.const_min 1).const_max 0

/-- The closed shell `r ≤ |x - c| ≤ r + ε`. -/
def shell (c : E3) (r ε : ℝ) : Set E3 := {x | ‖x - c‖ ∈ Icc r (r + ε)}

theorem measurableSet_shell (c : E3) (r ε : ℝ) : MeasurableSet (shell c r ε) :=
  measurableSet_Icc.preimage (by fun_prop : Measurable fun x : E3 => ‖x - c‖)

theorem shellCut_eventually_const {c x : E3} {r ε : ℝ} (hε : 0 < ε) (h : x ∉ shell c r ε) :
    ∀ᶠ y in 𝓝 x, shellCut c r ε y = shellCut c r ε x := by
  have hc : Continuous fun y : E3 => ‖y - c‖ := by fun_prop
  rcases lt_or_ge ‖x - c‖ r with h1 | h1
  · filter_upwards [hc.continuousAt.eventually_lt_const h1] with y hy
    rw [shellCut_eq_one hε hy.le, shellCut_eq_one hε h1.le]
  · have h2 : r + ε < ‖x - c‖ := not_le.1 fun h2 => h ⟨h1, h2⟩
    filter_upwards [hc.continuousAt.eventually_const_lt h2] with y hy
    rw [shellCut_eq_zero hε hy.le, shellCut_eq_zero hε h2.le]

/-! ### The weighted volume of a thin shell -/

/-- Polar coordinates about `c`. -/
theorem lintegral_polar (c : E3) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ ω : sphere (0 : E3) 1, (∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ 2) * F (c + s • (ω : E3))) ∂(volume : Measure E3).toSphere := by
  have h3 : Module.finrank ℝ E3 - 1 = 2 := by simp
  have hG : Measurable fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) =>
      F (c + (p.2 : ℝ) • (p.1 : E3)) := hF.comp (by fun_prop)
  have hm := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hG
  rw [lintegral_prod _ hG.aemeasurable, h3] at hm
  have he : ∫⁻ x, F (c + x) = ∫⁻ x in ({0}ᶜ : Set E3), F (c + x) := by
    rw [restrict_compl_singleton]
  rw [← lintegral_add_left_eq_self F c, he,
    ← lintegral_subtype_comap (measurableSet_singleton (0 : E3)).compl]
  refine (lintegral_congr fun x => ?_).trans (hm.trans (lintegral_congr fun ω => ?_))
  · have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_smul, mul_inv_cancel₀ hx, one_smul]
  · have hH : Measurable fun s : ℝ => F (c + s • (ω : E3)) := hF.comp (by fun_prop)
    have hd : Measurable fun s : Ioi (0 : ℝ) => ENNReal.ofReal ((s : ℝ) ^ 2) := by fun_prop
    refine (lintegral_withDensity_eq_lintegral_mul _ hd
      (hH.comp measurable_subtype_coe)).trans ?_
    exact lintegral_subtype_comap measurableSet_Ioi
      fun s : ℝ => ENNReal.ofReal (s ^ 2) * F (c + s • (ω : E3))

/-- A thin shell has weighted volume at most `ε (area + δ)`. -/
theorem lintegral_shell_le {ψ : E3 → ℝ} (hψ : Measurable ψ) (c : E3) {r ε δ : ℝ} (hr : 0 < r)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hint : Integrable (fun ω : sphere (0 : E3) 1 => r ^ 2 * ψ (c + r • (ω : E3)) ^ 4)
      (volume : Measure E3).toSphere)
    (hclose : ∀ ω : sphere (0 : E3) 1, ∀ s ∈ Icc r (r + ε),
      s ^ 2 * ψ (c + s • (ω : E3)) ^ 4 ≤ r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 + δ) :
    ∫⁻ x in shell c r ε, ENNReal.ofReal (ψ x ^ 4)
      ≤ ENNReal.ofReal (ε * (conformalSphereArea ψ c r + 4 * π * δ)) := by
  have hF : Measurable ((shell c r ε).indicator fun x => ENNReal.ofReal (ψ x ^ 4)) :=
    ((hψ.pow_const 4).ennreal_ofReal).indicator (measurableSet_shell c r ε)
  rw [← lintegral_indicator (measurableSet_shell c r ε), lintegral_polar c hF]
  have hin : ∀ ω : sphere (0 : E3) 1, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
      (shell c r ε).indicator (fun x => ENNReal.ofReal (ψ x ^ 4)) (c + s • (ω : E3))
      ≤ ENNReal.ofReal (ε * (r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 + δ)) := by
    intro ω
    set B := r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 + δ
    calc _ ≤ ∫⁻ s in Ioi (0 : ℝ), (Icc r (r + ε)).indicator (fun _ => ENNReal.ofReal B) s := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          have hs0 : 0 < s := hs
          have hn : ‖c + s • (ω : E3) - c‖ = s := by
            rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
              norm_of_nonneg hs0.le]
          by_cases h : s ∈ Icc r (r + ε)
          · rw [indicator_of_mem h, indicator_of_mem (by rwa [shell, mem_ofPred_eq, hn]),
              ← ENNReal.ofReal_mul (sq_nonneg s)]
            exact ENNReal.ofReal_le_ofReal (hclose ω s h)
          · rw [indicator_of_notMem h, indicator_of_notMem (by rwa [shell, mem_ofPred_eq, hn]),
              mul_zero]
      _ ≤ ∫⁻ s, (Icc r (r + ε)).indicator (fun _ => ENNReal.ofReal B) s :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (ε * B) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
            add_sub_cancel_left, mul_comm, ENNReal.ofReal_mul hε]
  refine (lintegral_mono hin).trans ?_
  have hi2 := (hint.add (integrable_const δ)).const_mul ε
  simp only [Pi.add_apply] at hi2
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun ω => by positivity),
    integral_const_mul, integral_add hint (integrable_const _), integral_const,
    sphere_measure_univ, smul_eq_mul, conformalSphereArea]

/-! ### Spheres bound the capacity -/

theorem brillLindquist_measurable (α : ι → ℝ) (c : ι → E3) : Measurable (brillLindquist α c) := by
  unfold brillLindquist
  fun_prop

theorem brillLindquist_continuousAt {α : ι → ℝ} {c : ι → E3} {x : E3} (hx : ∀ i, x ≠ c i) :
    ContinuousAt (brillLindquist α c) x := by
  refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
  exact continuousAt_const.div (by fun_prop) (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx i)))

/-- Near a sphere that meets no puncture, `s² ψ⁴` is uniformly close to its value there. -/
theorem exists_shell_close {ψ : E3 → ℝ} {c : E3} {r δ : ℝ} (hδ : 0 < δ)
    (hψ : ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (c + r • (ω : E3))) :
    ∀ᶠ s in 𝓝 r, ∀ ω : sphere (0 : E3) 1,
      s ^ 2 * ψ (c + s • (ω : E3)) ^ 4 < r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 + δ := by
  have h : ∀ ω ∈ (Set.univ : Set (sphere (0 : E3) 1)), ∀ᶠ p : ℝ × sphere (0 : E3) 1 in
      𝓝 (r, ω), p.1 ^ 2 * ψ (c + p.1 • (p.2 : E3)) ^ 4
        < r ^ 2 * ψ (c + r • (p.2 : E3)) ^ 4 + δ := by
    intro ω _
    have h1 : ContinuousAt (fun p : ℝ × sphere (0 : E3) 1 => ψ (c + p.1 • (p.2 : E3))) (r, ω) :=
      ContinuousAt.comp (f := fun p : ℝ × sphere (0 : E3) 1 => c + p.1 • (p.2 : E3)) (hψ ω)
        (by fun_prop)
    have h2 : ContinuousAt (fun p : ℝ × sphere (0 : E3) 1 => ψ (c + r • (p.2 : E3))) (r, ω) :=
      ContinuousAt.comp (f := fun p : ℝ × sphere (0 : E3) 1 => c + r • (p.2 : E3)) (hψ ω)
        (by fun_prop)
    exact ((continuousAt_fst.pow 2).mul (h1.pow 4)).eventually_lt
      (((h2.pow 4).const_mul _).add continuousAt_const) (by simpa using hδ)
  simpa using isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun s (ω : sphere (0 : E3) 1) => s ^ 2 * ψ (c + s • (ω : E3)) ^ 4
      < r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 + δ) h

/-- **The coarea hypothesis implies the sphere hypothesis.** For Brill–Lindquist data, a number
below every `∫ ψ⁴ |∇f|` is below the total area of disjoint spheres around the punctures. -/
theorem IsCoareaFloor.isEnclosingAreaFloor {α : ι → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) :
    IsEnclosingAreaFloor (brillLindquist α c) c A := by
  intro r hr hdis
  set ψ := brillLindquist α c with hψdef
  have hsep : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j) := fun i j hij =>
    (disjoint_closedBall_closedBall_iff (hr i).le (hr j).le).1 (hdis hij)
  have hψc : ∀ i, ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (c i + r i • (ω : E3)) := by
    intro i ω
    have hd : dist (c i + r i • (ω : E3)) (c i) = r i := by
      rw [dist_self_add_left, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
        norm_of_nonneg (hr i).le]
    refine brillLindquist_continuousAt fun j hj => ?_
    rw [hj] at hd
    rcases eq_or_ne i j with rfl | hij
    · rw [dist_self] at hd
      exact (hr i).ne hd
    · have := hsep i j hij
      rw [dist_comm, hd] at this
      linarith [hr j]
  have hint : ∀ i, Integrable (fun ω : sphere (0 : E3) 1 =>
      r i ^ 2 * ψ (c i + r i • (ω : E3)) ^ 4) (volume : Measure E3).toSphere := fun i => by
    have h : Continuous fun ω : sphere (0 : E3) 1 => ψ (c i + r i • (ω : E3)) :=
      continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
        (f := fun ω : sphere (0 : E3) 1 => c i + r i • (ω : E3)) (hψc i ω) (by fun_prop)
    exact (continuous_const.mul (h.pow 4)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  suffices H : ∀ δ : ℝ, 0 < δ →
      A ≤ ∑ i, (conformalSphereArea ψ (c i) (r i) + 4 * π * δ) by
    have hlim : Tendsto (fun δ : ℝ => ∑ i, (conformalSphereArea ψ (c i) (r i) + 4 * π * δ))
        (𝓝[>] 0) (𝓝 (∑ i, conformalSphereArea ψ (c i) (r i))) := by
      have hc : Continuous fun δ : ℝ =>
          ∑ i, (conformalSphereArea ψ (c i) (r i) + 4 * π * δ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono H)
  intro δ hδ
  -- a width that works for every puncture
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i j, i ≠ j → r i + ε + (r j + ε) < dist (c i) (c j)) ∧
      ∀ i, ∀ s ∈ Icc (r i) (r i + ε), ∀ ω : sphere (0 : E3) 1,
        s ^ 2 * ψ (c i + s • (ω : E3)) ^ 4 ≤ r i ^ 2 * ψ (c i + r i • (ω : E3)) ^ 4 + δ := by
    refine Filter.Eventually.and ?_ ?_
    · refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => absurd hij h
      · have hc : Continuous fun ε : ℝ => r i + ε + (r j + ε) := by fun_prop
        have h0 : r i + 0 + (r j + 0) < dist (c i) (c j) := by simpa using hsep i j hij
        exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const h0).mono
          fun _ h _ => h
    · refine eventually_all.2 fun i => ?_
      obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (exists_shell_close hδ (hψc i))
      filter_upwards [Ioo_mem_nhdsGT hη] with ε hε s hs ω
      refine (h ?_ ω).le
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hε.2]
  obtain ⟨ε, ⟨hε2, hε3⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have hout : ∀ i j, j ≠ i → ∀ x, ‖x - c i‖ ≤ r i + ε → r j + ε < ‖x - c j‖ := by
    intro i j hji x hx
    have h1 := hε2 i j hji.symm
    have h2 := dist_triangle_left (c i) (c j) x
    rw [dist_eq_norm x, dist_eq_norm x] at h2
    linarith
  set f : E3 → ℝ := fun x => ∑ i, shellCut (c i) (r i) ε x with hf
  have hlip : ∃ K, LipschitzWith K f :=
    ⟨_, LipschitzWith.of_dist_le' (K := ∑ _i : ι, 1 / ε) fun x y => by
      rw [Real.dist_eq, hf, ← sum_sub_distrib, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      have h := (shellCut_lipschitz (c i) (r i) hε).dist_le_mul x y
      rwa [Real.coe_toNNReal _ (by positivity), Real.dist_eq] at h⟩
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.intro
      (isCompact_iUnion fun i => isCompact_closedBall (c i) (r i + ε)) fun x hx => ?_
    simp only [mem_iUnion, mem_closedBall, not_exists, not_le, dist_eq_norm] at hx
    exact sum_eq_zero fun i _ => shellCut_eq_zero hε (hx i).le
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), f x = 1 := by
    intro i
    filter_upwards [ball_mem_nhds (c i) (hr i)] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [hf]
    simp only
    rw [sum_eq_single i (fun j _ hj => shellCut_eq_zero hε
      (hout i j hj x (by linarith)).le) (fun h => absurd (Finset.mem_univ i) h),
      shellCut_eq_one hε hx.le]
  have hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ ∑ i, (shell (c i) (r i) ε).indicator (fun _ => 1 / ε) x := by
    intro x
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (shell (c i) (r i) ε).indicator (fun _ => 1 / ε) x :=
      fun i _ => indicator_nonneg (fun _ _ => by positivity) x
    by_cases h : ∃ i, x ∈ shell (c i) (r i) ε
    · obtain ⟨i, hi⟩ := h
      have hloc : f =ᶠ[𝓝 x] shellCut (c i) (r i) ε := by
        have : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → r j + ε < ‖y - c j‖ := by
          refine eventually_all.2 fun j => ?_
          by_cases hj : j = i
          · exact Eventually.of_forall fun _ h => absurd hj h
          · have hc : Continuous fun y : E3 => ‖y - c j‖ := by fun_prop
            exact (hc.continuousAt.eventually_const_lt (hout i j hj x hi.2)).mono fun _ h _ => h
        filter_upwards [this] with y hy
        exact sum_eq_single i (fun j _ hj => shellCut_eq_zero hε (hy j hj).le)
          fun h => absurd (Finset.mem_univ i) h
      rw [hloc.fderiv_eq]
      refine (norm_fderiv_le_of_lipschitz ℝ (shellCut_lipschitz (c i) (r i) hε)).trans ?_
      rw [Real.coe_toNNReal _ (by positivity)]
      refine le_trans ?_ (single_le_sum hnn (Finset.mem_univ i))
      rw [indicator_of_mem hi]
    · push Not at h
      have hloc : f =ᶠ[𝓝 x] fun _ => f x := by
        filter_upwards [eventually_all.2 fun i => shellCut_eventually_const hε (h i)] with y hy
        exact sum_congr rfl fun i _ => hy i
      rw [hloc.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      exact sum_nonneg hnn
  have hψm : Measurable ψ := brillLindquist_measurable α c
  have hbound : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)
      ≤ ENNReal.ofReal (∑ i, (conformalSphereArea ψ (c i) (r i) + 4 * π * δ)) := by
    have hpos : ∀ i, 0 ≤ conformalSphereArea ψ (c i) (r i) + 4 * π * δ := fun i => by
      have := conformalSphereArea_nonneg ψ (c i) (r i)
      positivity
    calc _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal (1 / ε) *
          (shell (c i) (r i) ε).indicator (fun x => ENNReal.ofReal (ψ x ^ 4)) x := by
          refine lintegral_mono fun x => ?_
          have h4 : 0 ≤ ψ x ^ 4 := by positivity
          refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgrad x) h4)).trans ?_
          rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ =>
            mul_nonneg h4 (indicator_nonneg (fun _ _ => by positivity) x)]
          refine sum_le_sum fun i _ => ?_
          by_cases hx : x ∈ shell (c i) (r i) ε
          · rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm,
              ENNReal.ofReal_mul (by positivity)]
          · simp [indicator_of_notMem hx]
      _ = ∑ i, ENNReal.ofReal (1 / ε) *
          ∫⁻ x in shell (c i) (r i) ε, ENNReal.ofReal (ψ x ^ 4) := by
          have hm : ∀ i, Measurable ((shell (c i) (r i) ε).indicator
              fun x => ENNReal.ofReal (ψ x ^ 4)) := fun i =>
            ((hψm.pow_const 4).ennreal_ofReal).indicator (measurableSet_shell _ _ _)
          rw [lintegral_finsetSum _ fun i _ => (hm i).const_mul _]
          refine sum_congr rfl fun i _ => ?_
          rw [lintegral_const_mul _ (hm i), lintegral_indicator (measurableSet_shell _ _ _)]
      _ ≤ ∑ i, ENNReal.ofReal (conformalSphereArea ψ (c i) (r i) + 4 * π * δ) := by
          refine sum_le_sum fun i _ => ?_
          refine (mul_le_mul_right (lintegral_shell_le hψm (c i) (hr i) hε.le hδ.le (hint i)
            fun ω s hs => hε3 i s hs ω) _).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, one_div_mul_cancel hε.ne',
            one_mul]
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun i _ => hpos i).symm
  have h := (hA f hlip hsupp hone).trans hbound
  refine (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => ?_)).1 h
  have := conformalSphereArea_nonneg ψ (c i) (r i)
  positivity

/-! ### Both theorems for the capacity -/

/-- Sharp bound for the capacity: punctures at mutual distance at least `√2 ∑ α = M / √2`. No
hypothesis about an area is needed. -/
theorem capacity_penrose_closer {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  brillLindquist_penrose_closer hα hsep (isCoareaFloor_capacity _ c).isEnclosingAreaFloor
    (brillLindquist_mass α c)

/-- Bound for the capacity at any distance, with a constant below `1.1453`. -/
theorem capacity_penrose_any_distance [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ √(18 / (128 * Real.log 2 - 75)) * (2 * ∑ i, α i) :=
  brillLindquist_penrose_any_distance_sharper hα (isCoareaFloor_capacity _ c)
    (brillLindquist_mass α c)

/-- The capacity is finite, so taking `toReal` loses nothing. -/
theorem enclosingCapacity_ne_top [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    enclosingCapacity (brillLindquist α c) c ≠ ∞ := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  have hT : (1 / 3 : ℝ) < 1 := by norm_num
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans ?_
    (sharper_lintegral_weighted_gradient_le (c := c) hα hT hS))
  exact iInf_le_of_le _ <| iInf_le_of_le (sharperTestFun_lipschitz hα hT) <|
    iInf_le_of_le (sharperTestFun_hasCompactSupport hα hT hS) <|
    iInf_le_of_le (sharperTestFun_eventually_eq_one hα hT) le_rfl

end Penrose

end
