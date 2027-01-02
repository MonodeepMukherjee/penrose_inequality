/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.CloserStill
public import PenroseInequality.Perimeter
public import PenroseInequality.Sandwich

/-!
# One sphere around all the black holes

For Brill–Lindquist data with every puncture within distance `δ` of some point, one sphere about
that point encloses them all. Its area bounds the capacity, and with `S = ∑ α = M / 2`

* `brillLindquist_penrose_enclosed`: `√(A / 16π) ≤ √(1 + (δ / S)²) M`, for any number of punctures
  and any positive masses. The constant tends to the sharp value `1` as they merge;
* `brillLindquist_penrose_cluster`: the constant is at most `1.0773` when `δ ≤ 0.305 M`;
* `brillLindquist_penrose_two`: for **two** punctures the constant `1.0773` holds at every
  distance. At `0.61 M` or more the sharp inequality applies, and closer than that the sphere
  about the midpoint does.

`PenroseInequality.FluxConstant` has the smaller constant `1.0566` at any distance, for any number
of punctures, so `1.0773` is not the best constant in this library. The first bound is better than
`1.0566` for `δ ≤ 0.17 M`. All of this is weaker than Bray's theorem, which is not proved here.
The area `A` enters through the coarea hypothesis `IsCoareaFloor`. The last sections remove it, for
the capacity, for `enclosingPerimeter` and for `Area.leastEnclosingArea`; what is left on paper is
stated in `PenroseInequality.Perimeter`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- **A sphere around every puncture bounds the capacity.** -/
theorem IsCoareaFloor.le_sphere {α : ι → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) {p : E3} {r : ℝ} (hr : 0 < r)
    (hin : ∀ i, dist p (c i) < r) : A ≤ conformalSphereArea (brillLindquist α c) p r := by
  set ψ := brillLindquist α c with hψdef
  have hψc : ∀ ω : sphere (0 : E3) 1, ContinuousAt ψ (p + r • (ω : E3)) := by
    intro ω
    refine brillLindquist_continuousAt fun j hj => ?_
    have h := hin j
    rw [← hj, dist_self_add_right, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      norm_of_nonneg hr.le] at h
    exact lt_irrefl _ h
  have hint : Integrable (fun ω : sphere (0 : E3) 1 => r ^ 2 * ψ (p + r • (ω : E3)) ^ 4)
      (volume : Measure E3).toSphere := by
    have h : Continuous fun ω : sphere (0 : E3) 1 => ψ (p + r • (ω : E3)) :=
      continuous_iff_continuousAt.2 fun ω => ContinuousAt.comp
        (f := fun ω : sphere (0 : E3) 1 => p + r • (ω : E3)) (hψc ω) (by fun_prop)
    exact sphere_integrable (continuous_const.mul (h.pow 4))
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η / (4 * π) := by positivity
  obtain ⟨ε', hε', h⟩ := Metric.eventually_nhds_iff.1 (exists_shell_close hδ hψc)
  set ε := ε' / 2
  have hε : 0 < ε := by positivity
  have hclose : ∀ ω : sphere (0 : E3) 1, ∀ s ∈ Set.Icc r (r + ε),
      s ^ 2 * ψ (p + s • (ω : E3)) ^ 4 ≤ r ^ 2 * ψ (p + r • (ω : E3)) ^ 4 + η / (4 * π) := by
    intro ω s hs
    refine (h ?_ ω).le
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    have : ε < ε' := half_lt_self hε'
    linarith [hs.2]
  have hsupp : HasCompactSupport (shellCut p r ε) :=
    HasCompactSupport.intro (isCompact_closedBall p (r + ε)) fun x hx => by
      rw [mem_closedBall, not_le, dist_eq_norm] at hx
      exact shellCut_eq_zero hε hx.le
  have hone : ∀ i, ∀ᶠ x in 𝓝 (c i), shellCut p r ε x = 1 := by
    intro i
    have hc : Continuous fun x : E3 => ‖x - p‖ := by fun_prop
    have h0 : ‖c i - p‖ < r := by
      rw [← dist_eq_norm, dist_comm]
      exact hin i
    exact (hc.continuousAt.eventually_lt_const h0).mono fun x hx => shellCut_eq_one hε hx.le
  have hgrad : ∀ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ (shellCut p r ε) x‖)
      ≤ ENNReal.ofReal (1 / ε) *
        (shell p r ε).indicator (fun x => ENNReal.ofReal (ψ x ^ 4)) x := by
    intro x
    by_cases hx : x ∈ shell p r ε
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (by positivity), mul_comm (1 / ε)]
      have h1 := norm_fderiv_le_of_lipschitz ℝ (shellCut_lipschitz p r hε) (x₀ := x)
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (by positivity))
    · have hloc : shellCut p r ε =ᶠ[𝓝 x] fun _ => shellCut p r ε x :=
        shellCut_eventually_const hε hx
      rw [hloc.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero, mul_zero,
        ENNReal.ofReal_zero]
      exact zero_le
  have hbound : ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ (shellCut p r ε) x‖)
      ≤ ENNReal.ofReal (conformalSphereArea ψ p r + η) := by
    have hψm : Measurable ψ := brillLindquist_measurable α c
    have hm : Measurable ((shell p r ε).indicator fun x => ENNReal.ofReal (ψ x ^ 4)) :=
      ((hψm.pow_const 4).ennreal_ofReal).indicator (measurableSet_shell _ _ _)
    refine (lintegral_mono hgrad).trans ?_
    rw [lintegral_const_mul _ hm, lintegral_indicator (measurableSet_shell _ _ _)]
    refine (mul_le_mul_right (lintegral_shell_le hψm p hr hε.le hδ.le hint hclose) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, one_div_mul_cancel hε.ne', one_mul]
    congr 2
    field_simp
  have h2 := (hA _ ⟨_, shellCut_lipschitz p r hε⟩ hsupp hone).trans hbound
  have h3 := conformalSphereArea_nonneg ψ p r
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

/-- Area of a sphere of radius `r` about `p`, when every puncture is within `δ < r` of `p`. -/
theorem conformalSphereArea_enclosing_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) {p : E3}
    {δ r e q : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, dist p (c i) ≤ δ) (hr : δ < r) (he : 1 / r ≤ e)
    (hq : 1 / (r ^ 2 - δ ^ 2) ≤ q) :
    conformalSphereArea (brillLindquist α c) p r
      ≤ 4 * π * (r ^ 2 * meanBound 1 (∑ i, α i) e q) := by
  have hr0 : 0 < r := hδ0.trans_lt hr
  refine conformalSphereArea_le_meanBound univ hr0 zero_le_one
    ((by positivity : 0 < 1 / r).trans_le he) (fun i _ => (hα i).le) (fun ω => rfl) fun i _ => ?_
  have h1 := hδ i
  have h2 : 0 < r ^ 2 - δ ^ 2 := by nlinarith
  refine ⟨dist p (c i), r, dist_nonneg, h1.trans_lt hr, Or.inr ⟨rfl, rfl⟩, he, le_trans ?_ hq⟩
  gcongr

theorem penroseMass_le_of_area {A S k : ℝ} (hS : 0 ≤ S) (hk : 0 ≤ k)
    (h : A ≤ 64 * π * S ^ 2 * k ^ 2) : penroseMass A ≤ k * (2 * S) := by
  rw [penroseMass_le_iff (by positivity)]
  refine h.trans_eq ?_
  ring

/-- **Close black holes: a constant that tends to the sharp one.** If every puncture is within
`δ` of some point, then `√(A / 16π) ≤ √(1 + (δ / S)²) M`, where `S = ∑ α = M / 2`. This is for any
number of punctures and any positive masses. It is weaker than Bray's theorem. That the least
enclosing area satisfies `hA` is on paper only. -/
theorem brillLindquist_penrose_enclosed [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {p : E3} {δ : ℝ} (hδ : ∀ i, dist p (c i) ≤ δ) {A M : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass A ≤ √(1 + (δ / ∑ i, α i) ^ 2) * M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  have hδ0 : 0 ≤ δ := dist_nonneg.trans (hδ (Classical.arbitrary ι))
  set S := ∑ k, α k with hSdef
  have hr2 : √(S ^ 2 + δ ^ 2) ^ 2 = S ^ 2 + δ ^ 2 := sq_sqrt (by positivity)
  have hr : δ < √(S ^ 2 + δ ^ 2) := lt_sqrt_of_sq_lt (by have := pow_pos hS 2; linarith)
  have hrS : S ≤ √(S ^ 2 + δ ^ 2) := le_sqrt_of_sq_le (by have := sq_nonneg δ; linarith)
  rw [hM']
  refine penroseMass_le_of_area hS.le (sqrt_nonneg _) ?_
  refine (hA.le_sphere (hδ0.trans_lt hr) fun i => (hδ i).trans_lt hr).trans ?_
  refine (conformalSphereArea_enclosing_le hα hδ0 hδ hr (e := 1 / S) (q := 1 / S ^ 2) (by gcongr)
    (by rw [hr2, add_sub_cancel_right])).trans_eq ?_
  rw [hr2, sq_sqrt (by positivity), ← hSdef, meanBound]
  field_simp
  ring

/-- Punctures within `0.61 S = 0.305 M` of a point: the constant is at most `1.0773`. -/
theorem brillLindquist_penrose_cluster [Nonempty ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 < α i) {p : E3} (hδ : ∀ i, dist p (c i) ≤ 61 / 100 * ∑ k, α k) {A M : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ 1.0773 * M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  have hr : 61 / 100 * S < 7 / 5 * S := by linarith
  rw [hM']
  refine penroseMass_le_of_area hS.le (by norm_num) ?_
  refine (hA.le_sphere (by positivity) fun i => (hδ i).trans_lt hr).trans ?_
  refine (conformalSphereArea_enclosing_le hα (by positivity) hδ hr le_rfl le_rfl).trans ?_
  have h1 : (7 / 5 * S) ^ 2 * meanBound 1 S (1 / (7 / 5 * S))
      (1 / ((7 / 5 * S) ^ 2 - (61 / 100 * S) ^ 2)) = S ^ 2 * ((7 / 5) ^ 2 *
        meanBound 1 1 (5 / 7) (1 / ((7 / 5) ^ 2 - (61 / 100) ^ 2))) := by
    have h2 : (7 / 5 * S) ^ 2 - (61 / 100 * S) ^ 2
        = S ^ 2 * ((7 / 5) ^ 2 - (61 / 100) ^ 2) := by ring
    have h5 : (7 / 5 : ℝ) ^ 2 - (61 / 100) ^ 2 ≠ 0 := by norm_num
    rw [h2, meanBound, meanBound]
    generalize (7 / 5 : ℝ) ^ 2 - (61 / 100) ^ 2 = Q at h5
    field_simp
  have h3 : (7 / 5) ^ 2 * meanBound 1 1 (5 / 7) (1 / ((7 / 5) ^ 2 - (61 / 100) ^ 2))
      ≤ 16 * (1.0773 : ℝ) ^ 2 := by
    norm_num [meanBound]
  rw [← hSdef, h1]
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * π * S ^ 2)
  linarith

/-- **Two black holes at any distance, with any masses:** `√(A / 16π) ≤ 1.0773 M`. This is
a more elementary proof than that of `Area.capacity_penrose_flux`, whose constant `1.0566` is
smaller and holds for any number of punctures. Not sharp, and weaker than Bray's theorem. -/
theorem brillLindquist_penrose_two {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i)
    {A M : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ 1.0773 * M := by
  rcases le_or_gt (61 / 50 * ∑ k, α k) (dist (c 0) (c 1)) with h | h
  · have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
    have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
    have h1 := brillLindquist_penrose_separation hα (fun i j hij => ?_)
      hA.isEnclosingAreaFloor hM
    · linarith
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · rw [dist_comm]
        exact h
      · exact absurd rfl hij
  · refine brillLindquist_penrose_cluster hα (p := midpoint ℝ (c 0) (c 1)) (fun i => ?_) hA hM
    fin_cases i
    · simp only [Fin.zero_eta, dist_midpoint_left, norm_ofNat]
      linarith
    · simp only [Fin.mk_one, dist_midpoint_right, norm_ofNat]
      linarith

/-! ### The same for the capacity, with no hypothesis about an area -/

theorem capacity_penrose_enclosed [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} {δ : ℝ} (hδ : ∀ i, dist p (c i) ≤ δ) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ √(1 + (δ / ∑ i, α i) ^ 2) * (2 * ∑ i, α i) :=
  brillLindquist_penrose_enclosed hα hδ (isCoareaFloor_capacity _ c) (brillLindquist_mass α c)

theorem capacity_penrose_two {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal
      ≤ 1.0773 * (2 * ∑ i, α i) :=
  brillLindquist_penrose_two hα (isCoareaFloor_capacity _ c) (brillLindquist_mass α c)

/-! ### The same for the least enclosing perimeter -/

/-- Sharp bound for the least enclosing perimeter, punctures at mutual distance at least
`1.22 ∑ α = 0.61 M`. -/
theorem perimeter_penrose_separation [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_separation hα hsep)

theorem perimeter_penrose_enclosed [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} {δ : ℝ} (hδ : ∀ i, dist p (c i) ≤ δ) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ √(1 + (δ / ∑ i, α i) ^ 2) * (2 * ∑ i, α i) :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_enclosed hα hδ)

/-- Two punctures at any distance: constant `1.0773` for the least enclosing perimeter. -/
theorem perimeter_penrose_two {α : Fin 2 → ℝ} {c : Fin 2 → E3} (hα : ∀ i, 0 < α i) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal
      ≤ 1.0773 * (2 * ∑ i, α i) :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_two hα)

/-! ### The same for `Area.leastEnclosingArea` -/

/-- **Sharp bound for the least enclosing area**, punctures at mutual distance at least
`1.22 ∑ α = 0.61 M`. This improves the distance `M / √2` of `Area.area_penrose_closer`. -/
theorem Area.area_penrose_separation {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_separation hα hsep)

/-- All punctures within `δ` of a point. -/
theorem Area.area_penrose_enclosed [Nonempty ι] {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    {p : E3} {δ : ℝ} (hδ : ∀ i, dist p (c i) ≤ δ) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal
      ≤ √(1 + (δ / ∑ i, α i) ^ 2) * (2 * ∑ i, α i) :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_enclosed hα hδ)

end Penrose

end
