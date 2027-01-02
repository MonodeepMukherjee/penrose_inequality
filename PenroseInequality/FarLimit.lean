/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity
public import PenroseInequality.BrillLindquist

/-!
# Far apart punctures: the capacity is at most that of isolated holes, plus `O(1 / D)`

Write `S = ∑ α` and let all mutual distances be at least `D > S`. The spheres `|x - c i| = α i`
give
`enclosingCapacity ≤ 64 π ∑ i, α i ^ 2 * (1 + (S - α i) / (2 (D - α i))) ^ 4`.
As `D → ∞` the bound tends to `64 π ∑ α i ^ 2 = 16 π ∑ m i ^ 2` with `m i = 2 α i`, the total
horizon area of isolated Schwarzschild holes. Only this upper bound is proved here. The matching
lower bound is a hypothesis in `tendsto_enclosingCapacity_of_le`; it is proved, at any distance,
as `sum_sq_le_enclosingCapacity` in `PenroseInequality.CapacitySum`.
-/

@[expose] public section

namespace Penrose.Area

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

/-- On the sphere of radius `α i` about `c i`, with all distances at least `D > ∑ α`. -/
theorem brillLindquist_le_of_far {α : ι → ℝ} {c : ι → E3} {D : ℝ} (hα : ∀ i, 0 < α i)
    (hD : ∑ k, α k < D) (hsep : ∀ i j, i ≠ j → D ≤ dist (c i) (c j)) (i : ι)
    (ω : sphere (0 : E3) 1) :
    brillLindquist α c (c i + α i • (ω : E3))
      ≤ 2 * (1 + (∑ k, α k - α i) / (2 * (D - α i))) := by
  classical
  have hω : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (Finset.mem_univ i)
  have hDi : 0 < D - α i := by linarith
  have hself : α i / ‖c i + α i • (ω : E3) - c i‖ = 1 := by
    rw [add_sub_cancel_left, norm_smul, hω, mul_one, norm_of_nonneg (hα i).le,
      div_self (hα i).ne']
  have hother : ∀ j ∈ Finset.univ.erase i,
      α j / ‖c i + α i • (ω : E3) - c j‖ ≤ α j / (D - α i) := by
    intro j hj
    have hd := hsep i j (ne_of_mem_erase hj).symm
    have h1 : dist (c i) (c j) ≤ ‖c i + α i • (ω : E3) - c j‖ + α i := by
      have h2 := norm_sub_le (c i + α i • (ω : E3) - c j) (α i • (ω : E3))
      rw [norm_smul, hω, mul_one, norm_of_nonneg (hα i).le] at h2
      rw [dist_eq_norm]
      convert h2 using 2
      abel
    have := (hα j).le
    gcongr
    linarith
  have hsum : ∑ j ∈ Finset.univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase Finset.univ α (Finset.mem_univ i)]
    ring
  calc brillLindquist α c (c i + α i • (ω : E3))
      = 1 + (1 + ∑ j ∈ Finset.univ.erase i, α j / ‖c i + α i • (ω : E3) - c j‖) := by
        rw [brillLindquist, ← add_sum_erase Finset.univ _ (Finset.mem_univ i), hself]
    _ ≤ 1 + (1 + ∑ j ∈ Finset.univ.erase i, α j / (D - α i)) := by
        have := sum_le_sum hother
        linarith
    _ = 2 * (1 + (∑ k, α k - α i) / (2 * (D - α i))) := by
        rw [← sum_div, hsum]
        field_simp
        ring

/-- With no puncture the capacity is `0`; otherwise it is finite by `enclosingCapacity_ne_top`. -/
theorem enclosingCapacity_ne_top' {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    enclosingCapacity (brillLindquist α c) c ≠ ∞ := by
  cases isEmpty_or_nonempty ι
  · refine ne_top_of_le_ne_top ENNReal.zero_ne_top ?_
    refine iInf_le_of_le (fun _ => 0) <| iInf_le_of_le ⟨0, LipschitzWith.const 0⟩ <|
      iInf_le_of_le HasCompactSupport.zero <| iInf_le_of_le (fun i => isEmptyElim i) ?_
    simp
  · exact enclosingCapacity_ne_top hα

/-- **Quantitative upper bound for separated holes.** All distances at least `D > ∑ α`. -/
theorem enclosingCapacity_le_of_far {α : ι → ℝ} {c : ι → E3} {D : ℝ} (hα : ∀ i, 0 < α i)
    (hD : ∑ k, α k < D) (hsep : ∀ i j, i ≠ j → D ≤ dist (c i) (c j)) :
    enclosingCapacity (brillLindquist α c) c ≤ ENNReal.ofReal (64 * π *
      ∑ i, α i ^ 2 * (1 + (∑ k, α k - α i) / (2 * (D - α i))) ^ 4) := by
  classical
  have hdis : Pairwise fun i j =>
      Disjoint (closedBall (c i) (α i)) (closedBall (c j) (α j)) := fun i j hij => by
    refine closedBall_disjoint_closedBall ?_
    have h1 : α i + α j ≤ ∑ k, α k := by
      rw [← sum_pair hij]
      exact sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => (hα k).le
    linarith [hsep i j hij]
  refine ENNReal.le_ofReal_iff_toReal_le (enclosingCapacity_ne_top' hα) ?_ |>.2 ?_
  · have : ∀ i, 0 ≤ α i ^ 2 * (1 + (∑ k, α k - α i) / (2 * (D - α i))) ^ 4 :=
      fun i => by positivity
    have := sum_nonneg fun i (_ : i ∈ Finset.univ) => this i
    positivity
  refine ((isCoareaFloor_capacity _ c).isEnclosingAreaFloor α hα hdis).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hpos : ∀ ω : sphere (0 : E3) 1,
      0 ≤ brillLindquist α c (c i + α i • (ω : E3)) := fun ω =>
    add_nonneg zero_le_one (sum_nonneg fun j _ => div_nonneg (hα j).le (norm_nonneg _))
  refine (conformalSphereArea_le hpos (brillLindquist_le_of_far hα hD hsep i)).trans_eq ?_
  ring

/-- **Explicit rate**: the capacity exceeds `64 π ∑ α i ^ 2` by a factor of at most
`1 + (65 / 16) (∑ α) / D`. This is one-sided: an upper bound only. -/
theorem enclosingCapacity_le_rate {α : ι → ℝ} {c : ι → E3} {D : ℝ} (hα : ∀ i, 0 < α i)
    (hD : ∑ k, α k < D) (hsep : ∀ i j, i ≠ j → D ≤ dist (c i) (c j)) :
    enclosingCapacity (brillLindquist α c) c ≤ ENNReal.ofReal (64 * π *
      (∑ i, α i ^ 2) * (1 + 65 / 16 * ((∑ k, α k) / D))) := by
  refine (enclosingCapacity_le_of_far hα hD hsep).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (64 * π) (∑ i, α i ^ 2), sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (Finset.mem_univ i)
  have hi := hα i
  set S := ∑ k, α k
  have hDi : 0 < D - α i := by linarith
  have hD0 : 0 < D := by linarith
  have h1 : (S - α i) / (2 * (D - α i)) ≤ S / D / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hi.le (sub_nonneg.2 hD.le)]
  have h0 : 0 ≤ (S - α i) / (2 * (D - α i)) := div_nonneg (by linarith) (by positivity)
  have h2 : S / D ≤ 1 := (div_le_one hD0).2 hD.le
  set y := S / D
  have hy : 0 ≤ y := by linarith
  have h3 : (1 + (S - α i) / (2 * (D - α i))) ^ 4 ≤ (1 + y / 2) ^ 4 := by gcongr
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hy3 : y ^ 3 ≤ y := by nlinarith
  have hy4 : y ^ 4 ≤ y := by nlinarith [sq_nonneg y]
  refine h3.trans ?_
  nlinarith

section Limit

variable {β : Type*} {l : Filter β} {α : ι → ℝ} {c : β → ι → E3}

/-- **Far limit, upper bound.** If the masses are fixed and all mutual distances tend to
infinity, the capacity is eventually at most `64 π ∑ α i ^ 2 + ε`. -/
theorem eventually_enclosingCapacity_le (hα : ∀ i, 0 < α i)
    (hc : ∀ i j, i ≠ j → Tendsto (fun n => dist (c n i) (c n j)) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, enclosingCapacity (brillLindquist α (c n)) (c n)
      ≤ ENNReal.ofReal (64 * π * ∑ i, α i ^ 2 + ε) := by
  have hlim : Tendsto (fun D : ℝ => 64 * π * (∑ i, α i ^ 2) *
      (1 + 65 / 16 * ((∑ k, α k) / D))) atTop (𝓝 (64 * π * ∑ i, α i ^ 2)) := by
    have h : Tendsto (fun D : ℝ => (∑ k, α k) / D) atTop (𝓝 0) := tendsto_id.const_div_atTop _
    simpa using ((h.const_mul (65 / 16)).const_add 1).const_mul (64 * π * ∑ i, α i ^ 2)
  obtain ⟨D, hD1, hD2⟩ := ((hlim.eventually_lt_const (lt_add_of_pos_right _ hε)).and
    (eventually_gt_atTop (∑ k, α k))).exists
  have hev : ∀ᶠ n in l, ∀ i j, i ≠ j → D ≤ dist (c n i) (c n j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    · exact ((hc i j hij).eventually_ge_atTop D).mono fun _ h _ => h
  filter_upwards [hev] with n hn
  exact (enclosingCapacity_le_rate hα hD2 hn).trans (ENNReal.ofReal_le_ofReal hD1.le)

/-- The same as an upper limit. -/
theorem limsup_enclosingCapacity_le (hα : ∀ i, 0 < α i)
    (hc : ∀ i j, i ≠ j → Tendsto (fun n => dist (c n i) (c n j)) l atTop) :
    limsup (fun n => enclosingCapacity (brillLindquist α (c n)) (c n)) l
      ≤ ENNReal.ofReal (64 * π * ∑ i, α i ^ 2) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_enclosingCapacity_le hα hc (NNReal.coe_pos.2 hε)] with n hn
  refine hn.trans (ENNReal.ofReal_add_le.trans_eq ?_)
  rw [ENNReal.ofReal_coe_nnreal]

/-- **Combination with a lower bound.** If the capacities are at least `64 π ∑ α i ^ 2` (a
hypothesis here, `hlow`), they converge to it when all mutual distances tend to infinity. -/
theorem tendsto_enclosingCapacity_of_le (hα : ∀ i, 0 < α i)
    (hc : ∀ i j, i ≠ j → Tendsto (fun n => dist (c n i) (c n j)) l atTop)
    (hlow : ∀ᶠ n in l, ENNReal.ofReal (64 * π * ∑ i, α i ^ 2)
      ≤ enclosingCapacity (brillLindquist α (c n)) (c n)) :
    Tendsto (fun n => enclosingCapacity (brillLindquist α (c n)) (c n)) l
      (𝓝 (ENNReal.ofReal (64 * π * ∑ i, α i ^ 2))) :=
  tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le (by isBoundedDefault) hlow)
    (limsup_enclosingCapacity_le hα hc)

end Limit

end Penrose.Area

end
