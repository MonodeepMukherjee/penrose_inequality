/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.ContentBall
public import PenroseInequality.EnclosingPenrose

/-!
# The least enclosing area: disjoint balls, lower bounds, Schwarzschild

* `enclosingArea` is at most the total area of disjoint coordinate spheres around the
  punctures, so the sharp bound for separated punctures holds for it without a floor hypothesis.
* For Brill–Lindquist data it is at least `16π (2 αᵢ)²` for every `i`; in particular it is
  positive.
* With one puncture (Schwarzschild) it is exactly `16π M²`.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- The outer content of a finite union of balls is at most the sum of the sphere areas. -/
theorem outerContent_iUnion_le {ψ : E3 → ℝ} (hψ : Measurable ψ) {c : ι → E3} {r δ : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hδ : ∀ i, 0 < δ i)
    (hc : ∀ i, ContinuousOn ψ (closedBall (c i) (r i + δ i) \ ball (c i) (r i))) :
    outerContent (areaWeight ψ) (⋃ i, closedBall (c i) (r i))
      ≤ ∑ i, ENNReal.ofReal (conformalSphereArea ψ (c i) (r i)) := by
  have hlim : Tendsto (fun h : ℝ => ∑ i,
      (∫⁻ x in cthickening h (closedBall (c i) (r i)) \ closedBall (c i) (r i),
        areaWeight ψ x) / ENNReal.ofReal h) (𝓝[>] 0)
      (𝓝 (∑ i, ENNReal.ofReal (conformalSphereArea ψ (c i) (r i)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_shell hψ (hr i) (hδ i) (hc i)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  have hh0 : 0 < h := hh
  have hK : IsCompact (⋃ i, closedBall (c i) (r i)) :=
    isCompact_iUnion fun i => isCompact_closedBall _ _
  have hsub : cthickening h (⋃ i, closedBall (c i) (r i)) \ ⋃ i, closedBall (c i) (r i)
      ⊆ ⋃ i, (cthickening h (closedBall (c i) (r i)) \ closedBall (c i) (r i)) := by
    rintro x ⟨hx, hxn⟩
    rw [hK.cthickening_eq_biUnion_closedBall hh0.le] at hx
    simp only [mem_iUnion, exists_prop] at hx hxn
    obtain ⟨y, ⟨i, hi⟩, hxy⟩ := hx
    exact mem_iUnion.2 ⟨i, mem_cthickening_of_dist_le _ _ _ _ hi hxy,
      fun h1 => hxn ⟨i, h1⟩⟩
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  gcongr
  refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans_eq ?_)
  exact tsum_fintype _

/-- The least enclosing area is at most the total area of disjoint spheres. -/
theorem isEnclosingAreaFloor_enclosingArea {ψ : E3 → ℝ} {c : ι → E3} (hψ : Measurable ψ)
    (hc : ContinuousOn ψ (range c)ᶜ) : IsEnclosingAreaFloor ψ c (enclosingArea ψ c) := by
  intro r hr hdisj
  have hδ : ∀ i, ∃ δ > 0, ∀ j, j ≠ i → r i + δ < dist (c j) (c i) := by
    intro i
    have h1 : ∀ j, j ≠ i → r i < dist (c j) (c i) := by
      intro j hj
      by_contra! h2
      exact (Set.disjoint_left.1 (hdisj hj)) (mem_closedBall_self (hr j).le) h2
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, j ≠ i → r i + δ < dist (c j) (c i) := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (h1 j hj))] with δ hδ _
        linarith [hδ.2]
    obtain ⟨δ, h3, h4⟩ := (h2.and eventually_mem_nhdsWithin).exists
    exact ⟨δ, h4, h3⟩
  choose δ hδ0 hδ using hδ
  have hc' : ∀ i, ContinuousOn ψ (closedBall (c i) (r i + δ i) \ ball (c i) (r i)) := by
    refine fun i => hc.mono ?_
    rintro x ⟨hx1, hx2⟩ ⟨j, rfl⟩
    by_cases hj : j = i
    · exact hx2 (hj ▸ mem_ball_self (hr j))
    · exact absurd (mem_closedBall.1 hx1) (not_le.2 (hδ i j hj))
  refine ENNReal.toReal_le_of_le_ofReal
    (Finset.sum_nonneg fun i _ => conformalSphereArea_nonneg _ _ _) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => conformalSphereArea_nonneg _ _ _]
  refine (iInf₂_le _ ⟨isCompact_iUnion fun i => isCompact_closedBall _ _, fun i => ?_⟩).trans
    (outerContent_iUnion_le hψ hr hδ0 hc')
  exact mem_of_superset (closedBall_mem_nhds _ (hr i))
    (subset_iUnion (fun i => closedBall (c i) (r i)) i)

theorem measurable_brillLindquist (α : ι → ℝ) (c : ι → E3) :
    Measurable (brillLindquist α c) := by
  rw [← punctureFactor_zero]
  exact measurable_punctureFactor (integrable_zero _ _ _)

theorem continuousOn_brillLindquist (α : ι → ℝ) (c : ι → E3) :
    ContinuousOn (brillLindquist α c) (range c)ᶜ := by
  unfold brillLindquist
  refine continuousOn_const.add (continuousOn_finsetSum _ fun i _ => ?_)
  refine continuousOn_const.div (by fun_prop) fun x hx => ?_
  exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hx ⟨i, h.symm⟩)

/-- **Sharp Penrose inequality for separated punctures, no floor hypothesis.** When all
distances are at least `3 ∑ α = (3 / 2) M`, the least enclosing area satisfies
`√(A / 16π) ≤ M`. -/
theorem brillLindquist_penrose_separated {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 3 * ∑ k, α k ≤ dist (c i) (c j)) {M : ℝ}
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass (enclosingArea (brillLindquist α c) c) ≤ M :=
  brillLindquist_penrose hα hsep (isEnclosingAreaFloor_enclosingArea
    (measurable_brillLindquist α c) (continuousOn_brillLindquist α c)) hM

theorem enclosingContent_brillLindquist_ne_top {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) :
    enclosingContent (areaWeight (brillLindquist α c)) c ≠ ∞ := by
  rw [← punctureFactor_zero]
  exact enclosingContent_punctureFactor_ne_top hα (fun _ => le_rfl) (fun _ => le_rfl)
    (integrable_zero _ _ _)

/-- The least enclosing area is at least the horizon area of each black hole taken alone. -/
theorem le_enclosingArea_brillLindquist {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i) (i : ι) :
    16 * Real.pi * (2 * α i) ^ 2 ≤ enclosingArea (brillLindquist α c) c := by
  have hp := Real.pi_pos
  rw [enclosingArea, ← ENNReal.ofReal_le_iff_le_toReal (enclosingContent_brillLindquist_ne_top hα)]
  refine le_iInf₂ fun K hK => ?_
  have hci : c i ∈ K := mem_of_mem_nhds (hK.2 i)
  have h1 := outerContent_ge (w := areaWeight (brillLindquist α c)) (m := 16 * α i ^ 2)
    ((measurable_brillLindquist α c).pow_const 4).ennreal_ofReal hK.1 hci fun x hx => by
      have hr : 0 < ‖x - c i‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (ne_of_mem_of_not_mem hci hx).symm)
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : 1 + α i / ‖x - c i‖ ≤ brillLindquist α c x := by
        have := Finset.single_le_sum (f := fun j => α j / ‖x - c j‖)
          (fun j _ => div_nonneg (hα j).le (norm_nonneg _)) (Finset.mem_univ i)
        rw [brillLindquist]
        linarith
      have ht : 0 ≤ α i / ‖x - c i‖ := div_nonneg (hα i).le hr.le
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h2 4)
      have h3 : 16 * α i ^ 2 / ‖x - c i‖ ^ 2 = (4 * (α i / ‖x - c i‖)) ^ 2 := by
        field_simp
        ring
      rw [h3, show (1 + α i / ‖x - c i‖) ^ 4 = ((1 + α i / ‖x - c i‖) ^ 2) ^ 2 by ring]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      linarith [sq_nonneg (1 - α i / ‖x - c i‖)]
  rw [← ENNReal.ofReal_mul (by positivity)] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ring

/-- **Schwarzschild**: with one puncture the least enclosing area is exactly `16π M²`,
`M = 2α`. -/
theorem enclosingArea_schwarzschild {α : ℝ} (hα : 0 < α) (c : E3) :
    enclosingArea (brillLindquist (fun _ : Unit => α) fun _ => c) (fun _ : Unit => c)
      = 16 * Real.pi * (2 * α) ^ 2 := by
  refine le_antisymm ?_ (le_enclosingArea_brillLindquist (fun _ => hα) ())
  have h1 := isEnclosingAreaFloor_enclosingArea
    (measurable_brillLindquist (fun _ : Unit => α) fun _ => c)
    (continuousOn_brillLindquist (fun _ : Unit => α) fun _ => c) (fun _ => α) (fun _ => hα)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have h2 := sum_conformalSphereArea_le (α := fun _ : Unit => α) (c := fun _ => c)
    (fun _ => hα) fun i j hij => absurd (Subsingleton.elim i j) hij
  simpa using h1.trans h2

end Penrose

end
