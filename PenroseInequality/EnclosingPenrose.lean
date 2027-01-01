/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.EnclosingArea
public import PenroseInequality.Punctures

/-!
# The `49 / 48` Penrose bound for the least enclosing area itself

`puncture_penrose_near_sharp` takes as a hypothesis that `A` satisfies the coarea floor. Here
`A` is the defined quantity `enclosingArea ψ c`, and no such hypothesis is left.
The constant `49 / 48` is not sharp, and the data are conformally flat: this is not the
general Penrose inequality.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {ρ : E3 → ℝ} {B : ℝ}

theorem measurable_punctureFactor (hi : Integrable ρ) : Measurable (punctureFactor α c ρ) := by
  have h1 : ∀ x, ∫ y, ρ y / ‖x - y‖ = ∫ y, hi.aestronglyMeasurable.mk ρ y / ‖x - y‖ := by
    intro x
    refine integral_congr_ae ?_
    filter_upwards [hi.aestronglyMeasurable.ae_eq_mk] with y hy
    rw [hy]
  have h2 : Measurable fun p : E3 × E3 =>
      hi.aestronglyMeasurable.mk ρ p.2 / ‖p.1 - p.2‖ :=
    (hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd).div
      (by fun_prop)
  have h3 : Measurable fun x => ∫ y, ρ y / ‖x - y‖ := by
    simp only [h1]
    exact (h2.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  unfold punctureFactor
  refine Measurable.add ?_ (h3.const_mul _)
  refine measurable_const.add (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact measurable_const.div (by fun_prop)

theorem punctureFactor_nonneg (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y) (x : E3) :
    0 ≤ punctureFactor α c ρ x := by
  have h1 : 0 ≤ ∑ i, α i / ‖x - c i‖ :=
    Finset.sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _)
  have h2 : 0 ≤ ∫ y, ρ y / ‖x - y‖ :=
    integral_nonneg fun y => div_nonneg (h0 y) (norm_nonneg _)
  rw [punctureFactor]
  positivity

/-- The conformal factor is bounded on compact sets that avoid the punctures. -/
theorem exists_punctureFactor_le (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    {C : Set E3} (hC : IsCompact C) (hc : ∀ i, c i ∉ C) :
    ∃ D, ∀ x ∈ C, punctureFactor α c ρ x ≤ D := by
  have h1 : ContinuousOn (fun x => ∑ i, α i / ‖x - c i‖) C := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_of_mem_of_not_mem hx (hc i)))
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn h1
  refine ⟨1 + D + (4 * Real.pi)⁻¹ * ((∫ y, ρ y) + 1 * (B * invSqMass + ∫ y, ρ y)),
    fun x hx => ?_⟩
  have h2 := (le_abs_self _).trans (hD x hx)
  have h3 := (density_error h0 hB hi one_pos x).2.2
  have h4 : ∫ y, ρ y * plum 1 (x - y) ≤ ∫ y, ρ y := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun y => mul_nonneg (h0 y) (plum_pos one_pos _).le) hi
      (Eventually.of_forall fun y => ?_)
    have h5 := plum_le one_pos (x - y)
    rw [div_one] at h5
    exact mul_le_of_le_one_right (h0 y) h5
  have h5 : ∫ y, ρ y / ‖x - y‖ ≤ (∫ y, ρ y) + 1 * (B * invSqMass + ∫ y, ρ y) := by linarith
  rw [punctureFactor]
  gcongr

theorem finiteAwayFrom_punctureFactor (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) :
    FiniteAwayFrom (areaWeight (punctureFactor α c ρ)) c := by
  intro C hC hc
  obtain ⟨D, hD⟩ := exists_punctureFactor_le (α := α) h0 hB hi hC hc
  have h1 : ∫⁻ x in C, areaWeight (punctureFactor α c ρ) x
      ≤ ∫⁻ _x in C, ENNReal.ofReal (D ^ 4) := by
    refine setLIntegral_mono' hC.measurableSet fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact pow_le_pow_left₀ (punctureFactor_nonneg hα h0 x) (hD x hx) 4
  refine ne_top_of_le_ne_top ?_ h1
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.measure_lt_top.ne

/-- The infimum defining the least enclosing area of puncture data is finite. -/
theorem enclosingContent_punctureFactor_ne_top (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) :
    enclosingContent (areaWeight (punctureFactor α c ρ)) c ≠ ∞ :=
  enclosingContent_ne_top ((measurable_punctureFactor hi).pow_const 4).ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top) (finiteAwayFrom_punctureFactor hα h0 hB hi)

/-- The least enclosing area of puncture data satisfies the coarea floor. -/
theorem isCoareaFloor_punctureFactor (hα : ∀ i, 0 < α i) (h0 : ∀ y, 0 ≤ ρ y)
    (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ) :
    IsCoareaFloor (punctureFactor α c ρ) c (enclosingArea (punctureFactor α c ρ) c) :=
  isCoareaFloor_enclosingArea (measurable_punctureFactor hi)
    (finiteAwayFrom_punctureFactor hα h0 hB hi)

/-- **Puncture data with `K ≠ 0`, no floor hypothesis.** Any number of punctures at any
distance, positive masses, bounded integrable source `ρ ≥ 0`: the least enclosing area `A`
and the ADM energy `M` satisfy `√(A / 16π) ≤ (49 / 48) M`. -/
theorem puncture_penrose_enclosingArea [Nonempty ι] {M : ℝ} (hα : ∀ i, 0 < α i)
    (h0 : ∀ y, 0 ≤ ρ y) (hB : ∀ y, ρ y ≤ B) (hi : Integrable ρ)
    (hM : HasConformalMass (punctureFactor α c ρ) M) :
    penroseMass (enclosingArea (punctureFactor α c ρ) c) ≤ 49 / 48 * M :=
  puncture_penrose_near_sharp hα h0 hB hi (isCoareaFloor_punctureFactor hα h0 hB hi) hM

/-- **Brill–Lindquist data at any distance, no floor hypothesis.** -/
theorem brillLindquist_penrose_enclosingArea [Nonempty ι] {M : ℝ} (hα : ∀ i, 0 < α i)
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass (enclosingArea (brillLindquist α c) c) ≤ 49 / 48 * M := by
  rw [← punctureFactor_zero] at hM ⊢
  exact puncture_penrose_enclosingArea hα (fun _ => le_rfl) (fun _ => le_rfl)
    (integrable_zero _ _ _) hM

end Penrose

end
