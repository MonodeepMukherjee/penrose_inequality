/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Many black holes: Brill–Lindquist data

`g = ψ⁴ δ` on `ℝ³` minus points `c i`, with `ψ = 1 + ∑ i, α i / |x - c i|` and `α i > 0`.
These data are time-symmetric and scalar flat, with one minimal sphere around each puncture
when the punctures are far apart. The ADM mass is `M = 2 ∑ α i`.

Here `A` is the least area of a surface enclosing all punctures. If holes are close enough to
share a common horizon, that horizon can have larger area than `A`. The least area `A`
is at most the total area of the coordinate spheres `|x - c i| = α i`. When all distances are
at least `3 ∑ α i = (3 / 2) M`, we show that this total is at most `16π M²`. So the sharp
inequality holds for any number of such black holes, with any positive masses.
The constant `3` is what makes the one-variable inequality `mul_pow_four_le_one` true.

This is a special case of Bray's theorem. The least enclosing area satisfies the hypothesis
`IsEnclosingAreaFloor`, by `isCoareaFloor_area` in `PenroseInequality.Sandwich`.
`PenroseInequality.CloserHoles` needs only distance
`√2 ∑ α i`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `x (1 + (1 - x) / 4)⁴ ≤ 1` on `[0, 1]`, with equality at `x = 1`. -/
theorem mul_pow_four_le_one {x : ℝ} (hx1 : x ≤ 1) : x * (1 + (1 - x) / 4) ^ 4 ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 5 - 4 * y := ⟨(5 - x) / 4, by ring⟩
  have hy : 1 ≤ y := by linarith
  have h : 0 ≤ (y - 1) ^ 2 * (4 * y ^ 3 + 3 * y ^ 2 + 2 * y + 1) := by positivity
  nlinarith [h]

/-- Area of the unit sphere of `ℝ³`. -/
theorem sphere_measure_univ : (volume : Measure E3).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/-- Area of the coordinate sphere `|x - c| = r` in the metric `ψ⁴ δ`. -/
noncomputable def conformalSphereArea (ψ : E3 → ℝ) (c : E3) (r : ℝ) : ℝ :=
  ∫ ω : sphere (0 : E3) 1, r ^ 2 * ψ (c + r • (ω : E3)) ^ 4 ∂(volume : Measure E3).toSphere

theorem conformalSphereArea_nonneg (ψ : E3 → ℝ) (c : E3) (r : ℝ) :
    0 ≤ conformalSphereArea ψ c r :=
  integral_nonneg fun _ => by positivity

theorem conformalSphereArea_le {ψ : E3 → ℝ} {c : E3} {r B : ℝ}
    (h0 : ∀ ω : sphere (0 : E3) 1, 0 ≤ ψ (c + r • (ω : E3)))
    (hB : ∀ ω : sphere (0 : E3) 1, ψ (c + r • (ω : E3)) ≤ B) :
    conformalSphereArea ψ c r ≤ 4 * π * (r ^ 2 * B ^ 4) := by
  calc conformalSphereArea ψ c r
      ≤ ∫ _ω : sphere (0 : E3) 1, r ^ 2 * B ^ 4 ∂(volume : Measure E3).toSphere := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
          (integrable_const _) (Eventually.of_forall fun ω => ?_)
        have := pow_le_pow_left₀ (h0 ω) (hB ω) 4
        exact mul_le_mul_of_nonneg_left this (sq_nonneg r)
    _ = 4 * π * (r ^ 2 * B ^ 4) := by
        rw [integral_const, sphere_measure_univ, smul_eq_mul]

variable {ι : Type*} [Fintype ι]

/-- The Brill–Lindquist conformal factor. -/
noncomputable def brillLindquist (α : ι → ℝ) (c : ι → E3) (x : E3) : ℝ :=
  1 + ∑ i, α i / ‖x - c i‖

/-- `M` is the ADM mass of `ψ⁴ δ`: `ψ = 1 + M / (2 |x|) + o(1 / |x|)` at infinity. -/
def HasConformalMass (ψ : E3 → ℝ) (M : ℝ) : Prop :=
  Tendsto (fun x => 2 * ‖x‖ * (ψ x - 1)) (Bornology.cobounded E3) (𝓝 M)

theorem tendsto_norm_div_norm_sub (c : E3) :
    Tendsto (fun x : E3 => ‖x‖ / ‖x - c‖) (Bornology.cobounded E3) (𝓝 1) := by
  have h1 : Tendsto (fun x : E3 => ‖x - c‖) (Bornology.cobounded E3) atTop := by
    refine tendsto_atTop_mono (fun x => norm_sub_norm_le x c) ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
  have h2 : Tendsto (fun x : E3 => ‖c‖ / ‖x - c‖) (Bornology.cobounded E3) (𝓝 0) :=
    h1.const_div_atTop _
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
  filter_upwards [h1.eventually_gt_atTop 0] with x hx
  rw [Real.dist_eq, div_sub_one hx.ne', abs_div, abs_of_pos hx]
  gcongr
  simpa using abs_norm_sub_norm_le x (x - c)

/-- The ADM mass of Brill–Lindquist data is `2 ∑ α i`. -/
theorem brillLindquist_mass (α : ι → ℝ) (c : ι → E3) :
    HasConformalMass (brillLindquist α c) (2 * ∑ i, α i) := by
  have h := (tendsto_finsetSum univ fun i _ =>
    (tendsto_norm_div_norm_sub (c i)).const_mul (α i)).const_mul 2
  simp only [mul_one] at h
  refine h.congr fun x => ?_
  rw [brillLindquist, add_sub_cancel_left, mul_assoc, mul_sum univ _ ‖x‖]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- On the sphere of radius `α i` about `c i`, with all distances at least `3 ∑ α`, the
conformal factor is at most `2 (1 + (1 - α i / ∑ α) / 4)`. -/
theorem brillLindquist_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 3 * ∑ k, α k ≤ dist (c i) (c j)) (i : ι)
    (ω : sphere (0 : E3) 1) :
    brillLindquist α c (c i + α i • (ω : E3)) ≤ 2 * (1 + (1 - α i / ∑ k, α k) / 4) := by
  classical
  have hω : ‖(ω : E3)‖ = 1 := norm_eq_of_mem_sphere ω
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
  have hS : 0 < ∑ k, α k := (hα i).trans_le hiS
  have hself : α i / ‖c i + α i • (ω : E3) - c i‖ = 1 := by
    rw [add_sub_cancel_left, norm_smul, hω, mul_one, norm_of_nonneg (hα i).le,
      div_self (hα i).ne']
  have hother : ∀ j ∈ univ.erase i,
      α j / ‖c i + α i • (ω : E3) - c j‖ ≤ α j / (2 * ∑ k, α k) := by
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
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  calc brillLindquist α c (c i + α i • (ω : E3))
      = 1 + (1 + ∑ j ∈ univ.erase i, α j / ‖c i + α i • (ω : E3) - c j‖) := by
        rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i), hself]
    _ ≤ 1 + (1 + ∑ j ∈ univ.erase i, α j / (2 * ∑ k, α k)) := by
        have := sum_le_sum hother
        linarith
    _ = 2 * (1 + (1 - α i / ∑ k, α k) / 4) := by
        rw [← sum_div, hsum]
        field_simp
        ring

/-- The spheres `|x - c i| = α i` have total area at most `16π M²`, where `M = 2 ∑ α`. -/
theorem sum_conformalSphereArea_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 3 * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ 16 * π * (2 * ∑ k, α k) ^ 2 := by
  have key : ∀ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ 64 * π * (∑ k, α k) * α i := by
    intro i
    have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
    have hS : 0 < ∑ k, α k := (hα i).trans_le hiS
    have h1 := mul_pow_four_le_one ((div_le_one hS).2 hiS)
    have hpos : ∀ ω : sphere (0 : E3) 1,
        0 ≤ brillLindquist α c (c i + α i • (ω : E3)) := fun ω =>
      add_nonneg zero_le_one (sum_nonneg fun j _ => div_nonneg (hα j).le (norm_nonneg _))
    refine (conformalSphereArea_le hpos (brillLindquist_le hα hsep i)).trans ?_
    have h2 : 0 ≤ 64 * π * (∑ k, α k) * α i := by
      have := hα i
      positivity
    calc 4 * π * (α i ^ 2 * (2 * (1 + (1 - α i / ∑ k, α k) / 4)) ^ 4)
        = 64 * π * (∑ k, α k) * α i
            * (α i / (∑ k, α k) * (1 + (1 - α i / ∑ k, α k) / 4) ^ 4) := by
          field_simp
          ring
      _ ≤ 64 * π * (∑ k, α k) * α i := mul_le_of_le_one_right h2 h1
  calc ∑ i, conformalSphereArea (brillLindquist α c) (c i) (α i)
      ≤ ∑ i, 64 * π * (∑ k, α k) * α i := sum_le_sum fun i _ => key i
    _ = 16 * π * (2 * ∑ k, α k) ^ 2 := by
        rw [← mul_sum]
        ring

/-- `A` is at most the total area of every family of disjoint coordinate spheres, one around
each puncture (the closed balls are disjoint). The least area enclosing the punctures has this
property; see `isCoareaFloor_area` in `PenroseInequality.Sandwich`. -/
def IsEnclosingAreaFloor (ψ : E3 → ℝ) (c : ι → E3) (A : ℝ) : Prop :=
  ∀ r : ι → ℝ, (∀ i, 0 < r i) →
    Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) →
    A ≤ ∑ i, conformalSphereArea ψ (c i) (r i)

/-- **Sharp Penrose inequality for any number of separated black holes.** For
Brill–Lindquist data whose punctures are at mutual distance at least `3 ∑ α = (3 / 2) M`, the
least enclosing area `A` satisfies `√(A / 16π) ≤ M`. The least enclosing area satisfies
`hA` by `isCoareaFloor_area`. -/
theorem brillLindquist_penrose {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 3 * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [hM', penroseMass_le_iff (by positivity)]
  refine (hA α hα fun i j hij => closedBall_disjoint_closedBall ?_).trans
    (sum_conformalSphereArea_le hα hsep)
  have h1 := hsep i j hij
  have h2 : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
  have h3 : α j ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ j)
  linarith [hα i]

end Penrose

end
