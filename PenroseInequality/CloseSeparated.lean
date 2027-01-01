/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Archimedes
public import PenroseInequality.CloseAlgebra
public import PenroseInequality.EnclosingSharp
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Separated black holes: distance `0.61 M` is enough

Brill–Lindquist data with `S = ∑ α`, `M = 2 S`, and all distances at least `k S = 0.61 M`, where
`k = 61 / 50`. The coordinate spheres about `c i` of radius `α i / (1 + (1 - α i / S) / k)` have
total area at most `16π M²`. The average of `ψ⁴` over such a sphere is bounded by convexity, which
reduces to one outside charge, and by the averages of the inverse powers of the distance.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped RealInnerProductSpace

/-- The average of `(a + b / |x - c'|)⁴` over a sphere that does not contain the charge `c'`. -/
theorem integral_sphere_quartic_le {c c' : E3} {a b r : ℝ} (hr : 0 < r) (hD : r < dist c c') :
    ∫ ω : sphere (0 : E3) 1, (a + b * ‖c + r • (ω : E3) - c'‖⁻¹) ^ 4
        ∂(volume : Measure E3).toSphere
      ≤ 4 * π * quarticAvg a (b / dist c c') (r / dist c c') := by
  set D := dist c c' with hDdef
  have hD0 : 0 < D := hr.trans hD
  have hn : ‖c' - c‖ = D := by rw [hDdef, dist_comm, dist_eq_norm]
  set e : E3 := D⁻¹ • (c' - c) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, hn, norm_inv, norm_of_nonneg hD0.le, inv_mul_cancel₀ hD0.ne']
  have hdist : ∀ ω : sphere (0 : E3) 1, ‖c + r • (ω : E3) - c'‖ = chordDist D r ⟪(ω : E3), e⟫ := by
    intro ω
    rw [chordDist, ← sqrt_sq (norm_nonneg (c + r • (ω : E3) - c'))]
    congr 1
    have h1 : c + r • (ω : E3) - c' = r • (ω : E3) - (c' - c) := by abel
    have h2 : ⟪(ω : E3), c' - c⟫ = D * ⟪(ω : E3), e⟫ := by
      rw [he, real_inner_smul_right]
      field_simp
    rw [h1, norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere, hn, real_inner_smul_left, h2,
      norm_of_nonneg hr.le]
    ring
  have hF : ContinuousOn (fun t => (a + b * (chordDist D r t)⁻¹) ^ 4) (Icc (-1) 1) :=
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_inv_chordDist hr hD))).pow 4
  simp only [hdist]
  rw [archimedes he1 hF]
  have h := mul_le_mul_of_nonneg_left (integral_quartic_le (a := a) (b := b) hr hD)
    (by positivity : 0 ≤ 2 * π)
  linarith

theorem continuous_sphere_quartic {c c' : E3} {a b r : ℝ} (hr : 0 < r) (hD : r < dist c c') :
    Continuous fun ω : sphere (0 : E3) 1 => (a + b * ‖c + r • (ω : E3) - c'‖⁻¹) ^ 4 := by
  have h : ∀ ω : sphere (0 : E3) 1, ‖c + r • (ω : E3) - c'‖ ≠ 0 := by
    intro ω h0
    have h1 : c' = c + r • (ω : E3) := (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
    rw [h1, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_eq_of_mem_sphere,
      norm_of_nonneg hr.le, mul_one] at hD
    exact lt_irrefl _ hD
  exact (continuous_const.add (continuous_const.mul
    (Continuous.inv₀ (by fun_prop) h))).pow 4

variable {ι : Type*} [Fintype ι]

/-- The radius of the sphere about `c i`. -/
noncomputable def closeRadius (α : ι → ℝ) (i : ι) : ℝ :=
  α i / (1 + 50 / 61 * (1 - α i / ∑ k, α k))

section

variable {α : ι → ℝ} {c : ι → E3}

theorem share_le_one (hα : ∀ i, 0 < α i) (i : ι) : α i / ∑ k, α k ≤ 1 := by
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
  exact (div_le_one ((hα i).trans_le hiS)).2 hiS

theorem closeRadius_pos (hα : ∀ i, 0 < α i) (i : ι) : 0 < closeRadius α i := by
  have := share_le_one hα i
  exact div_pos (hα i) (by linarith)

theorem closeRadius_le (hα : ∀ i, 0 < α i) (i : ι) : closeRadius α i ≤ α i :=
  div_le_self (hα i).le (by linarith [share_le_one hα i])

/-- The area of one sphere. -/
theorem conformalSphereArea_close_le (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) (i : ι) :
    conformalSphereArea (brillLindquist α c) (c i) (closeRadius α i)
      ≤ 64 * π * (∑ k, α k) ^ 2 * ((α i / ∑ k, α k) ^ 2 * closeShare (α i / ∑ k, α k)) := by
  classical
  have hiS : α i ≤ ∑ k, α k := single_le_sum (fun k _ => (hα k).le) (mem_univ i)
  have hx1 := share_le_one hα i
  have hr := closeRadius_pos hα i
  have hrle := closeRadius_le hα i
  have hrdef : closeRadius α i = α i / (1 + 50 / 61 * (1 - α i / ∑ k, α k)) := rfl
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  set r := closeRadius α i
  set S := ∑ k, α k with hSdef
  have hS : 0 < S := (hα i).trans_le hiS
  set x := α i / S with hx
  have hx0 : 0 < x := div_pos (hα i) hS
  have hαx : α i = x * S := by rw [hx]; field_simp
  set β := 50 / 61 * (1 - x) with hβ
  have hβ0 : 0 ≤ β := by
    have := sub_nonneg.2 hx1
    positivity
  have hβ1 : 0 < 1 + β := by linarith
  have hself : ∀ ω : sphere (0 : E3) 1, α i / ‖c i + r • (ω : E3) - c i‖ = 1 + β := by
    intro ω
    rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_of_nonneg hr.le,
      hrdef]
    have := hα i
    field_simp
  have hz : r / (61 / 50 * S) = 50 * x / (111 - 50 * x) := by
    have h1 : 0 < 111 - 50 * x := by linarith
    have h2 : 1 + β = (111 - 50 * x) / 61 := by rw [hβ]; ring
    rw [hrdef, h2, hαx]
    field_simp
  have hz1 : 50 * x / (111 - 50 * x) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hfinal : 4 * π * (r ^ 2 * quarticAvg (2 + β) β (50 * x / (111 - 50 * x)))
      = 64 * π * S ^ 2 * (x ^ 2 * closeShare x) := by
    rw [closeShare, ← hβ, hrdef, hαx]
    generalize quarticAvg (2 + β) β (50 * x / (111 - 50 * x)) = q
    field_simp
    ring
  rw [← hfinal]
  have hψ : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (c i + r • (ω : E3))
      = (2 + β) + ∑ j ∈ univ.erase i, α j * ‖c i + r • (ω : E3) - c j‖⁻¹ := by
    intro ω
    rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i), hself]
    simp only [div_eq_mul_inv]
    ring
  rcases eq_or_lt_of_le hiS with hone | hlt
  · have hempty : univ.erase i = ∅ := by
      by_contra h
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := sum_pos (fun k (_ : k ∈ univ.erase i) => hα k) ⟨j, hj⟩
      linarith
    have hx2 : x = 1 := by rw [hx, hone, div_self hS.ne']
    have hβ2 : β = 0 := by rw [hβ, hx2]; ring
    have hq : quarticAvg (2 + β) β (50 * x / (111 - 50 * x)) = 2 ^ 4 := by
      rw [hβ2, quarticAvg]
      ring
    rw [hq]
    refine conformalSphereArea_le (fun ω => ?_) fun ω => ?_
    all_goals
      rw [hψ, hempty, hβ2]
      norm_num
  have hB : 0 < S - α i := by linarith
  have hsepi : ∀ j ∈ univ.erase i, 61 / 50 * S ≤ dist (c i) (c j) := fun j hj =>
    hsep i j (ne_of_mem_erase hj).symm
  have hrD : ∀ j ∈ univ.erase i, r < dist (c i) (c j) := fun j hj => by
    linarith [hsepi j hj]
  have hw : ∑ j ∈ univ.erase i, α j / (S - α i) = 1 := by
    rw [← sum_div, hsum, div_self hB.ne']
  have hpt : ∀ ω : sphere (0 : E3) 1, r ^ 2 * brillLindquist α c (c i + r • (ω : E3)) ^ 4
      ≤ r ^ 2 * ∑ j ∈ univ.erase i, α j / (S - α i)
        * ((2 + β) + (S - α i) * ‖c i + r • (ω : E3) - c j‖⁻¹) ^ 4 := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have h := Real.pow_arith_mean_le_arith_mean_pow (univ.erase i)
      (fun j => α j / (S - α i))
      (fun j => (2 + β) + (S - α i) * ‖c i + r • (ω : E3) - c j‖⁻¹)
      (fun j _ => div_nonneg (hα j).le hB.le) hw
      (fun j _ => by positivity) 4
    refine le_trans (le_of_eq ?_) h
    congr 1
    rw [hψ]
    simp only [mul_add]
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hw, one_mul, one_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    field_simp
  have hint : ∀ j ∈ univ.erase i, Integrable (fun ω : sphere (0 : E3) 1 => α j / (S - α i)
      * ((2 + β) + (S - α i) * ‖c i + r • (ω : E3) - c j‖⁻¹) ^ 4)
      (volume : Measure E3).toSphere := fun j hj =>
    (integrable_sphere (continuous_sphere_quartic hr (hrD j hj))).const_mul _
  calc conformalSphereArea (brillLindquist α c) (c i) r
      ≤ ∫ ω : sphere (0 : E3) 1, r ^ 2 * ∑ j ∈ univ.erase i, α j / (S - α i)
        * ((2 + β) + (S - α i) * ‖c i + r • (ω : E3) - c j‖⁻¹) ^ 4
          ∂(volume : Measure E3).toSphere :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
          ((integrable_finsetSum _ hint).const_mul _) (Eventually.of_forall hpt)
    _ = r ^ 2 * ∑ j ∈ univ.erase i, α j / (S - α i) * ∫ ω : sphere (0 : E3) 1,
        ((2 + β) + (S - α i) * ‖c i + r • (ω : E3) - c j‖⁻¹) ^ 4
          ∂(volume : Measure E3).toSphere := by
        rw [integral_const_mul, integral_finsetSum _ hint]
        simp only [integral_const_mul]
    _ ≤ r ^ 2 * ∑ j ∈ univ.erase i, α j / (S - α i)
        * (4 * π * quarticAvg (2 + β) β (50 * x / (111 - 50 * x))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (sq_nonneg r)
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hα j).le hB.le)
        have hDj := hsepi j hj
        have hkS : 0 < 61 / 50 * S := by positivity
        have hDj0 := hkS.trans_le hDj
        refine (integral_sphere_quartic_le hr (hrD j hj)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine quarticAvg_mono (by positivity) (by positivity) ?_ (by positivity) ?_ hz1
        · have h1 : β = (S - α i) / (61 / 50 * S) := by
            rw [hβ, hαx]
            field_simp
          rw [h1]
          gcongr
        · rw [← hz]
          gcongr
    _ = _ := by
        rw [← sum_mul, hw]
        ring

/-- The balls are disjoint. -/
theorem closeRadius_add_lt (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) {i j : ι} (hij : i ≠ j) :
    closeRadius α i + closeRadius α j < dist (c i) (c j) := by
  classical
  have h1 := hsep i j hij
  have h2 : ∑ k ∈ {i, j}, α k ≤ ∑ k, α k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hα k).le
  rw [sum_pair hij] at h2
  linarith [closeRadius_le hα i, closeRadius_le hα j, hα i, hα j]

/-- **Sharp Penrose inequality for black holes at distance at least `0.61 M`.** For
Brill–Lindquist data whose punctures are at mutual distance at least `(61 / 50) ∑ α = 0.61 M`, the
least enclosing area `A` satisfies `√(A / 16π) ≤ M`. -/
theorem brillLindquist_penrose_of_close [Nonempty ι] (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  rw [hM', penroseMass_le_iff (by positivity)]
  have hsum : ∑ i, α i / ∑ k, α k = 1 := by rw [← sum_div, div_self hS.ne']
  calc A ≤ ∑ i, conformalSphereArea (brillLindquist α c) (c i) (closeRadius α i) :=
        hA (closeRadius α) (closeRadius_pos hα) fun i j hij =>
          closedBall_disjoint_closedBall (closeRadius_add_lt hα hsep hij)
    _ ≤ ∑ i, 64 * π * (∑ k, α k) ^ 2
        * ((α i / ∑ k, α k) ^ 2 * closeShare (α i / ∑ k, α k)) :=
        sum_le_sum fun i _ => conformalSphereArea_close_le hα hsep i
    _ = 64 * π * (∑ k, α k) ^ 2
        * ∑ i, (α i / ∑ k, α k) ^ 2 * closeShare (α i / ∑ k, α k) := by rw [mul_sum]
    _ ≤ 64 * π * (∑ k, α k) ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (sum_closeShare_le (fun i => div_nonneg (hα i).le hS.le) hsum) (by positivity)
    _ = 16 * π * (2 * ∑ k, α k) ^ 2 := by ring

/-- The same for the defined least enclosing area, with no area hypothesis. -/
theorem brillLindquist_penrose_of_close_enclosingArea [Nonempty ι] (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → 61 / 50 * ∑ k, α k ≤ dist (c i) (c j)) {M : ℝ}
    (hM : HasConformalMass (brillLindquist α c) M) :
    penroseMass (enclosingArea (brillLindquist α c) c) ≤ M :=
  brillLindquist_penrose_of_close hα hsep (isEnclosingAreaFloor_enclosingArea
    (measurable_brillLindquist α c) (continuousOn_brillLindquist α c)) hM

end

end Penrose

end
