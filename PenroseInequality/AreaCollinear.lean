/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.RevolutionSurface
public import PenroseInequality.TightCluster
public import PenroseInequality.Sandwich

/-!
# A tight cluster on a line: the sharp bound for the least enclosing area

`tight_cluster_penrose` assumes that `A` is at most the area of every enclosing surface of
revolution. `RevolutionSurface` derives this from the coarea property, so the sharp inequality
`√(A / 16π) ≤ M` holds for the least enclosing area itself: any number of Brill–Lindquist holes,
any positive masses, on a line and within `M / 80` of their centre of mass.

* `Area.area_penrose_collinear`, `perimeter_penrose_collinear`: in terms of the centre of mass;
* `Area.area_penrose_collinear_diameter`: it is enough that all mutual distances are at most
  `M / 80`.

These data have `K = 0`, so this is a special case of Bray's theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {A : ℝ}

/-- For punctures `c i = m + z i • e` on a line, the coarea property implies the property used in
`tight_cluster_penrose`. -/
theorem IsCoareaFloor.isRevolutionFloor [Nonempty ι] (hA : IsCoareaFloor (brillLindquist α c) c A)
    {e m : E3} (he : ‖e‖ = 1) {z : ι → ℝ} (hc : ∀ i, c i = m + z i • e) :
    IsRevolutionFloor (brillLindquist α fun i => axisPoint (z i)) z A := by
  intro r r' hr' hr hz
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  have hpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < r t := fun t ht =>
    (abs_nonneg _).trans_lt (hz t ht (Classical.arbitrary ι))
  have hmem : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Set.Icc (-1 : ℝ) 1 := fun ω =>
    abs_le.1 (abs_inner_sphere_le he ω)
  have hcm : ∀ i, c i - m = z i • e := fun i => by rw [hc i, add_sub_cancel_left]
  have hnorm : ∀ i, ‖c i - m‖ = |z i| := fun i => by
    rw [hcm, norm_smul, he, mul_one, Real.norm_eq_abs]
  have hdist : ∀ (ω : sphere (0 : E3) 1) (i : ι),
      ‖m + r ⟪e, (ω : E3)⟫ • (ω : E3) - c i‖
        = ‖meridian (r ⟪e, (ω : E3)⟫) ⟪e, (ω : E3)⟫ - axisPoint (z i)‖ := by
    intro ω i
    have hx : ⟪e, (ω : E3)⟫ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 (hmem ω))
    rw [norm_meridian_sub _ hx, ← sqrt_sq (norm_nonneg (m + _ - c i))]
    congr 1
    rw [hc i, add_sub_add_left_eq_sub, norm_sub_sq_real, norm_smul, norm_smul, he,
      norm_eq_of_mem_sphere ω, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  have hval : ∀ ω : sphere (0 : E3) 1, brillLindquist α c (m + r ⟪e, (ω : E3)⟫ • (ω : E3))
      = brillLindquist α (fun i => axisPoint (z i))
        (meridian (r ⟪e, (ω : E3)⟫) ⟪e, (ω : E3)⟫) := fun ω => by
    simp only [brillLindquist, hdist]
  have hoff : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, 0 < r t ^ 2 - 2 * r t * (z i * t) + z i ^ 2 := by
    intro t ht i
    have h1 := hz t ht i
    have h2 : z i * t ≤ |z i| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ht)
    have h3 := mul_le_mul_of_nonneg_left h2 (hpos t ht).le
    nlinarith [sq_abs (z i), pow_pos (sub_pos.2 h1) 2]
  have hcont : ∀ ω : sphere (0 : E3) 1,
      ContinuousAt (brillLindquist α c) (m + r ⟪e, (ω : E3)⟫ • (ω : E3)) := by
    intro ω
    refine brillLindquist_continuousAt fun i hi => ?_
    have h1 := hdist ω i
    rw [hi, sub_self, norm_zero, norm_meridian_sub _
      ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 (hmem ω)))] at h1
    exact (sqrt_pos.2 (hoff _ (hmem ω) i)).ne h1
  have h := hA.le_revolution (brillLindquist_measurable α c) he m hr' hr hpos
    (fun i => by rw [hnorm]; exact hz _ (cosTo_mem he _) i) hcont
  simp only [hval] at h
  refine h.trans_eq ?_
  rw [revolutionArea]
  refine sphere_integral_comp_inner he (g := fun x => brillLindquist α
    (fun i => axisPoint (z i)) (meridian (r x) x) ^ 4
      * (r x * √(r x ^ 2 + (1 - x ^ 2) * r' x ^ 2))) ?_
  refine ContinuousOn.mul (ContinuousOn.pow ?_ 4) (by fun_prop)
  have h1 : Set.EqOn (fun x => brillLindquist α (fun i => axisPoint (z i)) (meridian (r x) x))
      (fun x => 1 + ∑ i, α i / √(r x ^ 2 - 2 * r x * (z i * x) + z i ^ 2))
      (Set.Icc (-1) 1) := fun x hx => by
    simp only [brillLindquist, norm_meridian_sub _
      ((sq_le_one_iff_abs_le_one x).2 (abs_le.2 hx))]
  refine ContinuousOn.congr ?_ h1
  exact continuousOn_const.add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.div (by fun_prop) fun x hx => (sqrt_pos.2 (hoff x hx i)).ne')

/-- **Sharp bound for a tight cluster on a line**, for the capacity. -/
theorem capacity_penrose_collinear [Nonempty ι] (hα : ∀ i, 0 < α i) {e m : E3} (he : ‖e‖ = 1)
    {z : ι → ℝ} (hc : ∀ i, c i = m + z i • e) (hcm : ∑ i, α i * z i = 0)
    (hz : ∀ i, |z i| ≤ (2 * ∑ k, α k) / 80) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  tight_cluster_penrose hα hcm (fun i => (hz i).trans_eq (by ring))
    ((isCoareaFloor_capacity _ c).isRevolutionFloor he hc) (brillLindquist_mass α _)

/-- **Sharp bound for a tight cluster on a line.** Any number of black holes with any positive
masses, on a line and within `M / 80` of their centre of mass `m`: `√(A / 16π) ≤ M` for the least
enclosing area. -/
theorem Area.area_penrose_collinear [Nonempty ι] (hα : ∀ i, 0 < α i) {e m : E3} (he : ‖e‖ = 1)
    {z : ι → ℝ} (hc : ∀ i, c i = m + z i • e) (hcm : ∑ i, α i * z i = 0)
    (hz : ∀ i, |z i| ≤ (2 * ∑ k, α k) / 80) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (capacity_penrose_collinear hα he hc hcm hz)

theorem perimeter_penrose_collinear [Nonempty ι] (hα : ∀ i, 0 < α i) {e m : E3} (he : ‖e‖ = 1)
    {z : ι → ℝ} (hc : ∀ i, c i = m + z i • e) (hcm : ∑ i, α i * z i = 0)
    (hz : ∀ i, |z i| ≤ (2 * ∑ k, α k) / 80) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (capacity_penrose_collinear hα he hc hcm hz)

/-- The same with a condition on mutual distances: the holes lie on a line, and all mutual
distances are at most `M / 80`. -/
theorem Area.area_penrose_collinear_diameter [Nonempty ι] (hα : ∀ i, 0 < α i) {e p : E3}
    (he : ‖e‖ = 1) {y : ι → ℝ} (hc : ∀ i, c i = p + y i • e)
    (hd : ∀ i j, dist (c i) (c j) ≤ (2 * ∑ k, α k) / 80) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  have hS : 0 < ∑ k, α k := sum_pos (fun i _ => hα i) univ_nonempty
  set S := ∑ k, α k with hSdef
  set g := (∑ k, α k * y k) / S with hg
  have hgS : g * S = ∑ k, α k * y k := div_mul_cancel₀ _ hS.ne'
  have hy : ∀ i j, |y i - y j| ≤ 2 * S / 80 := fun i j => by
    have h := hd i j
    rwa [hc i, hc j, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one,
      Real.norm_eq_abs] at h
  refine Area.area_penrose_collinear hα (m := p + g • e) (z := fun i => y i - g) he
    (fun i => ?_) ?_ fun i => ?_
  · rw [hc i, sub_smul]
    abel
  · simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [← hSdef, ← hgS]
    ring
  · have h1 : (y i - g) * S = ∑ k, α k * (y i - y k) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [← hSdef, sub_mul, hgS]
      ring
    have h2 : |y i - g| * S ≤ 2 * S / 80 * S := by
      rw [← abs_of_pos hS, ← abs_mul, abs_of_pos hS, h1]
      calc _ ≤ ∑ k, |α k * (y i - y k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, α k * (2 * S / 80) := sum_le_sum fun k _ => by
            rw [abs_mul, abs_of_pos (hα k)]
            exact mul_le_mul_of_nonneg_left (hy i k) (hα k).le
        _ = 2 * S / 80 * S := by rw [← sum_mul, ← hSdef, mul_comm]
    exact le_of_mul_le_mul_right h2 hS

end Penrose

end
