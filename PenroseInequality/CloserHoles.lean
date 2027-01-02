/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.BrillLindquist
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Closer black holes: Brill–Lindquist data at distance `M / √2`

`PenroseInequality.BrillLindquist` proves the sharp inequality when the punctures are at mutual
distance at least `3 ∑ α = (3 / 2) M`. Here the distance is only `√2 ∑ α = M / √2`.

The pointwise bound on the conformal factor is replaced by an `L⁴` bound on each sphere:

* the mean of `|x - c'|⁻⁴` over the sphere of radius `r < |c - c'|` about `c` is exactly
  `(|c - c'|² - r²)⁻²` (`integral_sphere_inv_norm_pow_four`). We expand in powers of the cosine
  and compute each moment from a Gaussian integral, in Cartesian and in polar coordinates;
* weighted Jensen for `t⁴` bounds the area of a sphere about one puncture
  (`conformalSphereArea_brillLindquist_le`);
* the radii `closerRadius` and the inequality `∑ (3 xᵢ² - 2 xᵢ³) ≤ 1` bound the total area.

This is a special case of Bray's theorem on time-symmetric data. It is not the general Penrose
inequality. Below `√2` the `L⁴` estimate fails for very unequal masses, but the inequality
itself does not. The area `A` enters through the hypothesis `IsEnclosingAreaFloor`. The least
area enclosing the punctures has this property: see `area_penrose_closer` in
`PenroseInequality.Sandwich`.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Metric
open scoped RealInnerProductSpace

/-- Half-line Gaussian moments. -/
noncomputable def halfMoment (n : ℕ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ n * exp (-y ^ 2)

theorem halfMoment_eq (n : ℕ) : halfMoment n = 1 / 2 * Gamma ((n + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := n) two_pos
    (by have := n.cast_nonneg (α := ℝ); linarith)
  simpa [halfMoment] using h

theorem halfMoment_pos (n : ℕ) : 0 < halfMoment n := by
  rw [halfMoment_eq]
  have := Gamma_pos_of_pos (s := ((n : ℝ) + 1) / 2) (by positivity)
  positivity

theorem halfMoment_add_two (n : ℕ) : halfMoment (n + 2) = (n + 1) / 2 * halfMoment n := by
  rw [halfMoment_eq, halfMoment_eq]
  have h := Gamma_add_one (s := ((n : ℝ) + 1) / 2) (by positivity)
  have e : ((((n + 2 : ℕ) : ℝ)) + 1) / 2 = ((n : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [e, h]
  ring

/-- Full-line moments, even case. -/
theorem integral_even_moment (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) * exp (-y ^ 2) = 2 * halfMoment (2 * k) := by
  have h := integral_comp_abs (f := fun y : ℝ => y ^ (2 * k) * exp (-y ^ 2))
  simpa [pow_mul, halfMoment] using h

/-- Full-line moments, odd case. -/
theorem integral_odd_moment (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k + 1) * exp (-y ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y ^ (2 * k + 1) * exp (-y ^ 2)) volume
  have h2 : ∀ y : ℝ, (-y) ^ (2 * k + 1) * exp (-(-y) ^ 2)
      = -(y ^ (2 * k + 1) * exp (-y ^ 2)) := fun y => by
    rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]; ring
  simp only [h2, integral_neg] at h
  linarith

/-- Cartesian evaluation of the Gaussian moments on `E3`. -/
theorem integral_coord_moment (n : ℕ) :
    ∫ x : E3, x 0 ^ n * exp (-‖x‖ ^ 2) = (∫ y : ℝ, y ^ n * exp (-y ^ 2)) * π := by
  have hg : ∫ y : ℝ, exp (-y ^ 2) = √π := by simpa using integral_gaussian 1
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin 3) (𝕜 := ℝ) (E := fun _ => ℝ)
    (fun i y => if i = 0 then y ^ n * exp (-y ^ 2) else exp (-y ^ 2))
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'] at h
  simp only [Fin.prod_univ_three] at h
  simp only [ite_true, Fin.isValue, one_ne_zero, ite_false, hg, Fin.reduceEq] at h
  rw [mul_assoc, mul_self_sqrt pi_pos.le] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    neg_add, exp_add]
  simp
  ring

/-- Gaussian moments in any unit direction. -/
theorem integral_inner_moment {u : E3} (hu : ‖u‖ = 1) (n : ℕ) :
    ∫ x : E3, ⟪u, x⟫ ^ n * exp (-‖x‖ ^ 2) = (∫ y : ℝ, y ^ n * exp (-y ^ 2)) * π := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := E3) (ι := Fin 3) (by simp) (v := fun _ => u) (s := {0})
    (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi hj
      simp [hu])
  rw [← integral_coord_moment, ← b.measurePreserving_repr.integral_comp
    b.repr.toHomeomorph.measurableEmbedding (fun y : E3 => y 0 ^ n * exp (-‖y‖ ^ 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h1 : b.repr x 0 = ⟪u, x⟫ := by rw [b.repr_apply_apply, hb 0 rfl]
  simp only [h1, b.repr.norm_map]

/-- Polar evaluation of the Gaussian moments on `E3`. -/
theorem integral_inner_moment_polar (u : E3) (n : ℕ) :
    ∫ x : E3, ⟪u, x⟫ ^ n * exp (-‖x‖ ^ 2)
      = (∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ n ∂(volume : Measure E3).toSphere)
        * halfMoment (n + 2) := by
  set μ : Measure E3 := volume
  have h3 : Module.finrank ℝ E3 - 1 = 2 := by simp
  have hm := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)
    (fun p : sphere (0 : E3) 1 × Ioi (0 : ℝ) =>
      ⟪u, (p.1 : E3)⟫ ^ n * ((p.2 : ℝ) ^ n * exp (-(p.2 : ℝ) ^ 2)))
  rw [integral_prod_mul (f := fun ω : sphere (0 : E3) 1 => ⟪u, (ω : E3)⟫ ^ n)
    (g := fun y : Ioi (0 : ℝ) => (y : ℝ) ^ n * exp (-(y : ℝ) ^ 2)), h3] at hm
  have hr : ∫ y : Ioi (0 : ℝ), (y : ℝ) ^ n * exp (-(y : ℝ) ^ 2) ∂(Measure.volumeIoiPow 2)
      = halfMoment (n + 2) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi
        fun a : ℝ => Real.toNNReal (a ^ 2) • (a ^ n * exp (-a ^ 2)), halfMoment]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg x), smul_eq_mul]
    ring
  rw [hr] at hm
  have he : ∫ x : E3, ⟪u, x⟫ ^ n * exp (-‖x‖ ^ 2) ∂μ
      = ∫ x in ({0}ᶜ : Set E3), ⟪u, x⟫ ^ n * exp (-‖x‖ ^ 2) ∂μ := by
    rw [restrict_compl_singleton]
  rw [← hm, he, ← integral_subtype_comap (measurableSet_singleton (0 : E3)).compl
    (fun x : E3 => ⟪u, x⟫ ^ n * exp (-‖x‖ ^ 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : ‖(x : E3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
    inner_smul_right, mul_pow, inv_pow]
  field_simp

theorem sphere_even_moment {u : E3} (hu : ‖u‖ = 1) (k : ℕ) :
    ∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ (2 * k) ∂(volume : Measure E3).toSphere
      = 4 * π / (2 * k + 1) := by
  have h := integral_inner_moment_polar u (2 * k)
  rw [integral_inner_moment hu, integral_even_moment, halfMoment_add_two] at h
  have := halfMoment_pos (2 * k)
  push_cast at h
  rw [eq_div_iff (by positivity)]
  refine mul_right_cancel₀ this.ne' ?_
  linarith

theorem sphere_odd_moment {u : E3} (hu : ‖u‖ = 1) (k : ℕ) :
    ∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ (2 * k + 1) ∂(volume : Measure E3).toSphere
      = 0 := by
  have h := integral_inner_moment_polar u (2 * k + 1)
  rw [integral_inner_moment hu, integral_odd_moment, zero_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (halfMoment_pos _).ne'

theorem abs_inner_sphere_le {u : E3} (hu : ‖u‖ = 1) (ω : sphere (0 : E3) 1) :
    |⟪u, (ω : E3)⟫| ≤ 1 := by
  simpa [hu, norm_eq_of_mem_sphere ω] using abs_real_inner_le_norm u (ω : E3)

/-- `∑ (n + 1) qⁿ = (1 - q)⁻²`. -/
theorem hasSum_succ_mul_geometric {q : ℝ} (hq : |q| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) (1 / (1 - q) ^ 2) := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q) hq).add
    (hasSum_geometric_of_norm_lt_one (ξ := q) hq)
  have h1 : 1 - q ≠ 0 := by linarith [(abs_lt.1 hq).2] |> fun h : 0 < 1 - q => h.ne'
  convert h using 1
  · ext n; ring
  · field_simp; ring

/-- The spherical integral `∫ (1 - s ⟨u, ω⟩)⁻² = 4π / (1 - s²)`. -/
theorem integral_sphere_kernel {u : E3} (hu : ‖u‖ = 1) {s : ℝ} (hs : |s| < 1) :
    ∫ ω : sphere (0 : E3) 1, 1 / (1 - s * ⟪u, (ω : E3)⟫) ^ 2 ∂(volume : Measure E3).toSphere
      = 4 * π / (1 - s ^ 2) := by
  have hst : ∀ ω : sphere (0 : E3) 1, |s * ⟪u, (ω : E3)⟫| ≤ |s| := fun ω => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) (abs_inner_sphere_le hu ω)
  have hb := hasSum_succ_mul_geometric (q := |s|) (by rwa [abs_abs])
  have h := hasSum_integral_of_dominated_convergence (μ := (volume : Measure E3).toSphere)
    (F := fun (n : ℕ) (ω : sphere (0 : E3) 1) => ((n : ℝ) + 1) * (s * ⟪u, (ω : E3)⟫) ^ n)
    (f := fun ω => 1 / (1 - s * ⟪u, (ω : E3)⟫) ^ 2)
    (fun n _ => ((n : ℝ) + 1) * |s| ^ n)
    (fun n => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
      have := hst ω
      gcongr)
    (Filter.Eventually.of_forall fun _ => hb.summable) (integrable_const _)
    (Filter.Eventually.of_forall fun ω => hasSum_succ_mul_geometric ((hst ω).trans_lt hs))
  simp only [mul_pow, integral_const_mul] at h
  have hs2 : ‖s ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_lt_one₀ (abs_nonneg s) hs two_ne_zero
  have he := (hasSum_geometric_of_norm_lt_one hs2).mul_left (4 * π)
  refine h.unique ?_
  rw [div_eq_mul_inv, ← add_zero (4 * π * _)]
  refine HasSum.even_add_odd ?_ ?_
  · convert he using 1
    ext k
    rw [sphere_even_moment hu, pow_mul]
    push_cast
    field_simp
  · simp only [sphere_odd_moment hu, mul_zero]
    exact hasSum_zero

/-- **Spherical mean of `|x - c'|⁻⁴`** over the sphere of radius `r < |c - c'|` about `c`:
it equals `(|c - c'|² - r²)⁻²`. -/
theorem integral_sphere_inv_norm_pow_four {c c' : E3} {r : ℝ} (h0 : 0 ≤ r)
    (hr : r < dist c c') :
    ∫ ω : sphere (0 : E3) 1, 1 / ‖c + r • (ω : E3) - c'‖ ^ 4 ∂(volume : Measure E3).toSphere
      = 4 * π / (dist c c' ^ 2 - r ^ 2) ^ 2 := by
  set d := dist c c' with hd
  have hd0 : 0 < d := h0.trans_lt hr
  have hnd : ‖c' - c‖ = d := by rw [hd, dist_comm, dist_eq_norm]
  have hlt : 0 < d ^ 2 - r ^ 2 := by nlinarith
  have hp : 0 < d ^ 2 + r ^ 2 := by positivity
  have hu : ‖d⁻¹ • (c' - c)‖ = 1 := by
    rw [norm_smul, hnd, norm_of_nonneg (by positivity), inv_mul_cancel₀ hd0.ne']
  have hs : |2 * r * d / (d ^ 2 + r ^ 2)| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hp]
    nlinarith [sq_pos_of_pos (sub_pos.2 hr)]
  have hpt : ∀ ω : sphere (0 : E3) 1, 1 / ‖c + r • (ω : E3) - c'‖ ^ 4
      = 1 / (d ^ 2 + r ^ 2) ^ 2 *
        (1 / (1 - 2 * r * d / (d ^ 2 + r ^ 2) * ⟪d⁻¹ • (c' - c), (ω : E3)⟫) ^ 2) := by
    intro ω
    have h1 : ‖c + r • (ω : E3) - c'‖ ^ 2
        = (d ^ 2 + r ^ 2) *
          (1 - 2 * r * d / (d ^ 2 + r ^ 2) * ⟪d⁻¹ • (c' - c), (ω : E3)⟫) := by
      have h2 : c + r • (ω : E3) - c' = r • (ω : E3) - (c' - c) := by abel
      rw [h2, norm_sub_sq_real, norm_smul, hnd, norm_eq_of_mem_sphere ω, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm, norm_of_nonneg h0]
      field_simp
      ring
    rw [show 4 = 2 * 2 from rfl, pow_mul, h1, mul_pow, one_div_mul_one_div]
  simp only [hpt]
  rw [integral_const_mul, integral_sphere_kernel hu hs]
  have h3 : 1 - (2 * r * d / (d ^ 2 + r ^ 2)) ^ 2
      = (d ^ 2 - r ^ 2) ^ 2 / (d ^ 2 + r ^ 2) ^ 2 := by
    field_simp
    ring
  rw [h3]
  field_simp

/-- Weighted Jensen inequality for `t⁴`, in homogeneous form. -/
theorem sum_mul_pow_four_le {ι : Type*} (s : Finset ι) {b z : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∑ i ∈ s, b i * z i) ^ 4 ≤ (∑ i ∈ s, b i) ^ 3 * ∑ i ∈ s, b i * z i ^ 4 := by
  have hB0 : 0 ≤ ∑ i ∈ s, b i := sum_nonneg hb
  rcases hB0.eq_or_lt with hB | hB
  · have h := (sum_eq_zero_iff_of_nonneg hb).1 hB.symm
    rw [← hB, sum_eq_zero fun i hi => by rw [h i hi, zero_mul]]
    simp
  · have h := Real.pow_arith_mean_le_arith_mean_pow s (fun i => b i / ∑ k ∈ s, b k) z
      (fun i hi => div_nonneg (hb i hi) hB0) (by rw [← sum_div, div_self hB.ne']) hz 4
    simp only [div_mul_eq_mul_div, ← sum_div] at h
    rw [div_pow, div_le_div_iff₀ (by positivity) hB] at h
    refine le_of_mul_le_mul_right (h.trans_eq ?_) hB
    ring

variable {ι : Type*} [Fintype ι]

/-- Area of a coordinate sphere about one puncture, for any positions of the others outside
it. The proof is weighted Jensen for `t⁴` combined with the exact spherical mean. -/
theorem conformalSphereArea_brillLindquist_le [DecidableEq ι] {α : ι → ℝ} {c : ι → E3}
    (hα : ∀ i, 0 ≤ α i) (i : ι) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ j, j ≠ i → r < dist (c i) (c j)) :
    conformalSphereArea (brillLindquist α c) (c i) r ≤ 4 * π * (r ^ 2 *
      (1 + α i / r + ∑ j ∈ univ.erase i, α j / √(dist (c i) (c j) ^ 2 - r ^ 2)) ^ 4) := by
  set q : ι → ℝ := fun j => √(dist (c i) (c j) ^ 2 - r ^ 2) with hq
  set b : ι → ℝ := fun j => if j = i then 1 + α i / r else α j / q j with hb
  set z : ι → sphere (0 : E3) 1 → ℝ := fun j ω =>
    if j = i then 1 else q j / ‖c i + r • (ω : E3) - c j‖ with hz
  have hpos : ∀ j, j ≠ i → 0 < dist (c i) (c j) ^ 2 - r ^ 2 := fun j hj => by
    have := hr j hj
    nlinarith
  have hq0 : ∀ j, j ≠ i → 0 < q j := fun j hj => Real.sqrt_pos.2 (hpos j hj)
  have hn : ∀ j, j ≠ i → ∀ ω : sphere (0 : E3) 1, ‖c i + r • (ω : E3) - c j‖ ≠ 0 := by
    intro j hj ω h
    have h1 : c j = c i + r • (ω : E3) := (sub_eq_zero.1 (norm_eq_zero.1 h)).symm
    have h2 := hr j hj
    rw [h1, dist_self_add_right, norm_smul, norm_eq_of_mem_sphere ω, mul_one,
      norm_of_nonneg hr0.le] at h2
    exact lt_irrefl _ h2
  have hb0 : ∀ j ∈ Finset.univ, 0 ≤ b j := by
    intro j _
    simp only [hb]
    split_ifs
    · have := hα i
      positivity
    · exact div_nonneg (hα j) (Real.sqrt_nonneg _)
  have hz0 : ∀ ω, ∀ j ∈ Finset.univ, 0 ≤ z j ω := by
    intro ω j _
    simp only [hz]
    split_ifs
    · exact zero_le_one
    · positivity
  have hB : ∑ j, b j = 1 + α i / r + ∑ j ∈ univ.erase i, α j / q j := by
    rw [← add_sum_erase univ b (mem_univ i)]
    congr 1
    · simp [hb]
    · exact sum_congr rfl fun j hj => by simp [hb, ne_of_mem_erase hj]
  have hψ : ∀ ω : sphere (0 : E3) 1,
      brillLindquist α c (c i + r • (ω : E3)) = ∑ j, b j * z j ω := by
    intro ω
    rw [brillLindquist, ← add_sum_erase univ _ (mem_univ i),
      ← add_sum_erase univ (fun j => b j * z j ω) (mem_univ i), ← add_assoc]
    congr 1
    · simp [hb, hz, norm_smul, norm_eq_of_mem_sphere ω, abs_of_pos hr0]
    · refine sum_congr rfl fun j hj => ?_
      have hj := ne_of_mem_erase hj
      have h1 := (hq0 j hj).ne'
      have h2 := hn j hj ω
      simp only [hb, hz, hj, ite_false]
      field_simp
  have hzi : ∀ j, ∫ ω, z j ω ^ 4 ∂(volume : Measure E3).toSphere = 4 * π := by
    intro j
    by_cases hj : j = i
    · simp only [hz, hj, ite_true, one_pow]
      rw [integral_const, sphere_measure_univ, smul_eq_mul, mul_one]
    · have h4 : q j ^ 4 = (dist (c i) (c j) ^ 2 - r ^ 2) ^ 2 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (hpos j hj).le]
      have h5 : ∀ ω, z j ω ^ 4 = q j ^ 4 * (1 / ‖c i + r • (ω : E3) - c j‖ ^ 4) := by
        intro ω
        simp only [hz, hj, ite_false]
        rw [div_pow, div_eq_mul_one_div]
      simp only [h5]
      have h6 := hpos j hj
      rw [integral_const_mul, integral_sphere_inv_norm_pow_four hr0.le (hr j hj), h4]
      field_simp
  have hzc : ∀ j, Integrable (fun ω => b j * z j ω ^ 4) (volume : Measure E3).toSphere := by
    intro j
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine continuous_const.mul (Continuous.pow ?_ 4)
    by_cases hj : j = i
    · simp only [hz, hj, ite_true]
      exact continuous_const
    · simp only [hz, hj, ite_false]
      exact continuous_const.div (by fun_prop) (hn j hj)
  calc conformalSphereArea (brillLindquist α c) (c i) r
      ≤ ∫ ω, r ^ 2 * ((∑ j, b j) ^ 3 * ∑ j, b j * z j ω ^ 4)
          ∂(volume : Measure E3).toSphere := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by positivity)
          (((integrable_finsetSum _ fun j _ => hzc j).const_mul _).const_mul _)
          (Filter.Eventually.of_forall fun ω => ?_)
        simp only [hψ]
        exact mul_le_mul_of_nonneg_left (sum_mul_pow_four_le _ hb0 (hz0 ω)) (sq_nonneg r)
    _ = 4 * π * (r ^ 2 * (∑ j, b j) ^ 4) := by
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hzc j]
        simp only [integral_const_mul, hzi, ← sum_mul]
        ring
    _ = _ := by rw [hB]

/-- The one-variable inequality: `x² (1 + (1 - x) / √(2 - x²))² ≤ 3 x² - 2 x³` on `[0, 1]`. -/
theorem closer_one_variable {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 * (1 + (1 - x) / √(2 - x ^ 2)) ^ 2 ≤ 3 * x ^ 2 - 2 * x ^ 3 := by
  have hp : 0 < 2 - x ^ 2 := by nlinarith
  set e := √(2 - x ^ 2) with he
  have he0 : 0 < e := Real.sqrt_pos.2 hp
  have hee : e ^ 2 = 2 - x ^ 2 := Real.sq_sqrt hp.le
  have hk : 2 * e + (1 - x) ≤ 2 * e ^ 2 := by
    have h2 : 2 * e ≤ 3 + x - 2 * x ^ 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
      have h4 : 0 ≤ (1 - x) * (x * (7 - 4 * x ^ 2) + 1) := by
        have : 0 ≤ 7 - 4 * x ^ 2 := by nlinarith
        have := sub_nonneg.2 h1
        positivity
      nlinarith
    rw [hee]
    linarith
  have h5 : (1 + (1 - x) / e) ^ 2 ≤ 3 - 2 * x := by
    have h6 : (1 + (1 - x) / e) ^ 2 = 1 + (1 - x) * ((2 * e + (1 - x)) / e ^ 2) := by
      field_simp
      ring
    have h7 : (2 * e + (1 - x)) / e ^ 2 ≤ 2 := (div_le_iff₀ (by positivity)).2 hk
    have := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 h1)
    rw [h6]
    linarith
  have := mul_le_mul_of_nonneg_left h5 (sq_nonneg x)
  linarith

theorem add_le_sum_of_ne {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {i j : ι} (hij : i ≠ j) :
    x i + x j ≤ ∑ k, x k := by
  classical
  rw [← sum_pair hij]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hx k

/-- `∑ (3 xᵢ² - 2 xᵢ³) ≤ 1` for nonnegative `xᵢ` with sum `1`. -/
theorem sum_three_sq_sub_two_cube_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∑ i, (3 * x i ^ 2 - 2 * x i ^ 3) ≤ 1 := by
  classical
  have h : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, x i * x j * (1 - x i - x j) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j hj => ?_
    have h2 := add_le_sum_of_ne hx (ne_of_mem_erase hj).symm
    exact mul_nonneg (mul_nonneg (hx i) (hx j)) (by linarith)
  have hi : ∀ i, ∑ j ∈ univ.erase i, x i * x j * (1 - x i - x j)
      = x i - x i * (∑ j, x j ^ 2) - 2 * x i ^ 2 + 2 * x i ^ 3 := by
    intro i
    have h3 : ∑ j, x i * x j * (1 - x i - x j)
        = x i * (1 - x i) * ∑ j, x j - x i * ∑ j, x j ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [← add_sum_erase univ _ (mem_univ i), h1] at h3
    linarith
  simp only [hi, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1] at h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  linarith

/-- The radius used around a puncture of parameter `a` when `∑ α = S`:
`a / (1 + (S - a) / √(2 S² - a²))`. -/
noncomputable def closerRadius (S a : ℝ) : ℝ := a / (1 + (S - a) / √(2 * S ^ 2 - a ^ 2))

theorem closerRadius_pos {S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : 0 < closerRadius S a := by
  have := sub_nonneg.2 haS
  unfold closerRadius
  positivity

theorem closerRadius_le {S a : ℝ} (ha : 0 < a) (haS : a ≤ S) : closerRadius S a ≤ a := by
  have := sub_nonneg.2 haS
  refine div_le_self ha.le ?_
  have : 0 ≤ (S - a) / √(2 * S ^ 2 - a ^ 2) := by positivity
  linarith

theorem le_sum_alpha {α : ι → ℝ} (hα : ∀ i, 0 < α i) (i : ι) : α i ≤ ∑ k, α k :=
  single_le_sum (fun k _ => (hα k).le) (mem_univ i)

/-- Area of the chosen sphere about the puncture `c i`. -/
theorem conformalSphereArea_closer_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) (i : ι) :
    conformalSphereArea (brillLindquist α c) (c i) (closerRadius (∑ k, α k) (α i))
      ≤ 64 * π * (α i ^ 2 *
        (1 + (∑ k, α k - α i) / √(2 * (∑ k, α k) ^ 2 - α i ^ 2)) ^ 2) := by
  classical
  have hiS := le_sum_alpha hα i
  have hsum : ∑ j ∈ univ.erase i, α j = ∑ k, α k - α i := by
    rw [← add_sum_erase univ α (mem_univ i)]
    ring
  set S := ∑ k, α k
  have hai := hα i
  have hS : 0 < S := hai.trans_le hiS
  have hr0 := closerRadius_pos hai hiS
  have hra := closerRadius_le hai hiS
  have hrdef : closerRadius S (α i) = α i / (1 + (S - α i) / √(2 * S ^ 2 - α i ^ 2)) := rfl
  set r := closerRadius S (α i)
  have hE : 0 < 2 * S ^ 2 - α i ^ 2 := by nlinarith
  set E := √(2 * S ^ 2 - α i ^ 2)
  have hE0 : 0 < E := Real.sqrt_pos.2 hE
  have hh : 0 ≤ (S - α i) / E := div_nonneg (sub_nonneg.2 hiS) hE0.le
  set h := (S - α i) / E with hhdef
  have hd : ∀ j, j ≠ i → 2 * S ^ 2 ≤ dist (c i) (c j) ^ 2 := fun j hj => by
    have h1 := pow_le_pow_left₀ (by positivity) (hsep i j hj.symm) 2
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at h1
  have hlt : ∀ j, j ≠ i → r < dist (c i) (c j) := fun j hj => by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    have := hd j hj
    nlinarith
  refine (conformalSphereArea_brillLindquist_le (fun j => (hα j).le) i hr0 hlt).trans ?_
  have hterm : ∑ j ∈ univ.erase i, α j / √(dist (c i) (c j) ^ 2 - r ^ 2) ≤ h := by
    rw [hhdef, ← hsum, sum_div]
    refine sum_le_sum fun j hj => ?_
    have h1 := hd j (ne_of_mem_erase hj)
    refine div_le_div_of_nonneg_left (hα j).le hE0 (Real.sqrt_le_sqrt ?_)
    nlinarith
  have har : α i / r = 1 + h := by
    rw [hrdef]
    field_simp
  have hnn : 0 ≤ ∑ j ∈ univ.erase i, α j / √(dist (c i) (c j) ^ 2 - r ^ 2) :=
    sum_nonneg fun j _ => div_nonneg (hα j).le (Real.sqrt_nonneg _)
  rw [har]
  calc _ ≤ 4 * π * (r ^ 2 * (2 * (1 + h)) ^ 4) := by
        gcongr
        linarith
    _ = 64 * π * (α i ^ 2 * (1 + h) ^ 2) := by
        rw [hrdef]
        field_simp
        ring

/-- The chosen spheres have total area at most `16π M²`, where `M = 2 ∑ α`. -/
theorem sum_conformalSphereArea_closer_le {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) :
    ∑ i, conformalSphereArea (brillLindquist α c) (c i) (closerRadius (∑ k, α k) (α i))
      ≤ 16 * π * (2 * ∑ k, α k) ^ 2 := by
  have hS0 : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rcases hS0.eq_or_lt with hS | hS
  · have : IsEmpty ι := ⟨fun i => by linarith [hα i, le_sum_alpha hα i]⟩
    simp
  have key : ∀ i, conformalSphereArea (brillLindquist α c) (c i)
      (closerRadius (∑ k, α k) (α i)) ≤ 64 * π * (∑ k, α k) ^ 2 *
        (3 * (α i / ∑ k, α k) ^ 2 - 2 * (α i / ∑ k, α k) ^ 3) := by
    intro i
    refine (conformalSphereArea_closer_le hα hsep i).trans ?_
    have hiS := le_sum_alpha hα i
    have hai := hα i
    set S := ∑ k, α k
    have h1 := closer_one_variable (div_nonneg hai.le hS.le) ((div_le_one hS).2 hiS)
    have h2 : √(2 * S ^ 2 - α i ^ 2) = S * √(2 - (α i / S) ^ 2) := by
      rw [← Real.sqrt_sq hS.le, ← Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS.le]
      congr 1
      field_simp
    have h3 : (S - α i) / (S * √(2 - (α i / S) ^ 2)) = (1 - α i / S) / √(2 - (α i / S) ^ 2) := by
      rw [← div_div, sub_div, div_self hS.ne']
    have h4 : α i ^ 2 = S ^ 2 * (α i / S) ^ 2 := by field_simp
    rw [h2, h3, h4, mul_assoc (S ^ 2), ← mul_assoc (64 * π)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 := sum_three_sq_sub_two_cube_le (x := fun i => α i / ∑ k, α k)
    (fun i => div_nonneg (hα i).le hS0) (by rw [← sum_div, div_self hS.ne'])
  calc _ ≤ ∑ i, 64 * π * (∑ k, α k) ^ 2 *
        (3 * (α i / ∑ k, α k) ^ 2 - 2 * (α i / ∑ k, α k) ^ 3) := sum_le_sum fun i _ => key i
    _ ≤ 64 * π * (∑ k, α k) ^ 2 * 1 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 16 * π * (2 * ∑ k, α k) ^ 2 := by ring

/-- **Sharp Penrose inequality for closer black holes.** For Brill–Lindquist data whose
punctures are at mutual distance at least `√2 ∑ α = M / √2`, the least enclosing area `A`
satisfies `√(A / 16π) ≤ M`. This is a special case of Bray's theorem on time-symmetric data,
not the general Penrose inequality, and the constant `√2` is not claimed to be optimal. The
least enclosing area satisfies `hA`: see `area_penrose_closer`. -/
theorem brillLindquist_penrose_closer {α : ι → ℝ} {c : ι → E3} (hα : ∀ i, 0 < α i)
    (hsep : ∀ i j, i ≠ j → √2 * ∑ k, α k ≤ dist (c i) (c j)) {A M : ℝ}
    (hA : IsEnclosingAreaFloor (brillLindquist α c) c A)
    (hM : HasConformalMass (brillLindquist α c) M) : penroseMass A ≤ M := by
  have hM' : M = 2 * ∑ k, α k := tendsto_nhds_unique hM (brillLindquist_mass α c)
  have hS : 0 ≤ ∑ k, α k := sum_nonneg fun k _ => (hα k).le
  rw [hM', penroseMass_le_iff (by positivity)]
  refine (hA (fun i => closerRadius (∑ k, α k) (α i))
    (fun i => closerRadius_pos (hα i) (le_sum_alpha hα i))
    fun i j hij => closedBall_disjoint_closedBall ?_).trans
    (sum_conformalSphereArea_closer_le hα hsep)
  have h1 := hsep i j hij
  have h2 := add_le_sum_of_ne (fun k => (hα k).le) hij
  have h3 := closerRadius_le (hα i) (le_sum_alpha hα i)
  have h4 := closerRadius_le (hα j) (le_sum_alpha hα j)
  have h5 := Real.one_lt_sqrt_two
  nlinarith [hα i, hα j]

end Penrose

end
