/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.SurfaceCell

/-!
# A valid cell bounds the coarea floor

If all checks of a `SurfaceCell.Cell` succeed, then for two holes whose smaller mass share lies in
the range of the cell, and whose distance is below `1.22 (α₀ + α₁)`, every coarea floor is at most
`64 π (α₀ + α₁)²`. This is `16 π M²` for the total mass `M = 2 (α₀ + α₁)`.

This is about two Brill–Lindquist holes only, a special case of Bray's theorem.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace SurfaceCell

/-- All checks succeed. -/
structure Cell.Valid (C : Cell) : Prop where
  shape : C.shape = true
  dist₀ : ∃ (b : ℕ) (T : Cut), T.check (C.distBox b C.P 1 (-1)) C.whole = true
  dist₁ : ∃ (b : ℕ) (T : Cut), T.check (C.distBox b C.Q 0 (-1)) C.whole = true
  elem : ∃ (b : ℕ) (T : Cut), T.check (C.elemBox b) C.whole = true
  rim : ∃ b : ℕ, C.rimCheck b = true
  mean : ∃ b L : ℕ, C.meanCheck b L = true

theorem inv_sqrt_le {p D : ℝ} (hp : 0 ≤ p) (h : 1 ≤ p ^ 2 * D) : 0 < D ∧ 1 / √D ≤ p := by
  have hD : 0 < D := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (not_lt.1 h0)
    linarith
  have hs : 0 < √D := sqrt_pos.2 hD
  refine ⟨hD, (div_le_iff₀ hs).2 ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt hD.le, one_pow]
  exact h

theorem gauge_axis_lt {R : ℝ → ℝ} {e : E3} (he : ‖e‖ = 1) {b : ℝ} (hb : 0 ≤ b) (h1 : b < R 1) :
    Radial.gauge R e (b • e) < 1 := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Radial.gauge]
  · have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have h2 : Radial.axis e (b • e) = 1 := by
      rw [Radial.axis_smul hb', Radial.axis, hee, he, div_one]
    rw [Radial.gauge, h2, norm_smul, he, mul_one, norm_of_nonneg hb, div_lt_one (hb'.trans h1)]
    exact h1

theorem gauge_neg_axis_lt {R : ℝ → ℝ} {e : E3} (he : ‖e‖ = 1) {b : ℝ} (hb : 0 ≤ b)
    (h1 : b < R (-1)) : Radial.gauge R e (b • (-e)) < 1 := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Radial.gauge]
  · have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have h2 : Radial.axis e (b • (-e)) = -1 := by
      rw [Radial.axis_smul hb', Radial.axis, inner_neg_right, hee, norm_neg, he, div_one]
    rw [Radial.gauge, h2, norm_smul, norm_neg, he, mul_one, norm_of_nonneg hb,
      div_lt_one (hb'.trans h1)]
    exact h1

/-- Distance from a point of the surface to a point of the axis. -/
theorem norm_surface_sub {e : E3} (he : ‖e‖ = 1) {S : ℝ} (hS : 0 < S) (r b : ℝ) (m : E3)
    (ω : sphere (0 : E3) 1) : ‖m + (S * r) • (ω : E3) - (m + (S * b) • e)‖
      = S * √(r ^ 2 - 2 * r * b * ⟪e, (ω : E3)⟫ + b ^ 2) := by
  have h1 : m + (S * r) • (ω : E3) - (m + (S * b) • e) = S • (r • (ω : E3) - b • e) := by module
  rw [h1, norm_smul, norm_of_nonneg hS.le, ← sqrt_sq (norm_nonneg (r • (ω : E3) - b • e)),
    norm_sub_sq_real, norm_smul, norm_smul, he, norm_eq_of_mem_sphere ω, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  congr 2
  ring

theorem element_scale {S : ℝ} (hS : 0 < S) (R R' : ℝ → ℝ) (t : ℝ) :
    Radial.element (fun t => S * R t) (fun t => S * R' t) t = S ^ 2 * Radial.element R R' t := by
  have h : (S * R t) ^ 2 + (1 - t ^ 2) * (S * R' t) ^ 2
      = S ^ 2 * (R t ^ 2 + (1 - t ^ 2) * R' t ^ 2) := by ring
  rw [Radial.element, Radial.element, h, sqrt_mul (sq_nonneg S), sqrt_sq hS.le]
  ring

/-- What a valid cell says about one direction. -/
theorem Cell.Valid.point {C : Cell} (hC : C.Valid) {d q t : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 61 / 50)
    (hq0 : (C.q₀ : ℝ) ≤ C.u * q) (hq1 : (C.u : ℝ) * q < C.q₁) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (0 < C.radius d t ∧ Radial.element (C.radius d) (C.radius' d) t ≤ C.area d t) ∧
      (0 < C.radius d t ^ 2 - 2 * C.radius d t * ((1 - q) * d) * t + ((1 - q) * d) ^ 2 ∧
        1 / √(C.radius d t ^ 2 - 2 * C.radius d t * ((1 - q) * d) * t + ((1 - q) * d) ^ 2)
          ≤ C.invP d q t) ∧
      (0 < C.radius d t ^ 2 - 2 * C.radius d t * (-(q * d)) * t + (-(q * d)) ^ 2 ∧
        1 / √(C.radius d t ^ 2 - 2 * C.radius d t * (-(q * d)) * t + (-(q * d)) ^ 2)
          ≤ C.invQ d q t) := by
  have hB : C.whole.Mem C.u d q t := by
    refine ⟨⟨?_, ?_⟩, ⟨hq0, hq1⟩, ?_, ?_⟩ <;> simp only [Cell.whole] <;> push_cast <;>
      linarith [ht.1, ht.2]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  obtain ⟨⟨-, -, -, hP, hQ⟩, -⟩ := Cell.shape_spec hC.shape
  obtain ⟨b₀, T₀, h₀⟩ := hC.dist₀
  obtain ⟨b₁, T₁, h₁⟩ := hC.dist₁
  obtain ⟨b₂, T₂, h₂⟩ := hC.elem
  have k₀ := T₀.sound (fun B h hB => Cell.distBox_sound hC.shape hP h hB) _ h₀ hB
  have k₁ := T₁.sound (fun B h hB => Cell.distBox_sound hC.shape hQ h hB) _ h₁ hB
  have k₂ := T₂.sound (fun B h hB => Cell.elemBox_sound hC.shape h hB ht2) _ h₂ hB
  have e₀ : (((1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * q) * d = (1 - q) * d := by push_cast; ring
  have e₁ : (((0 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * q) * d = -(q * d) := by push_cast; ring
  rw [e₀] at k₀
  rw [e₁] at k₁
  exact ⟨k₂, inv_sqrt_le k₀.1 k₀.2, inv_sqrt_le k₁.1 k₁.2⟩

theorem Cell.Valid.rim_lt {C : Cell} (hC : C.Valid) {d q : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 61 / 50)
    (hq0 : (C.q₀ : ℝ) ≤ C.u * q) (hq1 : (C.u : ℝ) * q < C.q₁) :
    (1 - q) * d < C.radius d 1 ∧ q * d < C.radius d (-1) := by
  obtain ⟨b, h⟩ := hC.rim
  simp only [Cell.rimCheck, Bool.and_eq_true] at h
  have h1 := Cell.rimCert_sound hC.shape h.1 hd0 hd1 hq0 hq1
  have h2 := Cell.rimCert_sound hC.shape h.2 hd0 hd1 hq0 hq1
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

end SurfaceCell

open SurfaceCell

/-- **Two holes in the range of a valid cell.** -/
theorem IsCoareaFloor.cell_le {C : Cell} (hC : C.Valid) {α : Fin 2 → ℝ} {A : ℝ}
    (hα : ∀ i, 0 < α i) (hq0 : (C.q₀ : ℝ) * (α 0 + α 1) ≤ C.u * α 0)
    (hq1 : (C.u : ℝ) * α 0 < C.q₁ * (α 0 + α 1)) {c : Fin 2 → E3}
    (hA : IsCoareaFloor (brillLindquist α c) c A)
    (hdist : dist (c 0) (c 1) < 61 / 50 * (α 0 + α 1)) :
    A ≤ 64 * π * (α 0 + α 1) ^ 2 := by
  have hα0 := hα 0
  have hα1 := hα 1
  set S := α 0 + α 1 with hSdef
  have hS : 0 < S := by positivity
  obtain ⟨e, he, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ c 0 - c 1 = dist (c 0) (c 1) • e := by
    rcases eq_or_ne (c 0) (c 1) with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have h1 : ‖c 0 - c 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      refine ⟨‖c 0 - c 1‖⁻¹ • (c 0 - c 1), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  set q := α 0 / S with hq
  have hα0' : α 0 = S * q := by rw [hq]; field_simp
  have hα1' : α 1 = S * (1 - q) := by rw [mul_sub, ← hα0', hSdef]; ring
  have hq00 : 0 < q := by positivity
  have hq01 : 0 < 1 - q := by
    rw [hα1'] at hα1
    exact pos_of_mul_pos_right hα1 hS.le
  have hQ0 : (C.q₀ : ℝ) ≤ C.u * q := by rwa [hq, ← mul_div_assoc, le_div_iff₀ hS]
  have hQ1 : (C.u : ℝ) * q < C.q₁ := by rwa [hq, ← mul_div_assoc, div_lt_iff₀ hS]
  set d := dist (c 0) (c 1) / S with hd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d < 61 / 50 := by rwa [hd, div_lt_iff₀ hS]
  have hdS : dist (c 0) (c 1) = S * d := by rw [hd]; field_simp
  rw [hdS] at hce
  set m := c 0 - (S * ((1 - q) * d)) • e with hm
  have hc0 : c 0 = m + (S * ((1 - q) * d)) • e := by rw [hm, sub_add_cancel]
  have hc1 : c 1 = m + (S * (-(q * d))) • e := by
    have h1 : c 1 = c 0 - (S * d) • e := by rw [← hce, sub_sub_cancel]
    rw [h1, hm]
    module
  have hpt := fun (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) => hC.point hd0 hd1 hQ0 hQ1 ht
  obtain ⟨hr1, hr2⟩ := hC.rim_lt hd0 hd1 hQ0 hQ1
  have ht : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω => by
    have := abs_real_inner_le_norm e (ω : E3)
    rw [he, norm_eq_of_mem_sphere ω, one_mul] at this
    exact abs_le.1 this
  set R : ℝ → ℝ := fun t => S * C.radius d t with hR
  set R' : ℝ → ℝ := fun t => S * C.radius' d t with hR'
  have hdR : ∀ t, HasDerivAt R (R' t) t := fun t =>
    ((hasDerivAt_polyVal d 0 C.R t).div_const _).const_mul S
  have hcR' : Continuous R' :=
    continuous_const.mul ((continuous_polyVal d 0 _ continuous_id).div_const _)
  have hR0 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < R t := fun t ht => mul_pos hS (hpt t ht).1.1
  have hin : ∀ i, Radial.gauge R e (c i - m) < 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, hc0, add_sub_cancel_left]
      exact gauge_axis_lt he (by positivity) (mul_lt_mul_of_pos_left hr1 hS)
    · simp only [Fin.mk_one, hc1, add_sub_cancel_left]
      rw [mul_neg, neg_smul, ← smul_neg]
      exact gauge_neg_axis_lt he (by positivity) (mul_lt_mul_of_pos_left hr2 hS)
  have hn0 : ∀ ω : sphere (0 : E3) 1, ‖m + R ⟪e, (ω : E3)⟫ • (ω : E3) - c 0‖
      = S * √(C.radius d ⟪e, (ω : E3)⟫ ^ 2 - 2 * C.radius d ⟪e, (ω : E3)⟫ * ((1 - q) * d)
        * ⟪e, (ω : E3)⟫ + ((1 - q) * d) ^ 2) := fun ω => by
    rw [hc0]
    exact norm_surface_sub he hS _ _ m ω
  have hn1 : ∀ ω : sphere (0 : E3) 1, ‖m + R ⟪e, (ω : E3)⟫ • (ω : E3) - c 1‖
      = S * √(C.radius d ⟪e, (ω : E3)⟫ ^ 2 - 2 * C.radius d ⟪e, (ω : E3)⟫ * (-(q * d))
        * ⟪e, (ω : E3)⟫ + (-(q * d)) ^ 2) := fun ω => by
    rw [hc1]
    exact norm_surface_sub he hS _ _ m ω
  have hcont : ∀ ω : sphere (0 : E3) 1,
      ContinuousAt (brillLindquist α c) (m + R ⟪e, (ω : E3)⟫ • (ω : E3)) := by
    intro ω
    refine brillLindquist_continuousAt fun i => ?_
    fin_cases i
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.zero_eta, hn0]
      exact (mul_pos hS (sqrt_pos.2 (hpt _ (ht ω)).2.1.1)).ne'
    · refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      simp only [Fin.mk_one, hn1]
      exact (mul_pos hS (sqrt_pos.2 (hpt _ (ht ω)).2.2.1)).ne'
  refine (hA.le_radial (brillLindquist_measurable _ c) hdR hcR' hR0 he m hin hcont).trans ?_
  have hψ0 : ∀ x, 0 ≤ brillLindquist α c x := fun x =>
    add_nonneg zero_le_one (sum_nonneg fun i _ => div_nonneg (hα i).le (norm_nonneg _))
  set F : ℝ → ℝ := fun t =>
    C.area d t * (1 + (q * C.invP d q t + (1 - q) * C.invQ d q t)) ^ 4 with hF
  have helem : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ Radial.element R R' t := fun t ht =>
    mul_nonneg (hR0 t ht).le (sqrt_nonneg _)
  have hpw : ∀ ω : sphere (0 : E3) 1, Radial.element R R' ⟪e, (ω : E3)⟫
      * brillLindquist α c (m + R ⟪e, (ω : E3)⟫ • (ω : E3)) ^ 4 ≤ S ^ 2 * F ⟪e, (ω : E3)⟫ := by
    intro ω
    obtain ⟨⟨-, h1⟩, ⟨-, h3⟩, ⟨-, h4⟩⟩ := hpt _ (ht ω)
    have h7 : ∀ p r : ℝ, S * p / (S * r) = p * (1 / r) := fun p r => by
      rw [mul_div_mul_left _ _ hS.ne', mul_one_div]
    have h5 : brillLindquist α c (m + R ⟪e, (ω : E3)⟫ • (ω : E3))
        ≤ 1 + (q * C.invP d q ⟪e, (ω : E3)⟫ + (1 - q) * C.invQ d q ⟪e, (ω : E3)⟫) := by
      rw [brillLindquist, Fin.sum_univ_two, hn0, hn1, hα0', hα1', h7, h7]
      gcongr
    have h6 : Radial.element R R' ⟪e, (ω : E3)⟫ ≤ S ^ 2 * C.area d ⟪e, (ω : E3)⟫ := by
      rw [hR, hR', element_scale hS]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
    rw [hF, ← mul_assoc]
    exact mul_le_mul h6 (pow_le_pow_left₀ (hψ0 _) h5 4) (pow_nonneg (hψ0 _) 4)
      ((helem _ (ht ω)).trans h6)
  have hup : Integrable (fun ω : sphere (0 : E3) 1 => S ^ 2 * F ⟪e, (ω : E3)⟫)
      (volume : Measure E3).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hg : Continuous fun ω : sphere (0 : E3) 1 => ⟪e, (ω : E3)⟫ := by fun_prop
    have h2 := (continuous_polyVal d 0 C.F hg).div_const (C.sF : ℝ)
    have h3 := (continuous_polyVal d q C.P hg).div_const (C.sP : ℝ)
    have h4 := (continuous_polyVal d q C.Q hg).div_const (C.sP : ℝ)
    exact continuous_const.mul (h2.mul ((continuous_const.add ((continuous_const.mul h3).add
      (continuous_const.mul h4))).pow 4))
  obtain ⟨b, L, hmean⟩ := hC.mean
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hup
    (Eventually.of_forall hpw)).trans ?_
  · exact mul_nonneg (helem _ (ht ω)) (pow_nonneg (hψ0 _) 4)
  · rw [integral_const_mul, mul_comm (64 * π)]
    exact mul_le_mul_of_nonneg_left
      (Cell.meanCheck_sound hC.shape hmean he hd0 hd1 hQ0 hQ1) (sq_nonneg S)

end Penrose

end
