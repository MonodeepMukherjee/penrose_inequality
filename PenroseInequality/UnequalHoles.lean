/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.TwoHoles
public import PenroseInequality.EnclosingSphere
public import PenroseInequality.UnequalHolesCertificate

/-!
# Two black holes of comparable mass: the sharp inequality at every distance

* `unequal_holes_capacity`: `√(C / 16π) ≤ M` for two Brill–Lindquist holes at any distance, when
  each has at least 30% of the total mass. `C` is `enclosingCapacity`.
* `unequal_holes_perimeter`, `Area.unequal_holes_area`: the same for the least enclosing perimeter
  and area.

From distance `61 M / 100` on this is `capacity_penrose_separation`. Closer than that, one
ellipsoid around both holes, centred at the centre of mass, has area at most `16 π M²`. Its area is
pulled back to the unit sphere by a linear map, and bounded with `UnequalHolesCertificate.lean`.

This is a special case of Bray's theorem. For close holes the least enclosing perimeter can be
smaller than the area of their common horizon, which is not bounded here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Any number of holes on the axis of an ellipsoid -/

/-- Squared distance from the point `β` of the axis to the ellipsoid with half-axes `P` along the
axis and `B` across it, at axis coordinate `t` of the unit sphere. -/
noncomputable def ellipsoidSq (P B β t : ℝ) : ℝ := B ^ 2 * (1 - t ^ 2) + (P * t - β) ^ 2

open TwoHoles in
/-- A coarea floor for holes inside an ellipsoid, on its axis, is at most the area of the
ellipsoid. The half-axes are `S P` and `S B`; `D` bounds the area density. -/
theorem IsCoareaFloor.le_ellipsoid {ι : Type*} [Fintype ι] {α : ι → ℝ} {c : ι → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) (hα : ∀ i, 0 ≤ α i) {e : E3} (he : ‖e‖ = 1)
    {S P B : ℝ} (hS : 0 < S) (hP : 0 < P) (hB : 0 < B) {m : E3} {β : ι → ℝ}
    (hc : ∀ i, c i = m + (S * β i) • e) (hβ : ∀ i, |β i| < P)
    (hr : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < ellipsoidSq P B (β i) t) {D : ℝ → ℝ}
    (hDc : Continuous D) (hD : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ g, 0 ≤ g →
      g ^ 2 = B ^ 2 * (P ^ 2 * (1 - t ^ 2) + B ^ 2 * t ^ 2) →
      g * (1 + ∑ i, α i / (S * √(ellipsoidSq P B (β i) t))) ^ 4 ≤ D t) :
    A ≤ S ^ 2 * ∫ ω : sphere (0 : E3) 1, D ⟪e, (ω : E3)⟫ ∂(volume : Measure E3).toSphere := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  set L := axial e (S * B) (S * P - S * B)
  set M := axial e (1 / (S * B)) (1 / (S * P) - 1 / (S * B))
  have hLM : ∀ v, L (M v) = v := axial_axial he (by field_simp) (by
    rw [add_sub_cancel, add_sub_cancel]; field_simp)
  have hdetM : LinearMap.det (M : E3 →ₗ[ℝ] E3) = (1 / (S * B)) ^ 2 * (1 / (S * P)) := by
    rw [det_axial he (by positivity), add_sub_cancel]
  have hdet0 : 0 < (1 / (S * B)) ^ 2 * (1 / (S * P)) := by positivity
  have hJ : |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| = S ^ 3 * B ^ 2 * P := by
    rw [hdetM, abs_of_pos (inv_pos.2 hdet0)]
    field_simp
  have hcM : ∀ i, ‖M (c i - m)‖ < 1 := fun i => by
    have h1 : M ((S * β i) • e) = (β i / P) • e := by
      simp only [M, axial_apply, real_inner_smul_right, hee, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [hc, add_sub_cancel_left, h1, norm_smul, he, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos hP, div_lt_one hP]
    exact hβ i
  have ht : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω => by
    have := abs_real_inner_le_norm e (ω : E3)
    rw [he, norm_eq_of_mem_sphere ω, one_mul] at this
    exact abs_le.1 this
  have hdist : ∀ (ω : sphere (0 : E3) 1) (i : ι),
      ‖m + L ω - c i‖ = S * √(ellipsoidSq P B (β i) ⟪e, (ω : E3)⟫) := by
    intro ω i
    have h1 : m + L ω - c i = L ω - (S * β i) • e := by rw [hc]; abel
    have h2 : ⟪L ω, e⟫ = S * P * ⟪e, (ω : E3)⟫ := by
      rw [real_inner_comm]
      simp only [L, axial_apply, inner_add_right, real_inner_smul_right, hee]
      ring
    have h3 : ‖L ω - (S * β i) • e‖ ^ 2 = S ^ 2 * ellipsoidSq P B (β i) ⟪e, (ω : E3)⟫ := by
      rw [norm_sub_sq_real, norm_axial_sq he, norm_eq_of_mem_sphere ω, real_inner_smul_right, h2,
        norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, ellipsoidSq]
      ring
    rw [h1, ← sqrt_sq (norm_nonneg (L ω - (S * β i) • e)), h3, sqrt_mul (sq_nonneg S),
      sqrt_sq hS.le]
  have hcont : ∀ ω : sphere (0 : E3) 1, ContinuousAt (brillLindquist α c) (m + L ω) := fun ω =>
    brillLindquist_continuousAt fun i => by
      refine sub_ne_zero.1 (norm_ne_zero_iff.1 ?_)
      rw [hdist]
      exact (mul_pos hS (sqrt_pos.2 (hr i _ (ht ω)))).ne'
  refine (hA.le_linear (brillLindquist_measurable _ c) hLM (axial_symm e _ _)
    (hdetM ▸ hdet0.ne') m hcM hcont).trans ?_
  have hpt : ∀ ω : sphere (0 : E3) 1, |(LinearMap.det (M : E3 →ₗ[ℝ] E3))⁻¹| * ‖M ω‖
      * brillLindquist α c (m + L ω) ^ 4 ≤ S ^ 2 * D ⟪e, (ω : E3)⟫ := by
    intro ω
    have h1 := hD _ (ht ω) (S * B ^ 2 * P * ‖M ω‖) (by positivity) (by
      rw [mul_pow, norm_axial_sq he, norm_eq_of_mem_sphere ω]
      field_simp
      ring)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
    rw [hJ, brillLindquist]
    simp only [hdist]
    refine (le_of_eq ?_).trans h2
    ring
  have hup : Integrable (fun ω : sphere (0 : E3) 1 => S ^ 2 * D ⟪e, (ω : E3)⟫)
      (volume : Measure E3).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hup
    (Eventually.of_forall hpt)).trans_eq (integral_const_mul _ _)
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (pow_nonneg (add_nonneg zero_le_one (sum_nonneg fun i _ =>
      div_nonneg (hα i) (norm_nonneg _))) 4)

namespace UnequalHoles

open PolyCheck PolyCheck3 PolyCheck3.PolyExpr3

/-! ### The mean over the sphere -/

/-- `meanList` computes means over the unit sphere. -/
theorem integral_eval3 {L : ℤ} {e : E3} (he : ‖e‖ = 1) (v w : ℝ) (j k : ℕ)
    (P : List (List (List ℤ))) (hP : P.length ≤ 2 * k)
    (hL : ∀ i < j + k, L / (2 * (i : ℤ) + 1) * (2 * i + 1) = L) :
    (L : ℝ) * ∫ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * j) * eval3 P ⟪e, (ω : E3)⟫ v w
      ∂(volume : Measure E3).toSphere = 4 * π * eval2 (meanList L j P) v w := by
  have hi : ∀ g : sphere (0 : E3) 1 → ℝ, Continuous g →
      Integrable g (volume : Measure E3).toSphere := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Continuous fun ω : sphere (0 : E3) 1 => ⟪e, (ω : E3)⟫ := by fun_prop
  have hce : ∀ Q : List (List (List ℤ)),
      Continuous fun ω : sphere (0 : E3) 1 => eval3 Q ⟪e, (ω : E3)⟫ v w := fun Q => by
    induction Q with
    | nil => exact continuous_const
    | cons q Q ih => exact continuous_const.add (hc.mul ih)
  have hterm : ∀ (i : ℕ) (_ : i < j + k) (p : List (List ℤ)),
      (L : ℝ) * ∫ ω : sphere (0 : E3) 1, eval2 p v w * ⟪e, (ω : E3)⟫ ^ (2 * i)
        ∂(volume : Measure E3).toSphere
        = 4 * π * eval2 (smul2 [L / (2 * (i : ℤ) + 1)] p) v w := fun i h p => by
    rw [integral_const_mul, sphere_even_moment he, eval2_smul_const]
    have h3 : ((L / (2 * i + 1) : ℤ) : ℝ) * (2 * i + 1) = L := by exact_mod_cast hL i h
    have h4 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    rw [← h3]
    field_simp
  have hcons : ∀ (p : List (List ℤ)) (P : List (List (List ℤ))) (t : ℝ),
      eval3 (p :: P) t v w = eval2 p v w + t * eval3 P t v w := fun _ _ _ => rfl
  induction k generalizing j P with
  | zero =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
    simp [eval3, evalG, meanList, eval2]
  | succ k ih =>
    match P with
    | [] => simp [eval3, evalG, meanList, eval2]
    | [p] =>
      rw [meanList, ← hterm j (by omega) p]
      congr 2
      ext ω
      rw [hcons, show eval3 [] ⟪e, (ω : E3)⟫ v w = 0 from rfl]
      ring
    | p :: q :: P =>
      have hsplit : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ^ (2 * j)
          * eval3 (p :: q :: P) ⟪e, (ω : E3)⟫ v w
          = (eval2 p v w * ⟪e, (ω : E3)⟫ ^ (2 * j)
            + eval2 q v w * ⟪e, (ω : E3)⟫ ^ (2 * j + 1))
            + ⟪e, (ω : E3)⟫ ^ (2 * (j + 1)) * eval3 P ⟪e, (ω : E3)⟫ v w := fun ω => by
        rw [hcons, hcons]
        ring
      have h1 := ih (j + 1) P (by simp only [List.length_cons] at hP; omega)
        (fun i h => hL i (by omega)) (fun i h => hterm i (by omega))
      simp_rw [hsplit]
      have c1 : ∀ (r : ℝ) (i : ℕ), Integrable (fun ω : sphere (0 : E3) 1 =>
          r * ⟪e, (ω : E3)⟫ ^ i) (volume : Measure E3).toSphere := fun r i =>
        hi _ (continuous_const.mul (hc.pow i))
      have c2 : Integrable (fun ω : sphere (0 : E3) 1 => ⟪e, (ω : E3)⟫ ^ (2 * (j + 1))
          * eval3 P ⟪e, (ω : E3)⟫ v w) (volume : Measure E3).toSphere :=
        hi _ ((hc.pow _).mul (hce P))
      have c3 : Integrable (fun ω : sphere (0 : E3) 1 => eval2 p v w * ⟪e, (ω : E3)⟫ ^ (2 * j)
          + eval2 q v w * ⟪e, (ω : E3)⟫ ^ (2 * j + 1)) (volume : Measure E3).toSphere :=
        (c1 _ _).add (c1 _ _)
      rw [integral_add c3 c2, integral_add (c1 _ _) (c1 _ _),
        integral_const_mul (eval2 q v w), sphere_odd_moment he, mul_zero, add_zero, mul_add,
        hterm j (by omega) p, h1, meanList, eval2_add]
      ring

theorem density_length : density.coeffs.length ≤ 2 * 25 :=
  (length_coeffs_le density).trans (by decide +kernel)

/-- The mean of the density is at most `16`, scaled. -/
theorem integral_density_le {e : E3} (he : ‖e‖ = 1) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ ω : sphere (0 : E3) 1, density.val ⟪e, (ω : E3)⟫ u v ∂(volume : Measure E3).toSphere
      ≤ 4 * π * (16 * (stretchScale * (10 * scale) ^ 4)) := by
  obtain ⟨hL, hlen, hdvd, hle⟩ := meanList_le_of_check check_mean
  set K : ℤ := 16 * (stretchScale * (10 * scale) ^ 4) with hK
  have hL' : (0 : ℝ) < oddLcm := by exact_mod_cast hL
  have hint : ∀ u v : ℝ, (oddLcm : ℝ) * ∫ ω : sphere (0 : E3) 1, density.val ⟪e, (ω : E3)⟫ u v
      ∂(volume : Measure E3).toSphere
      = 4 * π * eval2 (meanList oddLcm 0 density.coeffs) u v := fun u v => by
    have := integral_eval3 he u v 0 25 density.coeffs density_length
      (fun i hi => hdvd i (by omega))
    simpa only [mul_zero, pow_zero, one_mul, eval3_coeffs] using this
  have hcont : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous fun t =>
      (K * oddLcm : ℝ) - eval2 (meanList oddLcm 0 density.coeffs) (f t) (g t) := by
    intro f g hf hg
    have h1 : ∀ p : List ℤ, Continuous fun t => eval1 p (g t) := fun p => by
      induction p with
      | nil => exact continuous_const
      | cons c p ih => exact continuous_const.add (hg.mul ih)
    refine continuous_const.sub ?_
    generalize meanList oddLcm 0 density.coeffs = P
    induction P with
    | nil => exact continuous_const
    | cons p P ih => exact (h1 p).add (hf.mul ih)
  have hbox : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → InBox (0, 0) u := fun u h0 h1 => by
    simp [InBox, h0, h1]
  have hmain : 0 ≤ (K * oddLcm : ℝ) - eval2 (meanList oddLcm 0 density.coeffs) u v := by
    refine InBox.induction (hcont _ _ continuous_id continuous_const) (fun x hx => ?_)
      (hbox u hu0 hu1)
    refine InBox.induction (hcont _ _ continuous_const continuous_id) (fun y hy => ?_)
      (hbox v hv0 hv1)
    have h1 := hle x y hx hy
    have h2 := integral_eval3 he x y 0 25 (hom meanFrac density).coeffs hlen
      (fun i hi => hdvd i (by omega))
    simp only [mul_zero, pow_zero, one_mul, val_hom_meanFrac density _ hx hy] at h2
    rw [integral_const_mul, mul_left_comm, hint] at h2
    have hD : 0 < (1 + x) ^ (degs density).2.1 * (1 + y) ^ (degs density).2.2 := by positivity
    have h4 : (1 + x) ^ (degs density).2.1 * (1 + y) ^ (degs density).2.2
        * eval2 (meanList oddLcm 0 density.coeffs) (x / (1 + x)) (y / (1 + y))
        = eval2 (meanList oddLcm 0 (hom meanFrac density).coeffs) x y := by
      refine mul_left_cancel₀ (by positivity : 4 * π ≠ 0) ?_
      rw [← h2]
      ring
    rw [← h4] at h1
    have h5 : eval2 (meanList oddLcm 0 density.coeffs) (x / (1 + x)) (y / (1 + y))
        ≤ K * oddLcm := by
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) hD
      ring
    simpa [sub_nonneg] using h5
  have h6 := mul_le_mul_of_nonneg_left (sub_nonneg.1 hmain) (by positivity : 0 ≤ 4 * π)
  rw [← hint] at h6
  have h7 : (oddLcm : ℝ) * ∫ ω : sphere (0 : E3) 1, density.val ⟪e, (ω : E3)⟫ u v
      ∂(volume : Measure E3).toSphere ≤ oddLcm * (4 * π * K) := by linarith
  have h8 := le_of_mul_le_mul_left h7 hL'
  rw [hK] at h8
  push_cast at h8
  exact h8

/-! ### The polynomial bounds -/

/-- Half-axes of the ellipsoid, in units of `S`; `E = u² (25 - 4 v²)`. -/
noncomputable def long (E : ℝ) : ℝ := 1 + 66978 / 6250000 * E
noncomputable def short (E : ℝ) : ℝ := 1 - 33489 / 6250000 * E

/-- Squared distance from the hole at `β` on the axis to the ellipsoid, at axis coordinate `t`. -/
noncomputable def radSq (E β t : ℝ) : ℝ := ellipsoidSq (long E) (short E) β t

noncomputable def bound (T : List (List (List ℤ))) (u v t : ℝ) : ℝ :=
  eval3 T (u * t) (u ^ 2) v / scale

noncomputable def stretch (E τ : ℝ) : ℝ := eval2 stretchTab (E * τ) E / stretchScale

theorem scale_pos : (0 : ℝ) < scale := by
  have : (0 : ℤ) < scale := by decide
  exact_mod_cast this

theorem stretchScale_pos : (0 : ℝ) < stretchScale := by
  have : (0 : ℤ) < stretchScale := by decide
  exact_mod_cast this

/-- From the certificates for `t ≥ 0` (`j = 1`) and `t ≤ 0` (`j = -1`) to `1 / r ≤ bound`. -/
theorem inv_le_bound {T : List (List (List ℤ))} {k : ℤ} {t₁ t₂ t₃ t₄ : Tree}
    (h1 : checkCube (distCert T k 1) t₁ = true) (h2 : checkCube (distCert T k (-1)) t₂ = true)
    (h3 : checkCube (boundExpr T 1) t₃ = true) (h4 : checkCube (boundExpr T (-1)) t₄ = true)
    {u v t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < radSq (u ^ 2 * (25 - 4 * v ^ 2)) (61 / 500 * u * (5 + 2 * k * v)) t ∧
      1 / √(radSq (u ^ 2 * (25 - 4 * v ^ 2)) (61 / 500 * u * (5 + 2 * k * v)) t)
        ≤ bound T u v t := by
  set r := radSq (u ^ 2 * (25 - 4 * v ^ 2)) (61 / 500 * u * (5 + 2 * k * v)) t with hr
  have hs := scale_pos
  have key : ∃ j : ℤ, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ t = j * z ∧ (j : ℝ) ^ 2 = 1 ∧
      0 ≤ (boundExpr T j).val u v z ∧ 0 ≤ (distCert T k j).val u v z := by
    rcases le_total 0 t with h | h
    · exact ⟨1, t, h, ht.2, by simp, by simp,
        nonneg_of_checkCube h3 hu0 hu1 hv0 hv1 h ht.2,
        nonneg_of_checkCube h1 hu0 hu1 hv0 hv1 h ht.2⟩
    · have h5 : 0 ≤ -t := by linarith
      have h6 : -t ≤ 1 := by linarith [ht.1]
      exact ⟨-1, -t, h5, h6, by simp, by simp,
        nonneg_of_checkCube h4 hu0 hu1 hv0 hv1 h5 h6,
        nonneg_of_checkCube h2 hu0 hu1 hv0 hv1 h5 h6⟩
  obtain ⟨j, z, hz0, hz1, htz, hj, hb, hd⟩ := key
  have hbv : (boundExpr T j).val u v z = scale * bound T u v t := by
    rw [boundExpr, val_subst3, bound, mul_div_cancel₀ _ hs.ne', htz]
    simp only [PolyExpr3.val]
    congr 1
    ring
  have hdv : (distExpr k j).val u v z = 6250000 ^ 2 * r := by
    simp only [distExpr, shortAxis, longAxis, split, PolyExpr3.val, hr, radSq, ellipsoidSq, short,
      long, htz]
    push_cast
    rw [mul_pow, hj]
    ring
  rw [hbv] at hb
  simp only [distCert, PolyExpr3.val, hbv, hdv] at hd
  push_cast at hd
  have h5 : 0 ≤ bound T u v t := (mul_nonneg_iff_of_pos_left hs).1 hb
  have h6 : 1 ≤ bound T u v t ^ 2 * r := by
    have h7 : 0 < (scale : ℝ) ^ 2 * 6250000 ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith
  have h7 : 0 < r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (bound T u v t)) h
    linarith
  refine ⟨h7, (div_le_iff₀ (sqrt_pos.2 h7)).2 ?_⟩
  refine (sq_le_sq₀ zero_le_one (by positivity)).1 ?_
  rwa [one_pow, mul_pow, sq_sqrt h7.le]

/-- The area factor is at most `stretch`. -/
theorem stretch_le {E τ : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ 25) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    0 ≤ stretch E τ ∧
      short E ^ 2 * (long E ^ 2 * (1 - τ) + short E ^ 2 * τ) ≤ stretch E τ ^ 2 := by
  have hs := stretchScale_pos
  have hE0 : 0 ≤ E / 25 := by positivity
  have hE1 : E / 25 ≤ 1 := by linarith
  have h2 := nonneg_of_checkCube check_stretch hE0 hE1 hτ0 hτ1 le_rfl zero_le_one
  have h3 := nonneg_of_checkCube check_stretchCert hE0 hE1 hτ0 hτ1 le_rfl zero_le_one
  have hv : (stretchExpr (mul (c 25) (mul x y)) (mul (c 25) x)).val (E / 25) τ 0
      = stretchScale * stretch E τ := by
    rw [stretchExpr, val_subst2, stretch, mul_div_cancel₀ _ hs.ne']
    simp only [PolyExpr3.val]
    congr 1 <;> push_cast <;> ring
  rw [hv] at h2
  simp only [stretchCert, PolyExpr3.val, hv, shortAxis, longAxis] at h3
  push_cast at h3
  refine ⟨(mul_nonneg_iff_of_pos_left hs).1 h2, ?_⟩
  have h7 : 0 < (6250000 : ℝ) ^ 4 * stretchScale ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h7
  rw [short, long]
  linarith

/-- Bound for the conformal factor; the lighter hole has mass share `(5 - 2 v) / 10`. -/
noncomputable def factor (u v t : ℝ) : ℝ :=
  1 + ((5 - 2 * v) / 10 * bound lightTab u v t + (5 + 2 * v) / 10 * bound heavyTab u v (-t))

theorem density_val (u v t : ℝ) : density.val t u v
    = stretchScale * (10 * scale) ^ 4
      * (stretch (u ^ 2 * (25 - 4 * v ^ 2)) (t ^ 2) * factor u v t ^ 4) := by
  have hs := scale_pos.ne'
  have hq := stretchScale_pos.ne'
  have h1 : (factorExpr (mul x y) (sq y) z).val t u v = 10 * scale * factor u v t := by
    simp only [factorExpr, PolyExpr3.val, val_subst3, factor, bound]
    push_cast
    rw [show t * u = u * t by ring, show -1 * (u * t) = u * -t by ring]
    field_simp
    ring
  have h2 : (stretchExpr (mul (sq (mul x y)) (split z)) (mul (sq y) (split z))).val t u v
      = stretchScale * stretch (u ^ 2 * (25 - 4 * v ^ 2)) (t ^ 2) := by
    rw [stretchExpr, val_subst2, stretch, mul_div_cancel₀ _ hq]
    simp only [PolyExpr3.val, split]
    congr 1 <;> push_cast <;> ring
  rw [density, densityExpr]
  simp only [PolyExpr3.val] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- All that is needed about the density. -/
theorem exists_density {e : E3} (he : ‖e‖ = 1) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : ∃ D : ℝ → ℝ, Continuous D ∧
      (∀ t, D t = stretch (u ^ 2 * (25 - 4 * v ^ 2)) (t ^ 2) * factor u v t ^ 4) ∧
      ∫ ω : sphere (0 : E3) 1, D ⟪e, (ω : E3)⟫ ∂(volume : Measure E3).toSphere ≤ 64 * π := by
  set N : ℝ := stretchScale * (10 * scale) ^ 4 with hN
  have hN0 : 0 < N := by
    have := scale_pos
    have := stretchScale_pos
    positivity
  refine ⟨fun t => N⁻¹ * density.val t u v, continuous_const.mul
    (continuous_val density continuous_id continuous_const continuous_const), fun t => ?_, ?_⟩
  · change N⁻¹ * density.val t u v = _
    rw [density_val, ← hN, inv_mul_cancel_left₀ hN0.ne']
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_density_le he hu0 hu1 hv0 hv1)
      (inv_nonneg.2 hN0.le)).trans_eq ?_
    rw [← hN]
    field_simp
    ring

end UnequalHoles

open TwoHoles UnequalHoles

/-- A coarea floor of two holes at distance at most `1.22 S`, the lighter one with at least 30% of
`S = α i + α j`, is at most `64 π S²`. -/
theorem IsCoareaFloor.unequal_holes_le {α : Fin 2 → ℝ} {c : Fin 2 → E3} {A : ℝ}
    (hA : IsCoareaFloor (brillLindquist α c) c A) {i j : Fin 2} (hij : i ≠ j) (hi : 0 < α i)
    (hle : α i ≤ α j) (h3 : 3 / 10 * (α i + α j) ≤ α i)
    (hd : dist (c i) (c j) ≤ 61 / 50 * (α i + α j)) : A ≤ 64 * π * (α i + α j) ^ 2 := by
  have hsum : ∀ f : Fin 2 → ℝ, ∑ k, f k = f i + f j := fun f => by
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rfl
    · exact add_comm _ _
    · exact absurd rfl hij
  have hall : ∀ q : Fin 2 → Prop, q i → q j → ∀ k, q k := fun q h1 h2 k => by
    have : k = i ∨ k = j := by omega
    rcases this with rfl | rfl
    exacts [h1, h2]
  set S := α i + α j with hSdef
  have hj : 0 < α j := hi.trans_le hle
  have hS : 0 < S := by positivity
  obtain ⟨e, he, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ c i - c j = dist (c i) (c j) • e := by
    rcases eq_or_ne (c i) (c j) with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have h1 : ‖c i - c j‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      refine ⟨‖c i - c j‖⁻¹ • (c i - c j), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  -- the parameters of the certificate
  set u := 50 / 61 * (dist (c i) (c j) / S) with hu
  set v := 5 / 2 * ((α j - α i) / S) with hv
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have : dist (c i) (c j) / S ≤ 61 / 50 := (div_le_iff₀ hS).2 hd
    rw [hu]
    linarith
  have hv0 : 0 ≤ v := by
    have : 0 ≤ (α j - α i) / S := div_nonneg (by linarith) hS.le
    positivity
  have hv1 : v ≤ 1 := by
    have : (α j - α i) / S ≤ 2 / 5 := (div_le_iff₀ hS).2 (by linarith)
    rw [hv]
    linarith
  have hαi : α i = S * ((5 - 2 * v) / 10) := by rw [hv]; field_simp; linarith
  have hαj : α j = S * ((5 + 2 * v) / 10) := by rw [hv]; field_simp; linarith
  have hda : dist (c i) (c j) = S * (61 / 50 * u) := by rw [hu]; field_simp
  rw [hda] at hce
  set b := 61 / 500 * u * (5 + 2 * v) with hb
  set b' := 61 / 500 * u * (5 - 2 * v) with hb'
  have hb0 : 0 ≤ b := by positivity
  have hb0' : 0 ≤ b' := mul_nonneg (by positivity) (by linarith)
  have hb1 : b ≤ 427 / 500 := by
    have : u * (5 + 2 * v) ≤ 1 * 7 := mul_le_mul hu1 (by linarith) (by linarith) zero_le_one
    rw [hb]
    linarith
  have hb1' : b' ≤ 427 / 500 := by
    have : u * (5 - 2 * v) ≤ 1 * 7 := mul_le_mul hu1 (by linarith) (by linarith) zero_le_one
    rw [hb']
    linarith
  set E := u ^ 2 * (25 - 4 * v ^ 2) with hE
  have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv0 hv1
  have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
  have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg u) (by linarith)
  have hE1 : E ≤ 25 := by
    have : u ^ 2 * (25 - 4 * v ^ 2) ≤ 1 * 25 :=
      mul_le_mul hu2 (by linarith [sq_nonneg v]) (by linarith) zero_le_one
    linarith
  set P := long E with hP
  set B := short E with hB
  have hP1 : 1 ≤ P := by rw [hP, long]; linarith
  have hP0 : 0 < P := by linarith
  have hB0 : 0 < B := by rw [hB, short]; linarith
  -- the centre of mass
  set m := c j + (S * b') • e with hm
  have hcj : c j = m + (-(S * b')) • e := by rw [hm, neg_smul]; abel
  have hci : c i = m + (S * b) • e := by
    have h1 : S * b' + S * b = S * (61 / 50 * u) := by rw [hb, hb']; ring
    rw [hm, add_assoc, ← add_smul, h1, ← hce]
    abel
  -- the polynomial bounds for the two distances
  have hlight : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < radSq E b t ∧ 1 / √(radSq E b t)
      ≤ bound lightTab u v t := fun t ht => by
    have := inv_le_bound check_light_pos check_light_neg check_light_bound_pos
      check_light_bound_neg hu0 hu1 hv0 hv1 ht
    simpa only [Int.cast_one, mul_one] using this
  have hheavy : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < radSq E b' t ∧ 1 / √(radSq E b' t)
      ≤ bound heavyTab u v t := fun t ht => by
    have := inv_le_bound check_heavy_pos check_heavy_neg check_heavy_bound_pos
      check_heavy_bound_neg hu0 hu1 hv0 hv1 ht
    have h1 : 61 / 500 * u * (5 + 2 * ((-1 : ℤ) : ℝ) * v) = b' := by
      rw [hb']; push_cast; ring
    rwa [h1] at this
  have hneg : ∀ t : ℝ, ellipsoidSq P B (-b') t = radSq E b' (-t) := fun t => by
    rw [radSq, ellipsoidSq, ellipsoidSq, ← hP, ← hB]
    ring
  have hji : j ≠ i := hij.symm
  obtain ⟨D, hDc, hDv, hDi⟩ := exists_density he hu0 hu1 hv0 hv1
  have ht' : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨β, hβi, hβj⟩ : ∃ β : Fin 2 → ℝ, β i = b ∧ β j = -b' :=
    ⟨Function.update (fun _ => -b') i b, Function.update_self .., Function.update_of_ne hji ..⟩
  refine (hA.le_ellipsoid (hall _ hi.le hj.le) he hS hP0 hB0 (m := m)
    (β := β) (hall _ ?_ ?_) (hall _ ?_ ?_) (hall _ ?_ ?_)
    hDc fun t ht g hg0 hg => ?_).trans ?_
  · simp only [hβi, hci]
  · simp only [hβj, hcj, mul_neg]
  · simp only [hβi, abs_of_nonneg hb0]
    linarith
  · simp only [hβj, abs_neg, abs_of_nonneg hb0']
    linarith
  · simp only [hβi]
    exact fun t ht => (hlight t ht).1
  · simp only [hβj, hneg]
    exact fun t ht => (hheavy _ (ht' t ht)).1
  · have hτ1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    obtain ⟨hQ0, hQ⟩ := UnequalHoles.stretch_le hE0 hE1 (sq_nonneg t) hτ1
    have h1 : g ≤ stretch E (t ^ 2) := (sq_le_sq₀ hg0 hQ0).1 (hg.trans_le hQ)
    rw [hDv, ← hE, hsum]
    simp only [hβi, hβj, hneg]
    refine mul_le_mul h1 (pow_le_pow_left₀ (by positivity) ?_ 4) (by positivity) hQ0
    have h7 : ∀ q r : ℝ, S * q / (S * r) = q * (1 / r) := fun q r => by
      rw [mul_div_mul_left _ _ hS.ne', mul_one_div]
    have h8 : α i / (S * √(ellipsoidSq P B b t)) = (5 - 2 * v) / 10 * (1 / √(radSq E b t)) := by
      rw [← h7, ← hαi]
      rfl
    have h9 : α j / (S * √(radSq E b' (-t))) = (5 + 2 * v) / 10 * (1 / √(radSq E b' (-t))) := by
      rw [← h7, ← hαj]
    rw [h8, h9, factor]
    exact add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (hlight t ht).2 (by linarith))
      (mul_le_mul_of_nonneg_left (hheavy _ (ht' t ht)).2 (by linarith)))
  · rw [mul_comm (64 * π)]
    exact mul_le_mul_of_nonneg_left hDi (sq_nonneg S)

/-- **Two black holes of comparable mass, any distance: the sharp Penrose bound for the
capacity.** Each hole has at least 30% of the total mass `2 ∑ α`. -/
theorem unequal_holes_capacity {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h3 : ∀ i, 3 / 10 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (enclosingCapacity (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i := by
  rcases le_total (61 / 50 * ∑ k, α k) (dist (c 0) (c 1)) with h | h
  · refine capacity_penrose_separation hα fun i j hij => ?_
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.trans_eq (dist_comm _ _)
    · exact absurd rfl hij
  · have hA := isCoareaFloor_capacity (brillLindquist α c) c
    have h0 := h3 0
    have h1 := h3 1
    rw [penroseMass_le_iff (mul_nonneg zero_le_two (sum_nonneg fun i _ => (hα i).le))]
    rw [Fin.sum_univ_two] at h h0 h1 ⊢
    rcases le_total (α 0) (α 1) with hle | hle
    · have := hA.unequal_holes_le (i := 0) (j := 1) (by decide) (hα 0) hle h0 h
      linarith
    · have := hA.unequal_holes_le (i := 1) (j := 0) (by decide) (hα 1) hle
        (by rwa [add_comm (α 1)]) (by rwa [add_comm (α 1), dist_comm])
      rw [add_comm (α 1)] at this
      linarith

/-- The same for the least enclosing perimeter over open sets. -/
theorem unequal_holes_perimeter {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h3 : ∀ i, 3 / 10 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (enclosingPerimeter (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (penroseMass_perimeter_le hα).trans (unequal_holes_capacity hα h3 c)

/-- **The same for the least enclosing area.** -/
theorem Area.unequal_holes_area {α : Fin 2 → ℝ} (hα : ∀ i, 0 < α i)
    (h3 : ∀ i, 3 / 10 * ∑ k, α k ≤ α i) (c : Fin 2 → E3) :
    penroseMass (Area.leastEnclosingArea (brillLindquist α c) c).toReal ≤ 2 * ∑ i, α i :=
  (Area.penroseMass_area_le_capacity hα).trans (unequal_holes_capacity hα h3 c)

end Penrose

end
