/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Capacity

/-!
# Structural laws of the enclosing capacity

* `enclosingCapacity_add_right`, `enclosingCapacity_isometry`, `enclosingCapacity_smul`: how
  the capacity of any conformal factor changes under translations, linear isometries and
  dilations of `ℝ³`.
* `capacity_brillLindquist_add`, `capacity_brillLindquist_isometry`,
  `capacity_brillLindquist_smul`: the same for Brill–Lindquist data. Multiplying all parameters
  and positions by `l > 0` multiplies the capacity by `l ^ 2`, as for an area.
* `enclosingCapacity_mono`, `capacity_brillLindquist_mono`: monotone in the conformal factor,
  so in each parameter.
* `enclosingCapacity_mono_range`, `capacity_brillLindquist_subconfiguration`: monotone in the
  set of punctures, and removing holes does not increase the capacity.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal

variable {ι κ : Type*}

/-! ### Change of variables -/

/-- Pulling test functions back along a Lipschitz homeomorphism `T`. -/
theorem enclosingCapacity_comp_le (ψ : E3 → ℝ) (c : ι → E3) (T : E3 ≃ₜ E3) {K : ℝ≥0}
    (hT : LipschitzWith K T) {k : ℝ≥0∞} (hk0 : k ≠ 0) (hk : k ≠ ∞)
    (hE : ∀ f : E3 → ℝ, ∫⁻ x, ENNReal.ofReal (ψ (T x) ^ 4 * ‖fderiv ℝ (fun y => f (T y)) x‖)
      ≤ k * ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖)) :
    enclosingCapacity (fun x => ψ (T x)) c ≤ k * enclosingCapacity ψ (fun i => T (c i)) := by
  unfold enclosingCapacity
  simp only [ENNReal.mul_iInf_of_ne hk0 hk]
  refine le_iInf fun f => le_iInf fun ⟨L, h1⟩ => le_iInf fun h2 => le_iInf fun h3 => ?_
  refine iInf_le_of_le (fun y => f (T y)) <| iInf_le_of_le ⟨_, h1.comp hT⟩ <|
    iInf_le_of_le (h2.comp_homeomorph T) <| iInf_le_of_le (fun i => ?_) (hE f)
  exact T.continuous.continuousAt.eventually (h3 i)

/-- Translations: `T x = x + v`. -/
theorem enclosingCapacity_add_right (ψ : E3 → ℝ) (c : ι → E3) (v : E3) :
    enclosingCapacity (fun x => ψ (x + v)) c = enclosingCapacity ψ (fun i => c i + v) := by
  have key : ∀ (φ : E3 → ℝ) (e : ι → E3) (w : E3),
      enclosingCapacity (fun x => φ (x + w)) e ≤ enclosingCapacity φ (fun i => e i + w) := by
    intro φ e w
    have h := enclosingCapacity_comp_le φ e (Homeomorph.addRight w) (K := 1)
      (isometry_add_right w).lipschitzWith one_ne_zero ENNReal.one_ne_top fun f => ?_
    · simpa using h
    · simp only [Homeomorph.coe_addRight, fderiv_comp_add_right, one_mul]
      exact (lintegral_add_right_eq_self
        (fun x => ENNReal.ofReal (φ x ^ 4 * ‖fderiv ℝ f x‖)) w).le
  refine (key ψ c v).antisymm ?_
  simpa using key (fun x => ψ (x + v)) (fun i => c i + v) (-v)

/-- Linear isometries: rotations and reflections. -/
theorem enclosingCapacity_isometry (ψ : E3 → ℝ) (c : ι → E3) (L : E3 ≃ₗᵢ[ℝ] E3) :
    enclosingCapacity (fun x => ψ (L x)) c = enclosingCapacity ψ (fun i => L (c i)) := by
  have key : ∀ (φ : E3 → ℝ) (e : ι → E3) (R : E3 ≃ₗᵢ[ℝ] E3),
      enclosingCapacity (fun x => φ (R x)) e ≤ enclosingCapacity φ (fun i => R (e i)) := by
    intro φ e R
    have h := enclosingCapacity_comp_le φ e R.toHomeomorph (K := 1)
      R.lipschitzWith one_ne_zero ENNReal.one_ne_top fun f => ?_
    · simpa using h
    · have hd : ∀ x, ‖fderiv ℝ (fun y => f (R y)) x‖ = ‖fderiv ℝ f (R x)‖ := fun x => by
        have h1 := R.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := x)
        exact (congrArg norm h1).trans
          ((fderiv ℝ f (R x)).opNorm_comp_linearIsometryEquiv R)
      simp only [LinearIsometryEquiv.coe_toHomeomorph, hd, one_mul]
      exact (R.measurePreserving.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
        (fun x => ENNReal.ofReal (φ x ^ 4 * ‖fderiv ℝ f x‖))).le
  refine (key ψ c L).antisymm ?_
  simpa using key (fun x => ψ (L x)) (fun i => L (c i)) L.symm

/-- Dilations. The gradient scales by `l` and the volume by `l⁻³`. -/
theorem lintegral_gradient_comp_smul (ψ f : E3 → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫⁻ x, ENNReal.ofReal (ψ (l • x) ^ 4 * ‖fderiv ℝ (fun y => f (l • y)) x‖)
      = ENNReal.ofReal ((l ^ 2)⁻¹) * ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) := by
  set F : E3 → ℝ≥0∞ := fun x => ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) with hF
  have h1 : ∀ x, ENNReal.ofReal (ψ (l • x) ^ 4 * ‖fderiv ℝ (fun y => f (l • y)) x‖)
      = ENNReal.ofReal l * F (l • x) := fun x => by
    rw [fderiv_comp_smul, norm_smul, norm_of_nonneg hl.le, hF, ← ENNReal.ofReal_mul hl.le]
    congr 1
    ring
  have h2 : ∫⁻ x, F (l • x) = ENNReal.ofReal ((l ^ 3)⁻¹) * ∫⁻ x, F x := by
    have h := (Homeomorph.smulOfNeZero l hl.ne' : E3 ≃ₜ E3).measurableEmbedding.lintegral_map
      (μ := volume) F
    have hm := Measure.map_addHaar_smul (volume : Measure E3) hl.ne'
    have h3 : Module.finrank ℝ E3 = 3 := by simp
    rw [h3, abs_of_pos (by positivity)] at hm
    have hc : ⇑(Homeomorph.smulOfNeZero l hl.ne' : E3 ≃ₜ E3) = fun x => l • x := rfl
    simp only [hc] at h
    rw [← h]
    erw [hm]
    rw [lintegral_smul_measure, smul_eq_mul]
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, ← mul_assoc,
    ← ENNReal.ofReal_mul hl.le]
  congr 2
  field_simp

/-- **Scaling law** for any conformal factor: dilating space by `l` multiplies areas by `l²`. -/
theorem enclosingCapacity_smul (ψ : E3 → ℝ) (c : ι → E3) {l : ℝ} (hl : 0 < l) :
    enclosingCapacity ψ (fun i => l • c i)
      = ENNReal.ofReal (l ^ 2) * enclosingCapacity (fun x => ψ (l • x)) c := by
  have key : ∀ (φ : E3 → ℝ) (e : ι → E3) {r : ℝ}, 0 < r →
      enclosingCapacity (fun x => φ (r • x)) e
        ≤ ENNReal.ofReal ((r ^ 2)⁻¹) * enclosingCapacity φ (fun i => r • e i) := by
    intro φ e r hr
    exact enclosingCapacity_comp_le φ e (Homeomorph.smulOfNeZero r hr.ne') (K := ‖r‖₊)
      (lipschitzWith_smul r) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
      fun f => (lintegral_gradient_comp_smul φ f hr).le
  refine le_antisymm ?_ ?_
  · have h := key (fun x => ψ (l • x)) (fun i => l • c i) (inv_pos.2 hl)
    simpa [smul_smul, hl.ne'] using h
  · refine (mul_le_mul_right (key ψ c hl) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]

/-! ### Monotonicity -/

/-- A larger conformal factor has larger capacity. -/
theorem enclosingCapacity_mono {ψ φ : E3 → ℝ} (c : ι → E3) (h0 : ∀ x, 0 ≤ ψ x)
    (h : ∀ x, ψ x ≤ φ x) : enclosingCapacity ψ c ≤ enclosingCapacity φ c := by
  refine iInf_mono fun f => iInf_mono fun _ => iInf_mono fun _ => iInf_mono fun _ =>
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  have := h0 x
  have := h x
  gcongr

/-- Fewer punctures, fewer constraints, smaller capacity. Only the set of punctures matters. -/
theorem enclosingCapacity_mono_range (ψ : E3 → ℝ) {c : ι → E3} {e : κ → E3}
    (h : Set.range e ⊆ Set.range c) : enclosingCapacity ψ e ≤ enclosingCapacity ψ c := by
  refine iInf_mono fun f => iInf_mono fun _ => iInf_mono fun _ =>
    le_iInf fun h3 => iInf_le_of_le (fun j => ?_) le_rfl
  obtain ⟨i, hi⟩ := h ⟨j, rfl⟩
  exact hi ▸ h3 i

/-! ### Brill–Lindquist data -/

variable [Fintype ι] [Fintype κ]

/-- Translating all punctures does not change the capacity. -/
theorem capacity_brillLindquist_add (a : ι → ℝ) (c : ι → E3) (v : E3) :
    enclosingCapacity (brillLindquist a fun i => c i + v) (fun i => c i + v)
      = enclosingCapacity (brillLindquist a c) c := by
  rw [← enclosingCapacity_add_right]
  congr 1
  funext x
  simp [brillLindquist]

/-- Rotating or reflecting all punctures does not change the capacity. -/
theorem capacity_brillLindquist_isometry (a : ι → ℝ) (c : ι → E3) (L : E3 ≃ₗᵢ[ℝ] E3) :
    enclosingCapacity (brillLindquist a fun i => L (c i)) (fun i => L (c i))
      = enclosingCapacity (brillLindquist a c) c := by
  rw [← enclosingCapacity_isometry]
  congr 1
  funext x
  simp [brillLindquist, ← map_sub]

theorem brillLindquist_smul (a : ι → ℝ) (c : ι → E3) {l : ℝ} (hl : 0 < l) (x : E3) :
    brillLindquist (fun i => l * a i) (fun i => l • c i) (l • x) = brillLindquist a c x := by
  unfold brillLindquist
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← smul_sub, norm_smul, norm_of_nonneg hl.le, mul_div_mul_left _ _ hl.ne']

/-- **Scaling law**: the capacity of Brill–Lindquist data is homogeneous of degree two. -/
theorem capacity_brillLindquist_smul (a : ι → ℝ) (c : ι → E3) {l : ℝ} (hl : 0 < l) :
    enclosingCapacity (brillLindquist (fun i => l * a i) fun i => l • c i) (fun i => l • c i)
      = ENNReal.ofReal (l ^ 2) * enclosingCapacity (brillLindquist a c) c := by
  rw [enclosingCapacity_smul _ _ hl]
  simp only [brillLindquist_smul a c hl]

/-- The mass read off from the capacity scales like a mass, so the ratio in the Penrose
inequality is scale invariant. -/
theorem penroseMass_capacity_smul (a : ι → ℝ) (c : ι → E3) {l : ℝ} (hl : 0 < l) :
    penroseMass (enclosingCapacity (brillLindquist (fun i => l * a i) fun i => l • c i)
        fun i => l • c i).toReal
      = l * penroseMass (enclosingCapacity (brillLindquist a c) c).toReal := by
  rw [capacity_brillLindquist_smul a c hl, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), penroseMass, penroseMass, mul_div_assoc,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]

theorem brillLindquist_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι → E3) (x : E3) :
    0 ≤ brillLindquist a c x :=
  add_nonneg zero_le_one (sum_nonneg fun i _ => div_nonneg (ha i) (norm_nonneg _))

/-- The capacity is monotone in each parameter. -/
theorem capacity_brillLindquist_mono {a b : ι → ℝ} (c : ι → E3) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) :
    enclosingCapacity (brillLindquist a c) c ≤ enclosingCapacity (brillLindquist b c) c := by
  refine enclosingCapacity_mono c (brillLindquist_nonneg ha c) fun x => ?_
  unfold brillLindquist
  gcongr with i
  exact hab i

/-- Removing holes does not increase the capacity. -/
theorem capacity_brillLindquist_subconfiguration {a : ι → ℝ} (c : ι → E3) (ha : ∀ i, 0 ≤ a i)
    {σ : κ → ι} (hσ : Function.Injective σ) :
    enclosingCapacity (brillLindquist (fun j => a (σ j)) fun j => c (σ j)) (fun j => c (σ j))
      ≤ enclosingCapacity (brillLindquist a c) c := by
  refine (enclosingCapacity_mono _ (brillLindquist_nonneg (fun j => ha (σ j)) _)
    fun x => ?_).trans (enclosingCapacity_mono_range _ (Set.range_comp_subset_range σ c))
  unfold brillLindquist
  gcongr
  refine (sum_map Finset.univ ⟨σ, hσ⟩ fun i => a i / ‖x - c i‖).symm.trans_le ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    div_nonneg (ha i) (norm_nonneg _)

end Penrose

end
