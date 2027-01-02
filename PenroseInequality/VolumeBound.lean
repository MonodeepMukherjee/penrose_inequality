/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Layer
public import PenroseInequality.Isoperimetric

/-!
# The sharp volume bound for a potential

For the smoothed potential `u` of a positive measure of mass `S` on `ℝ³`,

`|{u ≥ a}| ≤ (4π / 3) (S / a)³`,

the value for a point mass. The flux bound and the isoperimetric inequality give, for
`V(s) = |{u ≥ s}|`, the discrete differential inequality
`9 β² V(t)^{4/3} (t - s) ≤ 4π S (V(s) - V(t))` with `β³ = 4π / 3`, which is integrated here.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Filter Topology Metric

/-- A function that grows at rate `m` up to quadratic errors grows at rate `m`. -/
theorem growth_of_quadratic_error {w : ℝ → ℝ} {m C s t : ℝ} (hst : s ≤ t)
    (h : ∀ x y, s ≤ x → x ≤ y → y ≤ t → m * (y - x) - C * (y - x) ^ 2 ≤ w y - w x) :
    m * (t - s) ≤ w t - w s := by
  have key : ∀ N : ℕ, m * (t - s) - C * (t - s) ^ 2 * (1 / ((N : ℝ) + 1)) ≤ w t - w s := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    set δ := (t - s) / ((N : ℝ) + 1) with hδ
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hN.le
    have hNδ : ((N : ℝ) + 1) * δ = t - s := by
      rw [hδ]
      field_simp
    have hk : ∀ k : ℕ, k ≤ N + 1 → (k : ℝ) * (m * δ - C * δ ^ 2) ≤ w (s + k * δ) - w s := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast hk
        have h3 : ((k : ℝ) + 1) * δ ≤ t - s := by
          rw [← hNδ]
          gcongr
        have h4 := h (s + k * δ) (s + ((k : ℝ) + 1) * δ)
          (by linarith [mul_nonneg k.cast_nonneg hδ0]) (by linarith) (by linarith)
        have h5 : s + ((k : ℝ) + 1) * δ - (s + k * δ) = δ := by ring
        rw [h5] at h4
        push_cast
        linarith
    have h6 := hk (N + 1) le_rfl
    push_cast at h6
    rw [hNδ] at h6
    have h7 : s + (t - s) = t := by ring
    rw [h7] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [hδ]
    field_simp
  have hl : Tendsto (fun N : ℕ => m * (t - s) - C * (t - s) ^ 2 * (1 / ((N : ℝ) + 1))) atTop
      (𝓝 (m * (t - s) - C * (t - s) ^ 2 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_sub _
  rw [mul_zero, sub_zero] at hl
  exact le_of_tendsto hl (Eventually.of_forall key)

/-- One step of the differential inequality, for `p = V(s)^{1/3}` and `q = V(t)^{1/3}`. -/
theorem inv_step {p q x P : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hpP : p ≤ P) (hx : 0 ≤ x)
    (h : q ^ 3 + x * q ^ 4 ≤ p ^ 3) : x / 3 - P * x ^ 2 ≤ q⁻¹ - p⁻¹ := by
  have hp : 0 < p := hq.trans_le hqp
  have hy : 0 ≤ x * q := by positivity
  have h1 : p * (1 - x * q / 3 + (x * q) ^ 2) ≥ q := by
    have h2 : 0 ≤ 1 - x * q / 3 + (x * q) ^ 2 := by nlinarith [sq_nonneg (x * q - 1 / 6)]
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    set y := x * q with hydef
    have h3 : q ^ 3 * (1 + y) ≤ p ^ 3 := by
      rw [hydef]
      linarith
    have h4 : 1 - y + 3 * y ^ 2 ≤ (1 - y / 3 + y ^ 2) ^ 3 := by
      have h5 : (1 - y / 3 + y ^ 2) ^ 3 - (1 - y + 3 * y ^ 2)
          = (y ^ 2 - y / 3) ^ 2 * (3 + (y ^ 2 - y / 3)) := by ring
      have h6 : 0 ≤ 3 + (y ^ 2 - y / 3) := by nlinarith [sq_nonneg (y - 1 / 6)]
      linarith [mul_nonneg (sq_nonneg (y ^ 2 - y / 3)) h6]
    have h7 : 0 ≤ 1 - y + 3 * y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 6)]
    have h8 : 1 ≤ (1 + y) * (1 - y + 3 * y ^ 2) := by
      have : (1 + y) * (1 - y + 3 * y ^ 2) = 1 + 2 * y ^ 2 + 3 * y ^ 3 := by ring
      rw [this]
      linarith [pow_nonneg hy 2, pow_nonneg hy 3]
    calc q ^ 3 = q ^ 3 * 1 := (mul_one _).symm
      _ ≤ q ^ 3 * ((1 + y) * (1 - y + 3 * y ^ 2)) := by gcongr
      _ = q ^ 3 * (1 + y) * (1 - y + 3 * y ^ 2) := by ring
      _ ≤ p ^ 3 * (1 - y / 3 + y ^ 2) ^ 3 := by gcongr
      _ = _ := by ring
  have h2 : p⁻¹ ≤ q⁻¹ * (1 - x * q / 3 + (x * q) ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ hq, inv_mul_le_iff₀ hp]
    exact h1
  have h3 : q⁻¹ * (1 - x * q / 3 + (x * q) ^ 2) = q⁻¹ - x / 3 + q * x ^ 2 := by field_simp
  have h4 : q * x ^ 2 ≤ P * x ^ 2 := by
    gcongr
    exact hqp.trans hpP
  linarith

/-- The differential inequality `κ V(t)^{4/3} (t - s) ≤ V(s) - V(t)` forces
`V(a) ≤ (3 / (κ a))³`. -/
theorem volume_ode {v : ℝ → ℝ} {κ a : ℝ} (ha : 0 < a) (hκ : 0 < κ) (h0 : ∀ s, 0 ≤ v s)
    (hmono : ∀ s t, 0 < s → s ≤ t → v t ≤ v s)
    (h : ∀ s t, 0 < s → s < t → κ * (t - s) * v t ^ 4 ≤ v s ^ 3 - v t ^ 3) :
    v a * (κ * a) ≤ 3 := by
  rcases (h0 a).eq_or_lt with h1 | h1
  · rw [← h1, zero_mul]
    norm_num
  have key : ∀ s, 0 < s → s ≤ a → κ / 3 * (a - s) ≤ (v a)⁻¹ := by
    intro s hs hsa
    have hg := growth_of_quadratic_error (w := fun z => (v z)⁻¹) (m := κ / 3)
      (C := v s * κ ^ 2) hsa fun x y hx hxy hy => by
        have hx0 := hs.trans_le hx
        have hvy : 0 < v y := h1.trans_le (hmono y a (hx0.trans_le hxy) hy)
        have hst : v y ^ 3 + κ * (y - x) * v y ^ 4 ≤ v x ^ 3 := by
          rcases hxy.eq_or_lt with h2 | h2
          · rw [h2]
            simp
          · linarith [h x y hx0 h2]
        have := inv_step hvy (hmono x y hx0 hxy) (hmono s x hs hx)
          (mul_nonneg hκ.le (sub_nonneg.2 hxy)) hst
        refine le_trans (le_of_eq ?_) this
        ring
    have h2 : 0 ≤ (v s)⁻¹ := inv_nonneg.2 (h0 s)
    linarith
  have h2 : κ / 3 * a ≤ (v a)⁻¹ := by
    have hl : Tendsto (fun s => κ / 3 * (a - s)) (𝓝[>] 0) (𝓝 (κ / 3 * (a - 0))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [sub_zero] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with s hs using key s hs.1 hs.2.le
  have h3 := mul_le_mul_of_nonneg_left h2 h1.le
  rw [mul_inv_cancel₀ h1.ne'] at h3
  linarith

section

variable {μ : Measure E3} [IsFiniteMeasure μ] {d : ℝ}

/-- Flux and isoperimetry between two levels, with cut-off parameter `η`. -/
theorem volume_step_aux (hd : 0 < d) {s t η : ℝ} (hs : 0 < s) (hη : 0 < η)
    (hst : s + 2 * η < t) :
    (t - s - 2 * η) * (3 * ballConst * (volume.real {x | t ≤ pot μ d x} ^ (1 / 3 : ℝ)) ^ 2) ^ 2
      ≤ 4 * π * μ.real univ
        * (volume.real {x | s ≤ pot μ d x} - volume.real {x | t ≤ pot μ d x}) := by
  have hJ : 0 < t - s - 2 * η := by linarith
  obtain ⟨g, hg, hgq⟩ := exists_density (q := fun _ => 1) continuous_const
    (fun _ => zero_le_one) hs hη hst hJ (by simp; linarith)
  have hiso := isoperimetric_fun (contDiff_layer (μ := μ) hd hg) (hasCompactSupport_layer hd hg)
    (fun x => hg.prim_nonneg _) zero_le_one fun x => hg.prim_le_one _
  rw [mul_one] at hiso
  have hcs := sq_integral_layer_le (μ := μ) hd hg (W := fun _ => 1) continuous_const
    (C := (t - s - 2 * η)⁻¹) fun z _ => by
      rw [one_pow, one_mul, ← one_div, le_div_iff₀' hJ]
      exact hgq z
  simp only [one_mul] at hcs
  have hsub : {x | t ≤ pot μ d x} ⊆ {x | 1 ≤ layer μ d g s x} := fun x hx =>
    (hg.eq_one hx).ge
  have hfin : volume {x | 1 ≤ layer μ d g s x} ≠ ⊤ := by
    refine ((measure_mono fun x hx => ?_).trans_lt
      (isCompact_superlevel (μ := μ) hd hs).measure_lt_top).ne
    by_contra h
    have h1 : 1 ≤ layer μ d g s x := hx
    rw [layer, hg.eq_zero (not_le.1 h).le] at h1
    norm_num at h1
  have hV := measureReal_mono hsub hfin
  have hb := ballConst_pos.le
  have h1 : 3 * ballConst * (volume.real {x | t ≤ pot μ d x} ^ (1 / 3 : ℝ)) ^ 2
      ≤ ∫ x, ‖fderiv ℝ (layer μ d g s) x‖ := by
    refine le_trans ?_ hiso
    gcongr
  have h2 := (pow_le_pow_left₀ (by positivity) h1 2).trans hcs
  calc _ ≤ (t - s - 2 * η) * _ := mul_le_mul_of_nonneg_left h2 hJ.le
    _ = _ := by field_simp

/-- **Sharp volume bound**: `|{u ≥ a}|^{1/3} ≤ (4π/3)^{1/3} S / a`. -/
theorem volume_rpow_le (hd : 0 < d) {a S : ℝ} (ha : 0 < a) (hS : 0 < S)
    (hμ : μ.real univ = S) :
    volume.real {x | a ≤ pot μ d x} ^ (1 / 3 : ℝ) ≤ ballConst * S / a := by
  have hb := ballConst_pos
  set V : ℝ → ℝ := fun s => volume.real {x | s ≤ pot μ d x} with hV
  have hc : ∀ s, (V s ^ (1 / 3 : ℝ)) ^ 3 = V s := fun s =>
    BrunnMinkowski3D.rpow_third_cube measureReal_nonneg
  have hmono : ∀ s t, 0 < s → s ≤ t → V t ≤ V s := fun s t hs hst =>
    measureReal_mono (fun x hx => hst.trans hx)
      (isCompact_superlevel (μ := μ) hd hs).measure_lt_top.ne
  have hstep : ∀ s t, 0 < s → s < t → 3 / (ballConst * S) * (t - s) * (V t ^ (1 / 3 : ℝ)) ^ 4
      ≤ (V s ^ (1 / 3 : ℝ)) ^ 3 - (V t ^ (1 / 3 : ℝ)) ^ 3 := by
    intro s t hs hst
    have hl : Tendsto (fun η => (t - s - 2 * η)
        * (3 * ballConst * (V t ^ (1 / 3 : ℝ)) ^ 2) ^ 2) (𝓝[>] 0)
        (𝓝 ((t - s - 2 * 0) * (3 * ballConst * (V t ^ (1 / 3 : ℝ)) ^ 2) ^ 2)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h1 := le_of_tendsto hl (b := 4 * π * S * (V s - V t)) (by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (t - s) / 2 by linarith)] with η hη
      rw [← hμ]
      exact volume_step_aux hd hs hη.1 (by linarith [hη.2]))
    rw [hc, hc]
    have h2 : 4 * π = 3 * ballConst ^ 3 := by
      rw [ballConst_cube]
      ring
    rw [h2, mul_zero, sub_zero] at h1
    set v := V t ^ (1 / 3 : ℝ)
    have h3 : 3 / (ballConst * S) * (t - s) * v ^ 4
        = (t - s) * (3 * ballConst * v ^ 2) ^ 2 / (3 * ballConst ^ 3 * S) := by
      field_simp
    rw [h3, div_le_iff₀ (by positivity)]
    linarith
  have h := volume_ode (v := fun s => V s ^ (1 / 3 : ℝ)) ha
    (show 0 < 3 / (ballConst * S) by positivity) (fun s => by positivity)
    (fun s t hs hst => rpow_le_rpow measureReal_nonneg (hmono s t hs hst) (by norm_num)) hstep
  rw [le_div_iff₀ ha]
  have h4 : V a ^ (1 / 3 : ℝ) * (3 / (ballConst * S) * a)
      = 3 * (V a ^ (1 / 3 : ℝ) * a) / (ballConst * S) := by ring
  simp only [h4] at h
  rw [div_le_iff₀ (by positivity)] at h
  change V a ^ (1 / 3 : ℝ) * a ≤ _
  linarith

/-- `|{u ≥ a}| ≤ (4π / 3) (S / a)³`, with equality for a point mass and no smoothing. -/
theorem volume_superlevel_le (hd : 0 < d) {a S : ℝ} (ha : 0 < a) (hS : 0 < S)
    (hμ : μ.real univ = S) :
    volume.real {x | a ≤ pot μ d x} ≤ 4 * π / 3 * (S / a) ^ 3 := by
  have h := pow_le_pow_left₀ (by positivity) (volume_rpow_le hd ha hS hμ) 3
  rw [BrunnMinkowski3D.rpow_third_cube measureReal_nonneg] at h
  refine h.trans_eq ?_
  rw [← ballConst_cube]
  ring

end

end Penrose

end
