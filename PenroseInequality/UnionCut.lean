/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# The energy of a union of cut-offs

If `f` and `g` are Lipschitz with values in `[0, 1]`, then `1 - (1 - f)(1 - g)` is again a
Lipschitz cut-off with values in `[0, 1]`. Its gradient at a point where `f` and `g` are
differentiable is `(1 - g) ∇f + (1 - f) ∇g`, so its norm is at most `‖∇f‖ + ‖∇g‖`. Rademacher's
theorem makes that hold almost everywhere, so the energy of the union is at most the sum of the
two energies, with any nonnegative weight `ψ⁴`.

This is used in place of the pointwise maximum of cut-offs, which is not smooth on the set where
the two functions tie.
-/

@[expose] public section

namespace Penrose

open MeasureTheory Filter
open scoped ENNReal

/-- Pointwise bound at a point of differentiability of both functions. -/
theorem norm_fderiv_union_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hf01 : f x ∈ Set.Icc (0 : ℝ) 1)
    (hg01 : g x ∈ Set.Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (fun y => 1 - (1 - f y) * (1 - g y)) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  have hd : HasFDerivAt (fun y => 1 - (1 - f y) * (1 - g y))
      ((1 - g x) • fderiv ℝ f x + (1 - f x) • fderiv ℝ g x) x := by
    have h1 : HasFDerivAt (fun y => 1 - f y) (-fderiv ℝ f x) x := by
      simpa using (hf.hasFDerivAt).const_sub 1
    have h2 : HasFDerivAt (fun y => 1 - g y) (-fderiv ℝ g x) x := by
      simpa using (hg.hasFDerivAt).const_sub 1
    have h3 := h1.mul h2
    have h4 := (h3.const_sub 1)
    convert h4 using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      neg_apply]
    ring
  rw [hd.fderiv]
  have hA : |1 - g x| ≤ 1 := abs_le.2 ⟨by linarith [hg01.2], by linarith [hg01.1]⟩
  have hB : |1 - f x| ≤ 1 := abs_le.2 ⟨by linarith [hf01.2], by linarith [hf01.1]⟩
  calc ‖(1 - g x) • fderiv ℝ f x + (1 - f x) • fderiv ℝ g x‖
      ≤ ‖(1 - g x) • fderiv ℝ f x‖ + ‖(1 - f x) • fderiv ℝ g x‖ := norm_add_le _ _
    _ = |1 - g x| * ‖fderiv ℝ f x‖ + |1 - f x| * ‖fderiv ℝ g x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖fderiv ℝ f x‖ + 1 * ‖fderiv ℝ g x‖ := by
        gcongr
    _ = ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by ring

/-- The energy of the union cut-off is at most the sum of the two energies. -/
theorem lintegral_union_energy_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ψ f g : E → ℝ} (hψ : Measurable ψ)
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ (fun y => 1 - (1 - f y) * (1 - g y)) x‖) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) ∂μ +
        ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ g x‖) ∂μ := by
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ (fun y => 1 - (1 - f y) * (1 - g y)) x‖)
      ≤ ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) + ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ g x‖) := by
    filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with x hfx hgx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := norm_fderiv_union_le hfx hgx (hf01 x) (hg01 x)
    have hp : 0 ≤ ψ x ^ 4 := by positivity
    calc ψ x ^ 4 * ‖fderiv ℝ (fun y => 1 - (1 - f y) * (1 - g y)) x‖
        ≤ ψ x ^ 4 * (‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖) := mul_le_mul_of_nonneg_left h hp
      _ = _ := by ring
  calc ∫⁻ x, ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ (fun y => 1 - (1 - f y) * (1 - g y)) x‖) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ f x‖) +
          ENNReal.ofReal (ψ x ^ 4 * ‖fderiv ℝ g x‖)) ∂μ := lintegral_mono_ae hae
    _ = _ := by
        apply lintegral_add_left'
        have hm : Measurable fun x => ψ x ^ 4 * ‖fderiv ℝ f x‖ :=
          Measurable.mul (hψ.pow_const 4) (measurable_fderiv ℝ f).norm
        exact (ENNReal.measurable_ofReal.comp hm).aemeasurable

end Penrose
