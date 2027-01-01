/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.TightEstimates

/-!
# The area integrand on the quadrupole surface

`integrand_le` bounds `ψ⁴ (r² + (1 - x²) r'² / 2)` by `16`, plus a term linear in the potential,
plus an explicit quadratic form, plus a small multiple of `q²`.
-/

@[expose] public section

namespace Penrose

open Real

/-- The quadratic part of the area integrand, in units of `q²`; `w = x² (1 - x²)`. -/
noncomputable def quadPart (p t l w : ℝ) : ℝ :=
  32 * (25 / 49 * p ^ 2 - 15 / 7 * p ^ 2 - 20 / 7 * (l * p * t)) + 24 * (2 / 7 * p + l * t) ^ 2
    + 64 * (5 / 7) * p * (2 / 7 * p + l * t) + 16 * (25 / 49) * p ^ 2 + 72 * (25 / 49) * w

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

theorem quartic_le {q ω ψ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 1600) (hω : |ω| ≤ 1 / 2)
    (hψ : 0 ≤ ψ) (hU : ψ ≤ 2 + q * ω) :
    ψ ^ 4 ≤ 16 + 32 * (q * ω) + q ^ 2 * (24 * ω ^ 2 + 1 / 1000) := by
  have aq : |q| ≤ 1 / 1600 := by rwa [abs_of_nonneg hq]
  have w2 := abs_mul_le_of hω hω
  have w3 := abs_le.1 (abs_mul_le_of aq (abs_mul_le_of hω w2))
  have w4 := abs_le.1 (abs_mul_le_of (abs_mul_le_of aq aq) (abs_mul_le_of w2 w2))
  have b := mul_le_mul_of_nonneg_left (show 8 * (q * (ω * (ω * ω)))
    + q * q * (ω * ω * (ω * ω)) ≤ 1 / 1000 by linarith) (sq_nonneg q)
  calc ψ ^ 4 ≤ (2 + q * ω) ^ 4 := by gcongr
    _ = 16 + 32 * (q * ω) + q ^ 2 * (24 * ω ^ 2)
        + q ^ 2 * (8 * (q * (ω * (ω * ω))) + q * q * (ω * ω * (ω * ω))) := by ring
    _ ≤ _ := by linarith

/-- The product of the quartic bound and the area factor `1 + q h₁`. -/
theorem combine_le {q p σ η h₂ h₁ ω ψ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 1600)
    (sσ : |σ| ≤ 1 / 3) (sη : |η| ≤ 1 / 400) (sq3 : |q * h₂| ≤ 1 / 1600 * (3 / 2))
    (s1 : |h₁| ≤ 3 / 2) (sω : |ω| ≤ 1 / 2) (hω : ω = σ + η) (hh₁ : h₁ = 10 / 7 * p + q * h₂)
    (hF0 : 0 ≤ 1 + q * h₁) (hψ : 0 ≤ ψ) (hU : ψ ≤ 2 + q * ω) :
    ψ ^ 4 * (1 + q * h₁) ≤ 16 + (32 * (q * ω) + 16 * (q * h₁))
      + q ^ 2 * (24 * σ ^ 2 + 32 * (10 / 7 * (p * σ)) + 7 / 20) := by
  have hω2 : ω ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg ω) sω 2
    rw [sq_abs] at this
    linarith
  have hω0 := sq_nonneg ω
  refine (mul_le_mul_of_nonneg_right (quartic_le hq hq1 sω hψ hU) hF0).trans ?_
  have t1 : ω ^ 2 ≤ σ ^ 2 + 1 / 500 := by
    have c1 := abs_le.1 (abs_mul_le_of sσ sη)
    have c2 := abs_le.1 (abs_mul_le_of sη sη)
    have : ω ^ 2 = σ ^ 2 + 2 * (σ * η) + η * η := by
      rw [hω]
      ring
    linarith
  have t2 : ω * h₁ ≤ 10 / 7 * (p * σ) + 9 / 2000 := by
    have c1 := abs_le.1 (abs_mul_le_of sσ sq3)
    have c2 := abs_le.1 (abs_mul_le_of sη s1)
    have : ω * h₁ = 10 / 7 * (p * σ) + σ * (q * h₂) + η * h₁ := by
      rw [hω]
      linear_combination σ * hh₁
    linarith
  have t3 : q * (h₁ * (24 * ω ^ 2 + 1 / 1000)) ≤ 1 / 100 := by
    have c0 : |24 * ω ^ 2 + 1 / 1000| ≤ 61 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have c1 := abs_le.1 (abs_mul_le_of (by rwa [abs_of_nonneg hq] : |q| ≤ 1 / 1600)
      (abs_mul_le_of s1 c0))
    linarith
  have t4 := mul_le_mul_of_nonneg_left (show 24 * ω ^ 2 + 1 / 1000 + 32 * (ω * h₁)
    + q * (h₁ * (24 * ω ^ 2 + 1 / 1000)) ≤ 24 * σ ^ 2 + 32 * (10 / 7 * (p * σ)) + 7 / 20 by
      linarith) (sq_nonneg q)
  linarith

/-- **Pointwise bound of the area integrand** on the quadrupole surface `r = 1 + (5/7) q P₂`. -/
theorem integrand_le {q p t l ε w ψ : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 1600) (hp : |p| ≤ 1)
    (ht : |t| ≤ 1) (hl : |l| ≤ 1 / 40) (hε : |ε| ≤ 1 / 800) (hw : 0 ≤ w) (hw1 : w ≤ 1 / 4)
    (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 2 + q * (2 / 7 * p + l * t + ε
      + q * (25 / 49 * p ^ 2 - 15 / 7 * p ^ 2 - 20 / 7 * (l * p * t) + 1 / 80))) :
    ψ ^ 4 * ((1 + 5 / 7 * q * p) ^ 2 + 225 / 98 * q ^ 2 * w)
      ≤ 16 + 32 * (q * (p + l * t + ε)) + q ^ 2 * (quadPart p t l w + 3 / 4) := by
  have hp2 : p ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one p).2 hp
  have hlt := abs_mul_le_of hl ht
  have hlpt : |l * p * t| ≤ 1 / 40 := by
    have := abs_mul_le_of (abs_mul_le_of hl hp) ht
    linarith
  have hp0 := sq_nonneg p
  have ap := abs_le.1 hp
  have alt := abs_le.1 hlt
  have alpt := abs_le.1 hlpt
  have aε := abs_le.1 hε
  obtain ⟨σ, hσ⟩ : ∃ z, z = 2 / 7 * p + l * t := ⟨_, rfl⟩
  obtain ⟨ω₂, hω₂⟩ : ∃ z, z = 25 / 49 * p ^ 2 - 15 / 7 * p ^ 2
      - 20 / 7 * (l * p * t) + 1 / 80 := ⟨_, rfl⟩
  have sσ : |σ| ≤ 1 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have s2 : |ω₂| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have sq2 : |q * ω₂| ≤ 1 / 1600 * 2 := abs_mul_le_of (by rwa [abs_of_nonneg hq]) s2
  have aq2 := abs_le.1 sq2
  obtain ⟨η, hη⟩ : ∃ z, z = ε + q * ω₂ := ⟨_, rfl⟩
  have sη : |η| ≤ 1 / 400 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨h₂, hh₂⟩ : ∃ z, z = 25 / 49 * (p ^ 2 + 9 / 2 * w) := ⟨_, rfl⟩
  have s3 : |h₂| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have sq3 : |q * h₂| ≤ 1 / 1600 * (3 / 2) := abs_mul_le_of (by rwa [abs_of_nonneg hq]) s3
  have aq3 := abs_le.1 sq3
  obtain ⟨h₁, hh₁⟩ : ∃ z, z = 10 / 7 * p + q * h₂ := ⟨_, rfl⟩
  have s1 : |h₁| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨ω, hω⟩ : ∃ z, z = σ + η := ⟨_, rfl⟩
  have sω : |ω| ≤ 1 / 2 := by
    have a := abs_le.1 sσ
    have b := abs_le.1 sη
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU : ψ ≤ 2 + q * ω := by
    rw [hω, hη, hσ, hω₂]
    linarith
  have hF : (1 + 5 / 7 * q * p) ^ 2 + 225 / 98 * q ^ 2 * w = 1 + q * h₁ := by
    rw [hh₁, hh₂]
    ring
  have a1 := abs_le.1 s1
  have hF0 : 0 ≤ 1 + q * h₁ := by nlinarith
  have h5 := combine_le (p := p) hq hq1 sσ sη sq3 s1 sω hω hh₁ hF0 hψ hU
  have hQ : quadPart p t l w = 32 * (ω₂ - 1 / 80) + 24 * σ ^ 2 + 32 * (10 / 7 * (p * σ))
      + 16 * h₂ := by
    rw [quadPart, hω₂, hσ, hh₂]
    ring
  have h6 : 32 * (q * ω) + 16 * (q * h₁) = 32 * (q * (p + l * t + ε))
      + q ^ 2 * (32 * ω₂ + 16 * h₂) := by
    rw [hω, hη, hh₁, hσ]
    ring
  rw [hF, hQ]
  linarith

end Penrose

end
