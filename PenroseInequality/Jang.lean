/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A barrier for the Jang equation

For spherically symmetric data, a radial graph `f` with slope `v = ∂ₛf / √(1 + (∂ₛf)²)`
solves the Jang equation when `∂ₛ v = (1 - v²) κ + 2 p / ρ - 2 h v / ρ`.
The graph blows up where `v = ±1`.

If `v` reaches `±1` at a sphere coming from inside, that sphere is trapped or marginally
trapped. So a solution with `|v| < 1` at one sphere keeps `|v| < 1` outwards for as long as
the spheres are strictly untrapped. Nothing is claimed in the inward direction: there the
equation allows blow-up at untrapped spheres.
-/

@[expose] public section

namespace Penrose

open Set Filter Topology

namespace SphericalData

variable (D : SphericalData)

/-- `v` solves the radial Jang equation at `x`. -/
def JangAt (v : ℝ → ℝ) (x : ℝ) : Prop :=
  HasDerivAt v (D.e x * ((1 - v x ^ 2) * D.κ x + 2 * D.p x / D.ρ x
    - 2 * D.h x * v x / D.ρ x)) x

variable {D}

/-- A function that is at most its value at `x` just to the left has derivative `≥ 0`. -/
theorem deriv_nonneg_of_left_le {v : ℝ → ℝ} {v' x : ℝ} (hv : HasDerivAt v v' x)
    (h : ∀ᶠ y in 𝓝[<] x, v y ≤ v x) : 0 ≤ v' := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
    (hv.hasDerivWithinAt (s := Iio x))) ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.2 hy) (sub_nonpos.2 (le_of_lt hxy))

/-- If the slope reaches `1` at `x` from inside, then `h ≤ p` there, that is `θ₋ ≤ 0`. -/
theorem JangAt.h_le_p {v : ℝ → ℝ} {x : ℝ} (hx : D.a ≤ x) (hv : D.JangAt v x)
    (h1 : v x = 1) (hle : ∀ᶠ y in 𝓝[<] x, v y ≤ 1) : D.h x ≤ D.p x := by
  have h2 := deriv_nonneg_of_left_le hv (by rwa [h1])
  have h3 : D.e x * ((1 - v x ^ 2) * D.κ x + 2 * D.p x / D.ρ x - 2 * D.h x * v x / D.ρ x)
      = D.e x * (2 / D.ρ x) * (D.p x - D.h x) := by
    rw [h1]
    ring
  have h4 : 0 < D.e x * (2 / D.ρ x) :=
    mul_pos (D.e_pos x hx) (div_pos two_pos (D.ρ_pos x hx))
  rw [h3] at h2
  linarith [nonneg_of_mul_nonneg_right h2 h4]

/-- If the slope reaches `-1` at `x` from inside, then `h ≤ -p` there, that is `θ₊ ≤ 0`. -/
theorem JangAt.h_le_neg_p {v : ℝ → ℝ} {x : ℝ} (hx : D.a ≤ x) (hv : D.JangAt v x)
    (h1 : v x = -1) (hle : ∀ᶠ y in 𝓝[<] x, -1 ≤ v y) : D.h x ≤ -D.p x := by
  have h2 := deriv_nonneg_of_left_le hv.fun_neg
    (hle.mono fun y hy => by rw [h1]; linarith)
  have h3 : -(D.e x * ((1 - v x ^ 2) * D.κ x + 2 * D.p x / D.ρ x
      - 2 * D.h x * v x / D.ρ x)) = D.e x * (2 / D.ρ x) * (-D.p x - D.h x) := by
    rw [h1]
    ring
  have h4 : 0 < D.e x * (2 / D.ρ x) :=
    mul_pos (D.e_pos x hx) (div_pos two_pos (D.ρ_pos x hx))
  rw [h3] at h2
  linarith [nonneg_of_mul_nonneg_right h2 h4]

/-- **Jang barrier.** If `|v| < 1` at `b` and all spheres from `b` outwards are strictly
untrapped, the slope never reaches `±1` outside `b`. -/
theorem jang_abs_lt_one {v : ℝ → ℝ} {b : ℝ} (hb : D.a ≤ b)
    (hv : ∀ x, b ≤ x → D.JangAt v x) (hU : ∀ x, b < x → |D.p x| < D.h x)
    (h0 : |v b| < 1) : ∀ x, b ≤ x → |v x| < 1 := by
  by_contra! hc
  obtain ⟨z, hz, hz1⟩ := hc
  have hcont : ContinuousOn (fun x => |v x|) (Ici b) := fun x hx =>
    (hv x hx).continuousAt.abs.continuousWithinAt
  let S := {x ∈ Ici b | 1 ≤ |v x|}
  have hS : IsClosed S := by
    have := hcont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_Ici (a := (1 : ℝ)))
    exact this
  have hbdd : BddBelow S := ⟨b, fun x hx => hx.1⟩
  obtain ⟨hxb, hx1⟩ : sInf S ∈ S := hS.csInf_mem ⟨z, hz, hz1⟩ hbdd
  set x := sInf S
  have hbx : b < x := lt_of_le_of_ne hxb fun h => absurd hx1 (not_le.2 (h ▸ h0))
  have hin : ∀ᶠ y in 𝓝[<] x, |v y| ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT hbx] with y hy
    by_contra! hlt
    exact absurd (csInf_le hbdd ⟨hy.1.le, hlt.le⟩) (not_le.2 hy.2)
  have hle : |v x| ≤ 1 :=
    le_of_tendsto ((hv x hxb).continuousAt.abs.tendsto.mono_left nhdsWithin_le_nhds) hin
  have hax := hb.trans hxb
  have hp := abs_lt.1 (hU x hbx)
  rcases (abs_eq zero_le_one).1 (le_antisymm hle hx1) with h | h
  · have := (hv x hxb).h_le_p hax h (hin.mono fun y hy => (abs_le.1 hy).2)
    linarith
  · have := (hv x hxb).h_le_neg_p hax h (hin.mono fun y hy => (abs_le.1 hy).1)
    linarith

end SphericalData

end Penrose

end
