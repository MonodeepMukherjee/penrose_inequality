/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.Spherical
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact

/-!
# Outermost horizons and the positive mass theorem in spherical symmetry

`Spherical.lean` proves `√(A / 16π) ≤ M` when the inner boundary is a horizon and no sphere
outside it is trapped. Here neither is assumed.

* `eventually_lt_h`: if `ρ → ∞`, the mass is finite and `ρ p² → 0`, far spheres are untrapped.
* `exists_outermost_horizon`: if the boundary sphere is weakly trapped, `h ≤ |p|`, there is an
  outermost horizon `b`.
* `exists_penrose`: then `√(A(b) / 16π) ≤ M`, and `b` has the least area of the spheres outside it.
* `positive_mass`, `CentredData.positive_mass`: `0 ≤ M` for a boundary sphere of nonnegative
  Misner–Sharp mass, and for a regular centre, with no hypothesis on trapped spheres.
* `CentredData.vacuum_of_mass_zero`: if `M = 0` and the centre is regular, then `μ = J = 0`.

Everything is within spherical symmetry; "outermost" refers to the spheres of symmetry.
-/

@[expose] public section

namespace Penrose

open Real Set Filter Topology

namespace SphericalData

/-- The data outside the sphere at `b`. -/
def restrict (D : SphericalData) (b : ℝ) (hb : D.a ≤ b) : SphericalData where
  a := b
  e := D.e
  ρ := D.ρ
  h := D.h
  h' := D.h'
  p := D.p
  p' := D.p'
  κ := D.κ
  e_pos x hx := D.e_pos x (hb.trans hx)
  ρ_pos x hx := D.ρ_pos x (hb.trans hx)
  hasDerivAt_ρ x hx := D.hasDerivAt_ρ x (hb.trans hx)
  hasDerivAt_h x hx := D.hasDerivAt_h x (hb.trans hx)
  hasDerivAt_p x hx := D.hasDerivAt_p x (hb.trans hx)

/-- The sphere at `b` is an outermost horizon: `θ₊ θ₋ = 0` there, and both null expansions are
positive on every sphere outside. -/
structure IsOutermostHorizon (D : SphericalData) (b : ℝ) : Prop where
  le : D.a ≤ b
  horizon : D.h b = |D.p b|
  untrapped : ∀ x, b < x → |D.p x| < D.h x

variable {D : SphericalData}

theorem DominantEnergy.restrict (hE : D.DominantEnergy) {b : ℝ} (hb : D.a ≤ b) :
    (D.restrict b hb).DominantEnergy := fun x hx => hE x (hb.trans hx)

/-- **Penrose inequality for a horizon inside the data.** Nothing is assumed about the spheres
between the inner boundary and `b`. -/
theorem penrose_of_horizon (hE : D.DominantEnergy) {b : ℝ} (hb : D.a ≤ b)
    (hB : |D.h b| = |D.p b|) (hU : ∀ x, b ≤ x → |D.p x| ≤ D.h x) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) : penroseMass (D.area b) ≤ M :=
  penrose (D := D.restrict b hb) (hE.restrict hb) hU hB hM hK

theorem IsOutermostHorizon.untrapped_le {b : ℝ} (hb : D.IsOutermostHorizon b) {x : ℝ}
    (hx : b ≤ x) : |D.p x| ≤ D.h x := by
  rcases hx.eq_or_lt with rfl | hx
  · exact hb.horizon.ge
  · exact (hb.untrapped x hx).le

theorem IsOutermostHorizon.penrose (hE : D.DominantEnergy) {b : ℝ}
    (hb : D.IsOutermostHorizon b) {M : ℝ} (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) :
    penroseMass (D.area b) ≤ M :=
  penrose_of_horizon hE hb.le (by rw [hb.horizon, abs_abs]) (fun _ => hb.untrapped_le) hM hK

/-- Every weakly trapped sphere lies inside an outermost horizon. -/
theorem IsOutermostHorizon.le_of_trapped {b : ℝ} (hb : D.IsOutermostHorizon b) {x : ℝ}
    (hx : D.h x ≤ |D.p x|) : x ≤ b :=
  not_lt.1 fun h => (hb.untrapped x h).not_ge hx

/-- There is at most one outermost horizon. -/
theorem IsOutermostHorizon.unique {b c : ℝ} (hb : D.IsOutermostHorizon b)
    (hc : D.IsOutermostHorizon c) : b = c :=
  le_antisymm (hc.le_of_trapped hb.horizon.le) (hb.le_of_trapped hc.horizon.le)

/-- The area radius does not decrease outside a sphere with `h ≥ 0` outside it. -/
theorem monotoneOn_ρ {b : ℝ} (hb : D.a ≤ b) (hh : ∀ x, b ≤ x → 0 ≤ D.h x) :
    MonotoneOn D.ρ (Ici b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (D.hasDerivAt_ρ x (hb.trans hx)).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (D.hasDerivAt_ρ x (hb.trans (le_of_lt hx))).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' := hb.trans (le_of_lt hx)
    rw [(D.hasDerivAt_ρ x hx').deriv]
    exact mul_nonneg (D.e_pos x hx').le (hh x (le_of_lt hx))

/-- An outermost horizon has the least area among the spheres outside it. -/
theorem IsOutermostHorizon.ρ_le {b : ℝ} (hb : D.IsOutermostHorizon b) {x : ℝ} (hx : b ≤ x) :
    D.ρ b ≤ D.ρ x :=
  monotoneOn_ρ hb.le (fun _ hy => (abs_nonneg _).trans (hb.untrapped_le hy)) self_mem_Ici hx hx

/-- Far spheres are untrapped. The sign of `h` comes from `ρ → ∞`. -/
theorem eventually_lt_h (hρ : Tendsto D.ρ atTop atTop) {M : ℝ} (hM : D.HasADMMass M)
    (hK : D.ExtrinsicDecay) : ∀ᶠ x in atTop, |D.p x| < D.h x := by
  have hi : Tendsto (fun x => (D.ρ x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρ
  have hp : Tendsto (fun x => D.p x ^ 2) atTop (𝓝 0) := by
    have h := hi.mul hK
    rw [zero_mul] at h
    refine h.congr' ((hρ.eventually_gt_atTop 0).mono fun x hx => ?_)
    field_simp
  have hh : Tendsto (fun x => D.h x ^ 2) atTop (𝓝 1) := by
    have h := ((hi.mul hM).const_mul 2).const_sub 1
    rw [zero_mul, mul_zero, sub_zero] at h
    refine h.congr' ((hρ.eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [hawking]
    field_simp
    ring
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((hp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    ((hh.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)).and (eventually_ge_atTop D.a)))
  have hlt : ∀ x, X ≤ x → |D.p x| < |D.h x| := fun x hx =>
    sq_lt_sq.1 (by linarith [(hX x hx).1, (hX x hx).2.1])
  have ha : ∀ x, X ≤ x → D.a ≤ x := fun x hx => (hX x hx).2.2
  have hne : ∀ x, X ≤ x → D.h x ≠ 0 := fun x hx h0 => by
    have := hlt x hx
    rw [h0, abs_zero] at this
    exact this.not_ge (abs_nonneg _)
  have hc : ContinuousOn D.h (Ici X) := fun x hx =>
    (D.hasDerivAt_h x (ha x hx)).continuousAt.continuousWithinAt
  -- a far sphere with `h > 0` exists, since otherwise `ρ` is bounded
  obtain ⟨y, hy, hpos⟩ : ∃ y, X ≤ y ∧ 0 < D.h y := by
    by_contra hcon
    push Not at hcon
    have hanti : AntitoneOn D.ρ (Ici X) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun x hx => (D.hasDerivAt_ρ x (ha x hx)).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Ici] at hx
        exact (D.hasDerivAt_ρ x (ha x (le_of_lt hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx' := ha x (le_of_lt hx)
        rw [(D.hasDerivAt_ρ x hx').deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (D.e_pos x hx').le (hcon x (le_of_lt hx))
    obtain ⟨z, hz, hXz⟩ := ((hρ.eventually_gt_atTop (D.ρ X)).and (eventually_ge_atTop X)).exists
    exact hz.not_ge (hanti self_mem_Ici hXz hXz)
  refine (eventually_ge_atTop X).mono fun x hx => ?_
  have hxpos : 0 < D.h x := by
    by_contra hn
    obtain ⟨z, hz, hz0⟩ := (convex_Ici X).isPreconnected.intermediate_value
      (mem_Ici.2 hx) (mem_Ici.2 hy) hc ⟨not_lt.1 hn, hpos.le⟩
    exact hne z hz hz0
  simpa [abs_of_pos hxpos] using hlt x hx

/-- **Existence of an outermost horizon.** If the sphere at `c` is weakly trapped, `h ≤ |p|`
(which includes `|h| ≤ |p|` and `h ≤ 0`), and far spheres are untrapped, the last weakly
trapped sphere is a horizon. -/
theorem exists_outermost_horizon {c : ℝ} (hc : D.a ≤ c) (hT : D.h c ≤ |D.p c|)
    (hfar : ∀ᶠ x in atTop, |D.p x| < D.h x) : ∃ b, c ≤ b ∧ D.IsOutermostHorizon b := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 hfar
  have hcont : ContinuousOn (fun x => D.h x - |D.p x|) (Ici c) := fun x hx =>
    ((D.hasDerivAt_h x (hc.trans hx)).continuousAt.sub
      (D.hasDerivAt_p x (hc.trans hx)).continuousAt.abs).continuousWithinAt
  set S : Set ℝ := Ici c ∩ (fun x => D.h x - |D.p x|) ⁻¹' Iic 0
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hne : S.Nonempty := ⟨c, self_mem_Ici, sub_nonpos.2 hT⟩
  have hbdd : BddAbove S := ⟨X, fun x hx => not_lt.1 fun h =>
    (sub_pos.2 (hX x h.le)).not_ge hx.2⟩
  have hb := hS.csSup_mem hne hbdd
  set b := sSup S
  have hout : ∀ x, b < x → |D.p x| < D.h x := fun x hx => by
    by_contra hn
    exact hx.not_ge (le_csSup hbdd ⟨le_of_lt (lt_of_le_of_lt hb.1 hx), sub_nonpos.2 (not_lt.1 hn)⟩)
  refine ⟨b, hb.1, hc.trans hb.1, le_antisymm (sub_nonpos.1 hb.2) ?_, hout⟩
  have hcb := hc.trans hb.1
  have hlim : Tendsto (fun x => D.h x - |D.p x|) (𝓝[>] b) (𝓝 (D.h b - |D.p b|)) :=
    ((D.hasDerivAt_h b hcb).continuousAt.sub
      (D.hasDerivAt_p b hcb).continuousAt.abs).tendsto.mono_left nhdsWithin_le_nhds
  exact sub_nonneg.1 (ge_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun x hx => (sub_pos.2 (hout x hx)).le))

/-- **Spherically symmetric spacetime Penrose inequality with no hypothesis on where the horizon
is.** If some sphere `c` is weakly trapped, an outermost horizon `b` exists outside it, it has
the least area among the spheres outside it, and `√(A(b) / 16π) ≤ M`. -/
theorem exists_penrose (hE : D.DominantEnergy) (hρ : Tendsto D.ρ atTop atTop) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) {c : ℝ} (hc : D.a ≤ c)
    (hT : D.h c ≤ |D.p c|) :
    ∃ b, c ≤ b ∧ D.IsOutermostHorizon b ∧ (∀ x, b ≤ x → D.ρ b ≤ D.ρ x) ∧
      penroseMass (D.area b) ≤ M := by
  obtain ⟨b, hcb, hb⟩ := exists_outermost_horizon hc hT (eventually_lt_h hρ hM hK)
  exact ⟨b, hcb, hb, fun _ => hb.ρ_le, hb.penrose hE hM hK⟩

/-- If `c` is weakly trapped and every sphere outside `c` has area radius at least `r ≥ 0`, then
`r / 2 ≤ M`: the inequality for the least area of the spheres enclosing `c`. -/
theorem half_le_mass_of_trapped (hE : D.DominantEnergy) (hρ : Tendsto D.ρ atTop atTop) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) {c : ℝ} (hc : D.a ≤ c)
    (hT : D.h c ≤ |D.p c|) {r : ℝ} (hr : ∀ x, c ≤ x → r ≤ D.ρ x) : r / 2 ≤ M := by
  obtain ⟨b, hcb, hb, -, h⟩ := exists_penrose hE hρ hM hK hc hT
  rw [area, penroseMass_sphere (D.ρ_pos _ hb.le).le] at h
  linarith [hr b hcb]

/-- A weakly trapped sphere forces positive mass. -/
theorem mass_pos_of_trapped (hE : D.DominantEnergy) (hρ : Tendsto D.ρ atTop atTop) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) {c : ℝ} (hc : D.a ≤ c)
    (hT : D.h c ≤ |D.p c|) : 0 < M := by
  obtain ⟨b, -, hb, -, h⟩ := exists_penrose hE hρ hM hK hc hT
  rw [area, penroseMass_sphere (D.ρ_pos _ hb.le).le] at h
  linarith [D.ρ_pos _ hb.le]

/-- **Positive mass theorem with boundary**, spherical symmetry: if the boundary sphere has
nonnegative Misner–Sharp mass then `0 ≤ M`. Trapped spheres are allowed. -/
theorem positive_mass (hE : D.DominantEnergy) (hρ : Tendsto D.ρ atTop atTop) {M : ℝ}
    (hM : D.HasADMMass M) (hK : D.ExtrinsicDecay) (h0 : 0 ≤ D.misnerSharp D.a) : 0 ≤ M := by
  by_cases hU : D.Untrapped
  · exact h0.trans (misnerSharp_le_mass hE hU hM hK le_rfl)
  · simp only [Untrapped, not_forall, not_le] at hU
    obtain ⟨c, hc, hT⟩ := hU
    exact (mass_pos_of_trapped hE hρ hM hK hc hT.le).le

end SphericalData

/-- Spherically symmetric data on `(c, ∞) × S²` whose spheres close up at a regular centre:
`ρ → 0`, `h → 1` and `p → 0` at `c`. `outside b` is the part outside the sphere at `b`. -/
structure CentredData where
  /-- position of the centre -/
  c : ℝ
  /-- radial length element -/
  e : ℝ → ℝ
  /-- area radius -/
  ρ : ℝ → ℝ
  /-- derivative of the area radius in proper distance -/
  h : ℝ → ℝ
  /-- second derivative of the area radius in proper distance -/
  h' : ℝ → ℝ
  /-- area radius times the tangential eigenvalue of `K` -/
  p : ℝ → ℝ
  /-- derivative of `p` in proper distance -/
  p' : ℝ → ℝ
  /-- radial eigenvalue of `K` -/
  κ : ℝ → ℝ
  e_pos : ∀ x, c < x → 0 < e x
  ρ_pos : ∀ x, c < x → 0 < ρ x
  hasDerivAt_ρ : ∀ x, c < x → HasDerivAt ρ (e x * h x) x
  hasDerivAt_h : ∀ x, c < x → HasDerivAt h (e x * h' x) x
  hasDerivAt_p : ∀ x, c < x → HasDerivAt p (e x * p' x) x
  ρ_centre : Tendsto ρ (𝓝[>] c) (𝓝 0)
  h_centre : Tendsto h (𝓝[>] c) (𝓝 1)
  p_centre : Tendsto p (𝓝[>] c) (𝓝 0)

namespace CentredData

/-- The data outside the sphere at `b`. -/
def outside (C : CentredData) (b : ℝ) (hb : C.c < b) : SphericalData where
  a := b
  e := C.e
  ρ := C.ρ
  h := C.h
  h' := C.h'
  p := C.p
  p' := C.p'
  κ := C.κ
  e_pos x hx := C.e_pos x (hb.trans_le hx)
  ρ_pos x hx := C.ρ_pos x (hb.trans_le hx)
  hasDerivAt_ρ x hx := C.hasDerivAt_ρ x (hb.trans_le hx)
  hasDerivAt_h x hx := C.hasDerivAt_h x (hb.trans_le hx)
  hasDerivAt_p x hx := C.hasDerivAt_p x (hb.trans_le hx)

/-- Complete asymptotically flat data with a regular centre, mass `M` and the dominant energy
condition. Each clause is the one for `SphericalData`, on the outside of every sphere. -/
structure IsAF (C : CentredData) (M : ℝ) : Prop where
  energy : ∀ b (hb : C.c < b), (C.outside b hb).DominantEnergy
  radius : Tendsto C.ρ atTop atTop
  mass : Tendsto (fun x => C.ρ x / 2 * (1 - C.h x ^ 2)) atTop (𝓝 M)
  decay : Tendsto (fun x => C.ρ x * C.p x ^ 2) atTop (𝓝 0)

/-- Misner–Sharp mass of the sphere at `x`. -/
noncomputable def misnerSharp (C : CentredData) (x : ℝ) : ℝ :=
  C.ρ x / 2 * (1 - C.h x ^ 2 + C.p x ^ 2)

variable {C : CentredData} {M : ℝ}

/-- The Misner–Sharp mass vanishes at a regular centre. -/
theorem tendsto_misnerSharp_centre : Tendsto C.misnerSharp (𝓝[>] C.c) (𝓝 0) := by
  have h := (C.ρ_centre.div_const 2).mul
    (((C.h_centre.pow 2).const_sub 1).add (C.p_centre.pow 2))
  have h0 : (0 : ℝ) / 2 * (1 - 1 ^ 2 + 0 ^ 2) = 0 := by norm_num
  rw [h0] at h
  exact h

/-- A weakly trapped sphere forces an outermost horizon `b` outside it, with
`√(A(b) / 16π) ≤ M`. -/
theorem exists_penrose (hC : C.IsAF M) {x : ℝ} (hx : C.c < x) (hT : C.h x ≤ |C.p x|) :
    ∃ b, x ≤ b ∧ (C.outside x hx).IsOutermostHorizon b ∧
      penroseMass (4 * π * C.ρ b ^ 2) ≤ M := by
  obtain ⟨b, h1, h2, -, h3⟩ := SphericalData.exists_penrose (D := C.outside x hx)
    (hC.energy x hx) hC.radius hC.mass hC.decay le_rfl hT
  exact ⟨b, h1, h2, h3⟩

theorem mass_pos_of_trapped (hC : C.IsAF M) {x : ℝ} (hx : C.c < x) (hT : C.h x ≤ |C.p x|) :
    0 < M :=
  SphericalData.mass_pos_of_trapped (D := C.outside x hx) (hC.energy x hx) hC.radius hC.mass
    hC.decay le_rfl hT

/-- With no weakly trapped sphere, every sphere has Misner–Sharp mass in `[0, M]`. -/
theorem misnerSharp_mem_Icc (hC : C.IsAF M) (hU : ∀ x, C.c < x → |C.p x| ≤ C.h x) {x : ℝ}
    (hx : C.c < x) : C.misnerSharp x ∈ Icc 0 M := by
  refine ⟨le_of_tendsto (tendsto_misnerSharp_centre (C := C)) ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact SphericalData.monotoneOn_misnerSharp (D := C.outside y hy.1) (hC.energy y hy.1)
      (fun z hz => hU z (hy.1.trans_le hz)) self_mem_Ici (mem_Ici.2 hy.2.le) hy.2.le
  · exact SphericalData.misnerSharp_le_mass (D := C.outside x hx) (hC.energy x hx)
      (fun z hz => hU z (hx.trans_le hz)) hC.mass hC.decay le_rfl

/-- **Spacetime positive mass theorem in spherical symmetry**, regular centre: the dominant
energy condition gives `0 ≤ M`. Nothing is assumed about trapped spheres. -/
theorem positive_mass (hC : C.IsAF M) : 0 ≤ M := by
  by_cases hU : ∀ x, C.c < x → |C.p x| ≤ C.h x
  · have h := misnerSharp_mem_Icc hC hU (lt_add_one C.c)
    exact h.1.trans h.2
  · push Not at hU
    obtain ⟨x, hx, hT⟩ := hU
    exact (mass_pos_of_trapped hC hx hT.le).le

/-- **Equality case.** If `M = 0`, no sphere is weakly trapped, every sphere has zero
Misner–Sharp mass, and the data are vacuum: `μ = 0` and `J = 0`. -/
theorem vacuum_of_mass_zero (hC : C.IsAF 0) {x : ℝ} (hx : C.c < x) :
    |C.p x| < C.h x ∧ C.h x ^ 2 - C.p x ^ 2 = 1 ∧ (C.outside x hx).energy x = 0 ∧
      (C.outside x hx).momentum x = 0 := by
  have hU : ∀ y, C.c < y → |C.p y| < C.h y := fun y hy =>
    not_le.1 fun hT => (mass_pos_of_trapped hC hy hT).ne rfl
  have hm : ∀ y, C.c < y → C.misnerSharp y = 0 := fun y hy => by
    have h := misnerSharp_mem_Icc hC (fun z hz => (hU z hz).le) hy
    exact le_antisymm h.2 h.1
  have hρ := C.ρ_pos x hx
  have he := (C.e_pos x hx).ne'
  have h1 : C.h x ^ 2 - C.p x ^ 2 = 1 := by
    have h := hm x hx
    rcases mul_eq_zero.1 h with h | h <;> linarith
  have h2 : HasDerivAt (C.outside x hx).misnerSharp 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => hm y hy)
  have h3 := ((C.outside x hx).hasDerivAt_misnerSharp le_rfl).unique h2
  have hE := hC.energy x hx x le_rfl
  have h4 : (C.outside x hx).energy x * C.h x - (C.outside x hx).momentum x * C.p x = 0 := by
    have hπ := pi_ne_zero
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h he
    · rcases mul_eq_zero.1 h with h | h
      · have h6 : (C.outside x hx).ρ x ≠ 0 := hρ.ne'
        exact absurd h (mul_ne_zero (mul_ne_zero four_ne_zero hπ) (pow_ne_zero 2 h6))
      · exact h
  generalize (C.outside x hx).energy x = μ at *
  generalize (C.outside x hx).momentum x = J at *
  have h5 : J * C.p x ≤ μ * |C.p x| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hE (abs_nonneg _))
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hE
  have hμ : μ = 0 := by
    have : μ * (C.h x - |C.p x|) ≤ 0 := by linarith
    nlinarith [sub_pos.2 (hU x hx)]
  refine ⟨hU x hx, h1, hμ, ?_⟩
  exact abs_nonpos_iff.1 (hμ ▸ hE)

end CentredData

/-! ### The hypotheses can be met -/

/-- Flat space, as data with a regular centre. -/
noncomputable def flatData : CentredData where
  c := 0
  e _ := 1
  ρ := id
  h _ := 1
  h' _ := 0
  p _ := 0
  p' _ := 0
  κ _ := 0
  e_pos _ _ := one_pos
  ρ_pos _ hx := hx
  hasDerivAt_ρ x _ := by simpa using hasDerivAt_id x
  hasDerivAt_h x _ := by simpa using hasDerivAt_const x (1 : ℝ)
  hasDerivAt_p x _ := by simpa using hasDerivAt_const x (0 : ℝ)
  ρ_centre := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  h_centre := tendsto_const_nhds
  p_centre := tendsto_const_nhds

theorem flatData_isAF : flatData.IsAF 0 where
  energy b hb x _ := by
    simp [SphericalData.momentum, SphericalData.energy, SphericalData.scalarCurvature,
      CentredData.outside, flatData]
  radius := tendsto_id
  mass := by simp [flatData]
  decay := by simp [flatData]

/-- The time-symmetric Schwarzschild slice of mass `2 k` in isotropic coordinates, cut at
`x = k / 2`, inside the horizon `x = k`. Its boundary sphere has `h = -1 / 3`. -/
noncomputable def schwarzschildThroughNeck (k : ℝ) (hk : 0 < k) : SphericalData where
  a := k / 2
  e x := (x + k) ^ 2 / x ^ 2
  ρ x := (x + k) ^ 2 / x
  h x := (x - k) / (x + k)
  h' x := 2 * k * x ^ 2 / (x + k) ^ 4
  p := 0
  p' := 0
  κ := 0
  e_pos x hx := by
    have : 0 < x := by linarith
    positivity
  ρ_pos x hx := by
    have : 0 < x := by linarith
    positivity
  hasDerivAt_ρ x hx := by
    have h0 : 0 < x := by linarith
    have h1 : x + k ≠ 0 := by positivity
    refine ((((hasDerivAt_id x).add_const k).pow 2).div (hasDerivAt_id x) h0.ne').congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  hasDerivAt_h x hx := by
    have h0 : 0 < x := by linarith
    have h1 : x + k ≠ 0 := by positivity
    refine (((hasDerivAt_id x).sub_const k).div ((hasDerivAt_id x).add_const k)
      h1).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  hasDerivAt_p x _ := by simp

/-- `exists_penrose` applies to this slice, whose boundary is not a horizon and which is not
`Untrapped`; the horizon found is `x = k` and the inequality is an equality. -/
theorem schwarzschildThroughNeck_spec (k : ℝ) (hk : 0 < k) :
    (schwarzschildThroughNeck k hk).DominantEnergy ∧
    Tendsto (schwarzschildThroughNeck k hk).ρ atTop atTop ∧
    (schwarzschildThroughNeck k hk).HasADMMass (2 * k) ∧
    (schwarzschildThroughNeck k hk).ExtrinsicDecay ∧
    ¬ (schwarzschildThroughNeck k hk).Untrapped ∧
    (schwarzschildThroughNeck k hk).IsOutermostHorizon k ∧
    penroseMass ((schwarzschildThroughNeck k hk).area k) = 2 * k := by
  have hk0 := hk.ne'
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun hU => ?_, ⟨?_, ?_, fun x hx => ?_⟩, ?_⟩
  · have h0 : 0 < x := by have : k / 2 ≤ x := hx
                          linarith
    have h1 : x + k ≠ 0 := by positivity
    have h2 : (schwarzschildThroughNeck k hk).scalarCurvature x = 0 := by
      simp only [SphericalData.scalarCurvature, schwarzschildThroughNeck]
      field_simp
      ring
    simp only [SphericalData.momentum, SphericalData.energy, h2]
    simp [schwarzschildThroughNeck]
  · refine tendsto_atTop_mono' _ ((eventually_gt_atTop 0).mono fun x hx => ?_) tendsto_id
    simp only [id, schwarzschildThroughNeck]
    rw [le_div_iff₀ hx]
    nlinarith
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    have h1 : x + k ≠ 0 := by positivity
    simp only [SphericalData.hawking, schwarzschildThroughNeck]
    field_simp
    ring
  · simp [SphericalData.ExtrinsicDecay, schwarzschildThroughNeck]
  · have h := hU (k / 2) le_rfl
    simp only [schwarzschildThroughNeck, Pi.zero_apply, abs_zero] at h
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  · change k / 2 ≤ k
    linarith
  · simp [schwarzschildThroughNeck]
  · simp only [schwarzschildThroughNeck, Pi.zero_apply, abs_zero]
    exact div_pos (sub_pos.2 hx) (by linarith)
  · have h1 : (schwarzschildThroughNeck k hk).ρ k = 4 * k := by
      simp only [schwarzschildThroughNeck]
      field_simp
      ring
    rw [SphericalData.area, h1, penroseMass_sphere (by positivity)]
    ring

end Penrose

end
