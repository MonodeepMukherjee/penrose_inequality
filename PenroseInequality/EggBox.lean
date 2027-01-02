/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.StarSurface
public import PenroseInequality.UnequalHoles

/-!
# Eggs around two black holes, from a table of integers

Units `S = ∑ α = M / 2`. Two holes with mass shares `q` and `1 - q` lie on an axis at `a` and `-b`.
The egg is `r = 1 / p(t)`, `p` a cubic in the cosine `t` of the angle to the axis. An `EggBox`
gives `a, b, q` and the coefficients of `p` as polynomials in two parameters `X, Y ∈ [0, 1]`,
and polynomial bounds in `(t, X, Y)` for the two potentials and for the slope of the surface.

`EggBox.Valid.le`: if the integer checks of `PolyCheck3` pass, the area of every egg in the box is
at most `16 π M²`, and so is every coarea floor.
-/

@[expose] public section

namespace Penrose

open Real MeasureTheory Set Finset Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace
open PolyCheck PolyCheck3 PolyCheck3.PolyExpr3

/-! ### The mean of an expression over the sphere -/

/-- A checked bound for the mean over the sphere, for any expression. -/
theorem integral_val_le {E : PolyExpr3} {K L : ℤ} {b n m k d : ℕ}
    (h : checkMean E K L b n m k d = true) (hdeg : (degs E).1 + 1 ≤ 2 * k) {e : E3}
    (he : ‖e‖ = 1) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ∫ ω : sphere (0 : E3) 1, E.val ⟪e, (ω : E3)⟫ u v ∂(volume : Measure E3).toSphere
      ≤ 4 * π * K := by
  obtain ⟨hL, hlen, hdvd, hle⟩ := meanList_le_of_check h
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hint : ∀ u v : ℝ, (L : ℝ) * ∫ ω : sphere (0 : E3) 1, E.val ⟪e, (ω : E3)⟫ u v
      ∂(volume : Measure E3).toSphere
      = 4 * π * eval2 (meanList L 0 E.coeffs) u v := fun u v => by
    have := UnequalHoles.integral_eval3 he u v 0 k E.coeffs ((length_coeffs_le E).trans hdeg)
      (fun i hi => hdvd i (by omega))
    simpa only [mul_zero, pow_zero, one_mul, eval3_coeffs] using this
  have hcont : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → Continuous fun t =>
      (K * L : ℝ) - eval2 (meanList L 0 E.coeffs) (f t) (g t) := by
    intro f g hf hg
    have h1 : ∀ p : List ℤ, Continuous fun t => eval1 p (g t) := fun p => by
      induction p with
      | nil => exact continuous_const
      | cons c p ih => exact continuous_const.add (hg.mul ih)
    refine continuous_const.sub ?_
    generalize meanList L 0 E.coeffs = P
    induction P with
    | nil => exact continuous_const
    | cons p P ih => exact (h1 p).add (hf.mul ih)
  have hbox : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → InBox (0, 0) u := fun u h0 h1 => by
    simp [InBox, h0, h1]
  have hmain : 0 ≤ (K * L : ℝ) - eval2 (meanList L 0 E.coeffs) u v := by
    refine InBox.induction (hcont _ _ continuous_id continuous_const) (fun x hx => ?_)
      (hbox u hu0 hu1)
    refine InBox.induction (hcont _ _ continuous_const continuous_id) (fun y hy => ?_)
      (hbox v hv0 hv1)
    have h1 := hle x y hx hy
    have h2 := UnequalHoles.integral_eval3 he x y 0 k (hom meanFrac E).coeffs hlen
      (fun i hi => hdvd i (by omega))
    simp only [mul_zero, pow_zero, one_mul, val_hom_meanFrac E _ hx hy] at h2
    rw [integral_const_mul, mul_left_comm, hint] at h2
    have hD : 0 < (1 + x) ^ (degs E).2.1 * (1 + y) ^ (degs E).2.2 := by positivity
    have h4 : (1 + x) ^ (degs E).2.1 * (1 + y) ^ (degs E).2.2
        * eval2 (meanList L 0 E.coeffs) (x / (1 + x)) (y / (1 + y))
        = eval2 (meanList L 0 (hom meanFrac E).coeffs) x y := by
      refine mul_left_cancel₀ (by positivity : 4 * π ≠ 0) ?_
      rw [← h2]
      ring
    rw [← h4] at h1
    have h5 : eval2 (meanList L 0 E.coeffs) (x / (1 + x)) (y / (1 + y)) ≤ K * L := by
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) hD
      ring
    simpa [sub_nonneg] using h5
  have h6 := mul_le_mul_of_nonneg_left (sub_nonneg.1 hmain) (by positivity : 0 ≤ 4 * π)
  rw [← hint] at h6
  exact le_of_mul_le_mul_left (by linarith) hL'

/-! ### Substitution without spurious degrees

`subst1` ends in a product with `0`, which costs one degree in the checker. These do not. -/

def tight1 (Z : PolyExpr3) : List ℤ → PolyExpr3
  | [] => c 0
  | [k] => c k
  | k :: l :: p => add (c k) (mul Z (tight1 Z (l :: p)))

def tight2 (Y Z : PolyExpr3) : List (List ℤ) → PolyExpr3
  | [] => c 0
  | [p] => tight1 Z p
  | p :: q :: P => add (tight1 Z p) (mul Y (tight2 Y Z (q :: P)))

def tight3 (X Y Z : PolyExpr3) : List (List (List ℤ)) → PolyExpr3
  | [] => c 0
  | [p] => tight2 Y Z p
  | p :: q :: P => add (tight2 Y Z p) (mul X (tight3 X Y Z (q :: P)))

theorem val_tight1 (Z : PolyExpr3) (p : List ℤ) (a b d : ℝ) :
    (tight1 Z p).val a b d = eval1 p (Z.val a b d) := by
  induction p with
  | nil => simp [tight1, PolyExpr3.val, eval1]
  | cons k p ih =>
    cases p with
    | nil => simp [tight1, PolyExpr3.val, eval1]
    | cons l p => rw [tight1]; simp only [PolyExpr3.val, ih]; rfl

theorem val_tight2 (Y Z : PolyExpr3) (P : List (List ℤ)) (a b d : ℝ) :
    (tight2 Y Z P).val a b d = eval2 P (Y.val a b d) (Z.val a b d) := by
  induction P with
  | nil => simp [tight2, PolyExpr3.val, eval2]
  | cons p P ih =>
    cases P with
    | nil => simp [tight2, eval2, val_tight1]
    | cons q P => rw [tight2]; simp only [PolyExpr3.val, ih, val_tight1]; rfl

theorem val_tight3 (X Y Z : PolyExpr3) (P : List (List (List ℤ))) (a b d : ℝ) :
    (tight3 X Y Z P).val a b d = eval3 P (X.val a b d) (Y.val a b d) (Z.val a b d) := by
  induction P with
  | nil => simp [tight3, PolyExpr3.val, eval3, evalG]
  | cons p P ih =>
    cases P with
    | nil => simp [tight3, eval3, evalG, val_tight2]
    | cons q P => rw [tight3]; simp only [PolyExpr3.val, ih, val_tight2]; rfl

/-! ### The data and the checks -/

/-- Integer tables for a family of eggs. Powers run over `t`, then `X`, then `Y`. -/
structure EggBox where
  /-- Scale of the geometry. -/
  N : ℤ
  /-- Scale of the three bounds. -/
  M : ℤ
  /-- `N` times the position of the first hole, in `X`. -/
  a : List ℤ
  /-- `-N` times the position of the second hole, in `X`. -/
  b : List ℤ
  /-- `N` times the mass share of the first hole, in `Y`. -/
  q : List ℤ
  /-- `N` times the coefficients of the cubic `p`, in `X, Y`. -/
  c0 : List (List ℤ)
  c1 : List (List ℤ)
  c2 : List (List ℤ)
  c3 : List (List ℤ)
  /-- `M` times the bound for `p / √(1 - 2 a p t + a² p²)`. -/
  light : List (List (List ℤ))
  /-- `M` times the bound for `p / √(1 + 2 b p t + b² p²)`. -/
  heavy : List (List (List ℤ))
  /-- `M` times the bound for `√(p² + (1 - t²) p'²) / p³`. -/
  slope : List (List (List ℤ))

namespace EggBox

variable (B : EggBox)

def aE : PolyExpr3 := tight1 y B.a
def bE : PolyExpr3 := tight1 y B.b
def qE : PolyExpr3 := tight1 z B.q

/-- `N p` at the axis coordinate `u`. -/
def polE (u : PolyExpr3) : PolyExpr3 :=
  add (tight2 y z B.c0) (mul u (add (tight2 y z B.c1)
    (mul u (add (tight2 y z B.c2) (mul u (tight2 y z B.c3))))))

/-- `N p'` at `u`. -/
def derE (u : PolyExpr3) : PolyExpr3 :=
  add (tight2 y z B.c1) (mul u (add (mul (c 2) (tight2 y z B.c2))
    (mul (c 3) (mul u (tight2 y z B.c3)))))

/-- `T² D ≥ p²`, scaled, for a hole at `β / N`. -/
def distE (T : List (List (List ℤ))) (β u : PolyExpr3) : PolyExpr3 :=
  add (mul (sq (tight3 u y z T)) (add (c (B.N ^ 4))
    (add (mul (c (-2 * B.N ^ 2)) (mul (mul β (B.polE u)) u)) (sq (mul β (B.polE u))))))
    (mul (c (-(B.M * B.N) ^ 2)) (sq (B.polE u)))

/-- `T² p⁶ ≥ p² + (1 - t²) p'²`, scaled. -/
def slopeE (u : PolyExpr3) : PolyExpr3 :=
  add (mul (sq (tight3 u y z B.slope)) (sq (mul (B.polE u) (sq (B.polE u)))))
    (mul (c (-(B.M * B.N ^ 2) ^ 2)) (add (sq (B.polE u))
      (mul (add (c 1) (mul (c (-1)) (sq u))) (sq (B.derE u)))))

/-- `1 - β p(u)`, scaled, minus a little. -/
def insideE (β u : PolyExpr3) : PolyExpr3 :=
  add (c (B.N ^ 2 - 1)) (mul (c (-1)) (mul β (B.polE u)))

/-- `N M` times the bound for the conformal factor. -/
def factorE : PolyExpr3 :=
  add (c (B.N * B.M)) (add (mul B.qE (tight3 x y z B.light))
    (mul (add (c B.N) (mul (c (-1)) B.qE)) (tight3 x y z B.heavy)))

/-- Bound for the area density, scaled. -/
def densityE : PolyExpr3 := mul (mul (tight3 x y z B.slope) (sq B.factorE)) (sq B.factorE)

/-- `e` is nonnegative for `t ∈ [-1, 1]`, as two checks, for `t = z` and `t = -z`. -/
def Checked (f : PolyExpr3 → PolyExpr3) : Prop :=
  (∃ t, checkCube (f (mul (c 1) x)) t = true) ∧ ∃ t, checkCube (f (mul (c (-1)) x)) t = true

/-- All checks pass. -/
structure Valid : Prop where
  hN : 0 < B.N
  hM : 0 < B.M
  light0 : Checked fun u => tight3 u y z B.light
  heavy0 : Checked fun u => tight3 u y z B.heavy
  slope0 : Checked fun u => tight3 u y z B.slope
  gauge : Checked fun u => add (mul (c 10) (B.polE u)) (c (-B.N))
  lightD : Checked (B.distE B.light B.aE)
  heavyD : Checked (B.distE B.heavy (mul (c (-1)) B.bE))
  slopeD : Checked B.slopeE
  insideA : ∃ t, checkCube (B.insideE B.aE (c 1)) t = true
  insideB : ∃ t, checkCube (B.insideE B.bE (c (-1))) t = true
  mean : ∃ L b n m k d, checkMean B.densityE (16 * (B.M * (B.N * B.M) ^ 4)) L b n m k d = true ∧
    (degs B.densityE).1 + 1 ≤ 2 * k

/-! ### Reading the checks -/

variable {B}

theorem Checked.nonneg {f : PolyExpr3 → PolyExpr3} (h : Checked f) {F : ℝ → ℝ} {X Y : ℝ}
    (hf : ∀ (j : ℤ) (x : ℝ), (f (mul (c j) PolyExpr3.x)).val x X Y = F (j * x))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ F t := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := h
  rcases le_total 0 t with h0 | h0
  · have := nonneg_of_checkCube h1 h0 ht.2 hX0 hX1 hY0 hY1
    rwa [hf, Int.cast_one, one_mul] at this
  · have := nonneg_of_checkCube h2 (X := -t) (by linarith) (by linarith [ht.1]) hX0 hX1 hY0 hY1
    rw [hf] at this
    push_cast at this
    rwa [neg_one_mul, neg_neg] at this

variable (B)

/-- Position of the first hole. -/
noncomputable def aR (X : ℝ) : ℝ := eval1 B.a X / B.N
/-- Minus the position of the second hole. -/
noncomputable def bR (X : ℝ) : ℝ := eval1 B.b X / B.N
/-- Mass share of the first hole. -/
noncomputable def qR (Y : ℝ) : ℝ := eval1 B.q Y / B.N

/-- The cubic `p`. -/
noncomputable def pol (X Y t : ℝ) : ℝ :=
  (eval2 B.c0 X Y + t * (eval2 B.c1 X Y + t * (eval2 B.c2 X Y + t * eval2 B.c3 X Y))) / B.N

/-- Its derivative in `t`. -/
noncomputable def der (X Y t : ℝ) : ℝ :=
  (eval2 B.c1 X Y + t * (2 * eval2 B.c2 X Y + 3 * (t * eval2 B.c3 X Y))) / B.N

theorem hasDerivAt_pol (X Y t : ℝ) : HasDerivAt (B.pol X Y) (B.der X Y t) t := by
  have h1 := ((hasDerivAt_id t).mul_const (eval2 B.c3 X Y)).const_add (eval2 B.c2 X Y)
  have h2 := ((hasDerivAt_id t).mul h1).const_add (eval2 B.c1 X Y)
  have h3 := (((hasDerivAt_id t).mul h2).const_add (eval2 B.c0 X Y)).div_const (B.N : ℝ)
  refine h3.congr_deriv ?_
  rw [der]
  simp only [id, Pi.mul_apply]
  ring

variable {B}

theorem Valid.pos (h : B.Valid) : (0 : ℝ) < B.N ∧ (0 : ℝ) < B.M :=
  ⟨by exact_mod_cast h.hN, by exact_mod_cast h.hM⟩

theorem val_polE (h : B.Valid) (u : PolyExpr3) (x X Y : ℝ) :
    (B.polE u).val x X Y = B.N * B.pol X Y (u.val x X Y) := by
  have := h.pos.1.ne'
  rw [pol, mul_div_cancel₀ _ this]
  simp only [polE, PolyExpr3.val, val_tight2]

theorem val_derE (h : B.Valid) (u : PolyExpr3) (x X Y : ℝ) :
    (B.derE u).val x X Y = B.N * B.der X Y (u.val x X Y) := by
  have := h.pos.1.ne'
  rw [der, mul_div_cancel₀ _ this]
  simp only [derE, PolyExpr3.val, val_tight2]
  push_cast
  ring

/-- One of the three bounds, `T / M`. -/
noncomputable def tab (B : EggBox) (T : List (List (List ℤ))) (X Y t : ℝ) : ℝ :=
  eval3 T t X Y / B.M

section Box

variable {X Y t : ℝ}

theorem Valid.tab_nonneg (h : B.Valid) {T : List (List (List ℤ))}
    (hT : Checked fun u => tight3 u y z T) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ B.tab T X Y t := by
  have h1 := hT.nonneg (F := fun t => eval3 T t X Y)
    (fun j x => by simp only [val_tight3, PolyExpr3.val]) hX0 hX1 hY0 hY1 ht
  exact div_nonneg h1 h.pos.2.le

theorem Valid.pol_pos (h : B.Valid) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < B.pol X Y t := by
  have h1 := h.gauge.nonneg (F := fun t => 10 * (B.N * B.pol X Y t) + -B.N) (fun j x => by
    simp only [PolyExpr3.val, val_polE h]
    push_cast
    ring) hX0 hX1 hY0 hY1 ht
  have hN := h.pos.1
  have h2 : 0 < (B.N : ℝ) * B.pol X Y t := by linarith
  exact (mul_pos_iff_of_pos_left hN).1 h2

/-- From `T² D ≥ p²` to `p / √D ≤ T`, for a hole at `β` on the axis. -/
theorem Valid.potential_le (h : B.Valid) {T : List (List (List ℤ))} {βE : PolyExpr3} {β : ℝ}
    (hβ : ∀ x, βE.val x X Y = B.N * β) (hT : Checked fun u => tight3 u y z T)
    (hD : Checked (B.distE T βE)) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    B.pol X Y t / √(1 - 2 * β * B.pol X Y t * t + (β * B.pol X Y t) ^ 2) ≤ B.tab T X Y t := by
  obtain ⟨hN, hM⟩ := h.pos
  have hp := h.pol_pos hX0 hX1 hY0 hY1 ht
  have hT0 := h.tab_nonneg hT hX0 hX1 hY0 hY1 ht
  have h1 := hD.nonneg (F := fun t => (B.M * B.N ^ 2 : ℝ) ^ 2 * (B.tab T X Y t ^ 2
      * (1 - 2 * β * B.pol X Y t * t + (β * B.pol X Y t) ^ 2) - B.pol X Y t ^ 2))
    (fun j x => by
      have h2 : eval3 T (j * x) X Y = B.M * B.tab T X Y (j * x) := by
        rw [tab, mul_div_cancel₀ _ hM.ne']
      simp only [distE, PolyExpr3.val, val_tight3, val_polE h, hβ, h2]
      push_cast
      ring) hX0 hX1 hY0 hY1 ht
  have h2 := (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  set D := 1 - 2 * β * B.pol X Y t * t + (β * B.pol X Y t) ^ 2
  have h3 : 0 < D := by
    by_contra! h4
    have h5 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (B.tab T X Y t)) h4
    have h6 := pow_pos hp 2
    linarith
  rw [div_le_iff₀ (sqrt_pos.2 h3)]
  refine (sq_le_sq₀ hp.le (by positivity)).1 ?_
  rw [mul_pow, sq_sqrt h3.le]
  linarith

theorem Valid.slope_le (h : B.Valid) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    axialSlope (B.pol X Y) (B.der X Y) t ≤ B.tab B.slope X Y t * B.pol X Y t ^ 3 := by
  obtain ⟨hN, hM⟩ := h.pos
  have hp := h.pol_pos hX0 hX1 hY0 hY1 ht
  have hT0 := h.tab_nonneg h.slope0 hX0 hX1 hY0 hY1 ht
  have h1 := h.slopeD.nonneg (F := fun t => (B.M * B.N ^ 3 : ℝ) ^ 2 *
      ((B.tab B.slope X Y t * B.pol X Y t ^ 3) ^ 2
        - (B.pol X Y t ^ 2 + (1 - t ^ 2) * B.der X Y t ^ 2)))
    (fun j x => by
      have h2 : eval3 B.slope (j * x) X Y = B.M * B.tab B.slope X Y (j * x) := by
        rw [tab, mul_div_cancel₀ _ hM.ne']
      simp only [slopeE, PolyExpr3.val, val_tight3, val_polE h, val_derE h, h2]
      push_cast
      ring) hX0 hX1 hY0 hY1 ht
  have h2 := (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  rw [axialSlope]
  exact sqrt_le_iff.2 ⟨by positivity, by linarith⟩

theorem Valid.inside (h : B.Valid) {βE : PolyExpr3} {β : ℝ} {j : ℤ}
    (hβ : ∀ x, βE.val x X Y = B.N * β) (hc : ∃ t, checkCube (B.insideE βE (c j)) t = true)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) : β * B.pol X Y j < 1 := by
  obtain ⟨_, h1⟩ := hc
  have h2 := nonneg_of_checkCube h1 le_rfl zero_le_one hX0 hX1 hY0 hY1
  have hN := h.pos.1
  simp only [insideE, PolyExpr3.val, val_polE h, hβ] at h2
  push_cast at h2
  by_contra! h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ B.N ^ 2)
  linarith

/-- The mean of the density. -/
theorem Valid.mean_le (h : B.Valid) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    {e : E3} (he : ‖e‖ = 1) : ∃ D : ℝ → ℝ, Continuous D ∧
      (∀ t, D t = B.tab B.slope X Y t * (1 + (B.qR Y * B.tab B.light X Y t
        + (1 - B.qR Y) * B.tab B.heavy X Y t)) ^ 4) ∧
      ∫ ω : sphere (0 : E3) 1, D ⟪e, (ω : E3)⟫ ∂(volume : Measure E3).toSphere ≤ 64 * π := by
  obtain ⟨hN, hM⟩ := h.pos
  obtain ⟨L, b, n, m, k, d, h1, h2⟩ := h.mean
  set R : ℝ := B.M * (B.N * B.M) ^ 4 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨fun t => R⁻¹ * B.densityE.val t X Y, continuous_const.mul
    (continuous_val _ continuous_id continuous_const continuous_const), fun t => ?_, ?_⟩
  · change R⁻¹ * B.densityE.val t X Y = _
    rw [inv_mul_eq_iff_eq_mul₀ hR0.ne', hR]
    simp only [densityE, factorE, qE, PolyExpr3.val, val_tight3, val_tight1, tab, qR]
    push_cast
    field_simp
    ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_val_le h1 h2 he hX0 hX1 hY0 hY1)
      (inv_nonneg.2 hR0.le)).trans_eq ?_
    push_cast
    rw [← hR]
    field_simp
    ring

end Box

/-! ### The area -/

theorem axialSlope_div (p p' : ℝ → ℝ) {S : ℝ} (hS : 0 < S) (t : ℝ) :
    axialSlope (fun t => p t / S) (fun t => p' t / S) t = axialSlope p p' t / S := by
  have h : (p t / S) ^ 2 + (1 - t ^ 2) * (p' t / S) ^ 2
      = (p t ^ 2 + (1 - t ^ 2) * p' t ^ 2) / S ^ 2 := by
    field_simp
  rw [axialSlope, axialSlope, h, sqrt_div' _ (sq_nonneg S), sqrt_sq hS.le]

/-- **Sharp bound for the pairs of holes in the box.** -/
theorem Valid.le (h : B.Valid) {X Y : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y)
    (hY1 : Y ≤ 1) (ha : 0 ≤ B.aR X) (hb : 0 ≤ B.bR X) (hq0 : 0 ≤ B.qR Y) (hq1 : B.qR Y ≤ 1)
    {α : Fin 2 → ℝ} {c : Fin 2 → E3} {A : ℝ} (hA : IsCoareaFloor (brillLindquist α c) c A)
    {i j : Fin 2} (hij : i ≠ j) {S : ℝ} (hS : 0 < S) (hi : α i = S * B.qR Y)
    (hj : α j = S * (1 - B.qR Y)) (hd : dist (c i) (c j) = S * (B.aR X + B.bR X)) :
    A ≤ 64 * π * S ^ 2 := by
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
  obtain ⟨hN, hM⟩ := h.pos
  obtain ⟨e, he, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ c i - c j = dist (c i) (c j) • e := by
    rcases eq_or_ne (c i) (c j) with h | h
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    · have h1 : ‖c i - c j‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
      refine ⟨‖c i - c j‖⁻¹ • (c i - c j), ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h1, one_smul]
  have haE : ∀ x, B.aE.val x X Y = B.N * B.aR X := fun x => by
    rw [aE, val_tight1, aR, mul_div_cancel₀ _ hN.ne']
    rfl
  have hbE : ∀ x, B.bE.val x X Y = B.N * B.bR X := fun x => by
    rw [bE, val_tight1, bR, mul_div_cancel₀ _ hN.ne']
    rfl
  have hbE' : ∀ x, (mul (PolyExpr3.c (-1)) B.bE).val x X Y = B.N * -B.bR X := fun x => by
    simp only [PolyExpr3.val, hbE]
    push_cast
    ring
  have hina := h.inside haE h.insideA hX0 hX1 hY0 hY1
  have hinb := h.inside hbE h.insideB hX0 hX1 hY0 hY1
  push_cast at hina hinb
  set a := B.aR X
  set b := B.bR X
  set q := B.qR Y
  set m := c j + (S * b) • e with hm
  obtain ⟨β, hβi, hβj⟩ : ∃ β : Fin 2 → ℝ, β i = S * a ∧ β j = -(S * b) :=
    ⟨Function.update (fun _ => -(S * b)) i (S * a), Function.update_self ..,
      Function.update_of_ne hij.symm ..⟩
  have hc : ∀ k, c k = m + β k • e := by
    refine hall _ ?_ ?_
    · have h1 : S * (a + b) = S * b + S * a := by ring
      rw [hβi, hm, add_assoc, ← add_smul, ← h1, ← hd, ← hce]
      abel
    · rw [hβj, hm, neg_smul]
      abel
  have hin : ∀ k, axialGauge e (fun t => B.pol X Y t / S) (β k • e) < 1 := by
    refine hall _ ?_ ?_
    · rw [hβi, (axialGauge_axis he (mul_nonneg hS.le ha)).1]
      refine lt_of_eq_of_lt ?_ hina
      field_simp
    · rw [hβj, (axialGauge_axis he (mul_nonneg hS.le hb)).2]
      refine lt_of_eq_of_lt ?_ hinb
      field_simp
  have hder : Continuous fun t => B.der X Y t / S := by
    unfold der
    fun_prop
  refine (hA.le_axial_star he (fun t => (B.hasDerivAt_pol X Y t).div_const S) hder
    (fun t ht => div_pos (h.pol_pos hX0 hX1 hY0 hY1 ht) hS) hc hin).trans ?_
  obtain ⟨D, hDc, hDv, hDi⟩ := h.mean_le hX0 hX1 hY0 hY1 he
  have hcos : ∀ ω : sphere (0 : E3) 1, ⟪e, (ω : E3)⟫ ∈ Icc (-1 : ℝ) 1 := fun ω => by
    have := cos_mem he (ω : E3)
    rwa [norm_eq_of_mem_sphere ω, div_one] at this
  have hfac : ∀ t : ℝ, 1 + ∑ k, α k * (B.pol X Y t / S)
      / √(1 - 2 * β k * (B.pol X Y t / S) * t + (β k * (B.pol X Y t / S)) ^ 2)
      = 1 + (q * (B.pol X Y t / √(1 - 2 * a * B.pol X Y t * t + (a * B.pol X Y t) ^ 2))
        + (1 - q) * (B.pol X Y t
          / √(1 - 2 * -b * B.pol X Y t * t + (-b * B.pol X Y t) ^ 2))) := fun t => by
    have h1 : ∀ r s : ℝ, 1 - 2 * (S * r) * (s / S) * t + (S * r * (s / S)) ^ 2
        = 1 - 2 * r * s * t + (r * s) ^ 2 := fun r s => by field_simp
    have h2 : ∀ r s : ℝ, S * r * (s / S) = r * s := fun r s => by field_simp
    rw [hsum, hβi, hβj, hi, hj, ← mul_neg, h1, h1, h2, h2, mul_div_assoc, mul_div_assoc]
  have hup : Integrable (fun ω : sphere (0 : E3) 1 => S ^ 2 * D ⟪e, (ω : E3)⟫)
      (volume : Measure E3).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have hψ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ 1 + (q * (B.pol X Y t
      / √(1 - 2 * a * B.pol X Y t * t + (a * B.pol X Y t) ^ 2))
        + (1 - q) * (B.pol X Y t
          / √(1 - 2 * -b * B.pol X Y t * t + (-b * B.pol X Y t) ^ 2))) := fun t ht => by
    have h1 := (h.pol_pos hX0 hX1 hY0 hY1 ht).le
    have h2 : 0 ≤ 1 - q := by linarith
    positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) hup
    (Eventually.of_forall fun ω => ?_)).trans ?_
  · have h1 := h.pol_pos hX0 hX1 hY0 hY1 (hcos ω)
    have h2 := hψ _ (hcos ω)
    simp only [Pi.zero_apply, hfac, axialSlope]
    positivity
  · have ht := hcos ω
    simp only [hfac, axialSlope_div _ _ hS]
    set t := ⟪e, (ω : E3)⟫
    have hp := h.pol_pos hX0 hX1 hY0 hY1 ht
    have h1 := h.potential_le haE h.light0 h.lightD hX0 hX1 hY0 hY1 ht
    have h2 := h.potential_le hbE' h.heavy0 h.heavyD hX0 hX1 hY0 hY1 ht
    have h3 := h.slope_le hX0 hX1 hY0 hY1 ht
    have h4 : axialSlope (B.pol X Y) (B.der X Y) t / S / (B.pol X Y t / S) ^ 3
        ≤ S ^ 2 * B.tab B.slope X Y t := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ hS]
      refine h3.trans_eq ?_
      field_simp
    have h5 := h.tab_nonneg h.slope0 hX0 hX1 hY0 hY1 ht
    rw [hDv, ← mul_assoc]
    refine mul_le_mul h4 (pow_le_pow_left₀ (hψ t ht) ?_ 4) (pow_nonneg (hψ t ht) 4)
      (by positivity)
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h1 hq0)
      (mul_le_mul_of_nonneg_left h2 (by linarith)))
  · rw [integral_const_mul, mul_comm (64 * π)]
    exact mul_le_mul_of_nonneg_left hDi (sq_nonneg S)

end EggBox

end Penrose

end
