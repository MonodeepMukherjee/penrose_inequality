/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyMean
public import PenroseInequality.TwoUnequal
public import PenroseInequality.RadialSurface

/-!
# A certificate format for two holes inside a radial surface

Units `α₀ + α₁ = 1`, with the centre of mass at the origin. Hole `0` has share `q` of the mass
and sits at `(1 - q) d` on an axis, hole `1` sits at `-q d`. The enclosing surface is
`R(d, t) ω`, where `t` is the axis coordinate of the unit vector `ω`.

A `Cell` holds integer polynomials in `d`, `q`, `t`:

* `R`, the radius;
* `F`, an upper bound for the area element `R √(R² + (1 - t²) R'²)`;
* `P`, `Q`, upper bounds for the inverse distances to the two holes.

`distCheck`, `elemCheck`, `rimCheck` and `meanCheck` verify these bounds, that the holes are
inside, and that the mean of `F (1 + q P + (1 - q) Q)⁴` over the sphere is at most `16`. The
ranges of `d`, `q`, `t` are cut into boxes by a tree. Nothing here depends on how the data was
found.
-/

@[expose] public section

namespace Penrose.SurfaceCell

open Real PolyCheck PolyCheck.PolyExpr3 Unequal

/-- `k d ^ a q ^ b` -/
abbrev Mono := ℤ × ℕ × ℕ

/-- The coefficients of `1`, `t`, `t ^ 2`, …, each a list of terms in `d` and `q`. Grouping by
powers of `t` keeps the integers in the kernel small. -/
abbrev Poly := List (List Mono)

noncomputable def rowVal (d q : ℝ) : List Mono → ℝ
  | [] => 0
  | (k, a, b) :: l => k * (d ^ a * q ^ b) + rowVal d q l

noncomputable def polyFrom (d q t : ℝ) : ℕ → Poly → ℝ
  | _, [] => 0
  | e, r :: l => rowVal d q r * t ^ e + polyFrom d q t (e + 1) l

noncomputable def polyVal (d q t : ℝ) (l : Poly) : ℝ := polyFrom d q t 0 l

def fitsRow (A B : ℕ) : List Mono → Bool
  | [] => true
  | (_, a, b) :: l => Nat.ble a A && Nat.ble b B && fitsRow A B l

def fitsFrom (A B C : ℕ) : ℕ → Poly → Bool
  | _, [] => true
  | e, r :: l => Nat.ble e C && fitsRow A B r && fitsFrom A B C (e + 1) l

/-- Degrees at most `A`, `B`, `C`. -/
def fits (A B C : ℕ) (l : Poly) : Bool := fitsFrom A B C 0 l

def rowE (A B : ℕ) (dn dd qn qd : PolyExpr3) : List Mono → PolyExpr3
  | [] => c 0
  | (k, a, b) :: l => add (mul (c k) (mul (mul (pow dn a) (pow dd (A - a)))
      (mul (pow qn b) (pow qd (B - b))))) (rowE A B dn dd qn qd l)

def boxFrom (A B C : ℕ) (dn dd qn qd tn td : PolyExpr3) : ℕ → Poly → PolyExpr3
  | _, [] => c 0
  | e, r :: l => add (mul (rowE A B dn dd qn qd r) (mul (pow tn e) (pow td (C - e))))
      (boxFrom A B C dn dd qn qd tn td (e + 1) l)

/-- The polynomial at `d = dn / dd`, `q = qn / qd`, `t = tn / td`, without denominators. -/
def boxE (A B C : ℕ) (dn dd qn qd tn td : PolyExpr3) (l : Poly) : PolyExpr3 :=
  boxFrom A B C dn dd qn qd tn td 0 l

def scaleRow (e : ℕ) : List Mono → List Mono
  | [] => []
  | (k, a, b) :: l => (k * e, a, b) :: scaleRow e l

def derivFrom : ℕ → Poly → Poly
  | _, [] => []
  | e, r :: l => scaleRow e r :: derivFrom (e + 1) l

/-- The derivative in `t`. -/
def derivT (l : Poly) : Poly := derivFrom 1 l.tail

theorem rowVal_scale (d q : ℝ) (e : ℕ) (r : List Mono) :
    rowVal d q (scaleRow e r) = e * rowVal d q r := by
  induction r with
  | nil => simp [scaleRow, rowVal]
  | cons m r ih =>
    obtain ⟨k, a, b⟩ := m
    rw [scaleRow, rowVal, rowVal, ih]
    push_cast
    ring

theorem hasDerivAt_polyFrom (d q : ℝ) (e : ℕ) (l : Poly) (t : ℝ) :
    HasDerivAt (fun t : ℝ => polyFrom d q t (e + 1) l)
      (polyFrom d q t e (derivFrom (e + 1) l)) t := by
  induction l generalizing e with
  | nil => exact hasDerivAt_const _ _
  | cons r l ih =>
    have h := ((hasDerivAt_pow (e + 1) t).const_mul (rowVal d q r)).add (ih (e + 1))
    refine h.congr_deriv ?_
    rw [derivFrom, polyFrom, rowVal_scale, Nat.add_sub_cancel]
    push_cast
    ring

theorem hasDerivAt_polyVal (d q : ℝ) (l : Poly) (t : ℝ) :
    HasDerivAt (fun t : ℝ => polyVal d q t l) (polyVal d q t (derivT l)) t := by
  cases l with
  | nil => exact hasDerivAt_const _ _
  | cons r l =>
    have h := ((hasDerivAt_pow 0 t).const_mul (rowVal d q r)).add (hasDerivAt_polyFrom d q 0 l t)
    refine h.congr_deriv ?_
    rw [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    rfl

theorem continuous_polyVal {T : Type*} [TopologicalSpace T] (d q : ℝ) (l : Poly) {g : T → ℝ}
    (hg : Continuous g) : Continuous fun ω => polyVal d q (g ω) l := by
  have h : Continuous fun t : ℝ => polyVal d q t l :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_polyVal d q l t).continuousAt
  exact h.comp hg

theorem rowVal_q {r : List Mono} {A : ℕ} (h : fitsRow A 0 r = true) (d q q' : ℝ) :
    rowVal d q r = rowVal d q' r := by
  induction r with
  | nil => rfl
  | cons m r ih =>
    obtain ⟨k, a, b⟩ := m
    simp only [fitsRow, Bool.and_eq_true, Nat.ble_eq] at h
    obtain rfl : b = 0 := by omega
    rw [rowVal, rowVal, ih h.2, pow_zero, pow_zero]

theorem polyVal_q {l : Poly} {A C : ℕ} (h : fits A 0 C l = true) (d q q' t : ℝ) :
    polyVal d q t l = polyVal d q' t l := by
  have key : ∀ (l : Poly) (e : ℕ), fitsFrom A 0 C e l = true →
      polyFrom d q t e l = polyFrom d q' t e l := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons r l ih =>
      intro e h
      simp only [fitsFrom, Bool.and_eq_true] at h
      rw [polyFrom, polyFrom, rowVal_q h.1.2 d q q', ih _ h.2]
  exact key l 0 h

theorem val_rowE {A B : ℕ} {dn dd qn qd : PolyExpr3} {W X Y d q : ℝ}
    (hd : dn.val W X Y = d * dd.val W X Y) (hq : qn.val W X Y = q * qd.val W X Y)
    {r : List Mono} (h : fitsRow A B r = true) : (rowE A B dn dd qn qd r).val W X Y
      = rowVal d q r * (dd.val W X Y ^ A * qd.val W X Y ^ B) := by
  induction r with
  | nil => simp [rowE, rowVal, PolyExpr3.val]
  | cons m r ih =>
    obtain ⟨k, a, b⟩ := m
    simp only [fitsRow, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h4⟩ := h
    obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨B', rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [rowE, rowVal]
    simp only [PolyExpr3.val, val_pow, ih h4, hd, hq, Nat.add_sub_cancel_left]
    ring

theorem val_boxE {A B C : ℕ} {dn dd qn qd tn td : PolyExpr3} {W X Y d q t : ℝ}
    (hd : dn.val W X Y = d * dd.val W X Y) (hq : qn.val W X Y = q * qd.val W X Y)
    (ht : tn.val W X Y = t * td.val W X Y) {l : Poly} (h : fits A B C l = true) :
    (boxE A B C dn dd qn qd tn td l).val W X Y
      = polyVal d q t l * (dd.val W X Y ^ A * qd.val W X Y ^ B * td.val W X Y ^ C) := by
  rw [fits] at h
  rw [boxE, polyVal]
  generalize 0 = e at h ⊢
  induction l generalizing e with
  | nil => simp [boxFrom, polyFrom, PolyExpr3.val]
  | cons r l ih =>
    simp only [fitsFrom, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨C', rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [boxFrom, polyFrom]
    simp only [PolyExpr3.val, val_pow, ih _ h3, val_rowE hd hq h2, ht, Nat.add_sub_cancel_left]
    ring

/-! ### Boxes -/

/-- `d₀ ≤ 1000 d < d₁`, `q₀ ≤ u q < q₁`, `t₀ ≤ 16000 t < t₁`; `u` is given separately. -/
structure Box where
  d₀ : ℤ
  d₁ : ℤ
  q₀ : ℤ
  q₁ : ℤ
  t₀ : ℤ
  t₁ : ℤ

def Box.Mem (B : Box) (u : ℤ) (d q t : ℝ) : Prop :=
  ((B.d₀ : ℝ) ≤ (1000 : ℤ) * d ∧ ((1000 : ℤ) : ℝ) * d < B.d₁) ∧
    ((B.q₀ : ℝ) ≤ u * q ∧ (u : ℝ) * q < B.q₁) ∧
    ((B.t₀ : ℝ) ≤ (16000 : ℤ) * t ∧ ((16000 : ℤ) : ℝ) * t < B.t₁)

/-- A way to cut a box into pieces. -/
inductive Cut where
  | leaf : Cut
  | d : ℤ → Cut → Cut → Cut
  | q : ℤ → Cut → Cut → Cut
  | t : ℤ → Cut → Cut → Cut

/-- The check `f` on every piece. -/
def Cut.check (f : Box → Bool) : Cut → Box → Bool
  | .leaf, B => f B
  | .d m l r, B => l.check f { B with d₁ := m } && r.check f { B with d₀ := m }
  | .q m l r, B => l.check f { B with q₁ := m } && r.check f { B with q₀ := m }
  | .t m l r, B => l.check f { B with t₁ := m } && r.check f { B with t₀ := m }

theorem and_true_of {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb, Bool.and_self]

theorem Cut.sound {f : Box → Bool} {u : ℤ} {d q t : ℝ} {p : Prop}
    (hf : ∀ B : Box, f B = true → B.Mem u d q t → p) (T : Cut) (B : Box)
    (h : T.check f B = true) (hB : B.Mem u d q t) : p := by
  induction T generalizing B with
  | leaf => exact hf B h hB
  | d m l r hl hr =>
    simp only [Cut.check, Bool.and_eq_true] at h
    rcases lt_or_ge (((1000 : ℤ) : ℝ) * d) m with h1 | h1
    · exact hl _ h.1 ⟨⟨hB.1.1, h1⟩, hB.2⟩
    · exact hr _ h.2 ⟨⟨h1, hB.1.2⟩, hB.2⟩
  | q m l r hl hr =>
    simp only [Cut.check, Bool.and_eq_true] at h
    rcases lt_or_ge ((u : ℝ) * q) m with h1 | h1
    · exact hl _ h.1 ⟨hB.1, ⟨hB.2.1.1, h1⟩, hB.2.2⟩
    · exact hr _ h.2 ⟨hB.1, ⟨h1, hB.2.1.2⟩, hB.2.2⟩
  | t m l r hl hr =>
    simp only [Cut.check, Bool.and_eq_true] at h
    rcases lt_or_ge (((16000 : ℤ) : ℝ) * t) m with h1 | h1
    · exact hl _ h.1 ⟨hB.1, hB.2.1, hB.2.2.1, h1⟩
    · exact hr _ h.2 ⟨hB.1, hB.2.1, h1, hB.2.2.2⟩

/-- Coordinates of a point of a box. -/
theorem Box.Mem.param {B : Box} {u : ℤ} {d q t : ℝ} (hu : 0 < u) (h : B.Mem u d q t) :
    ∃ W X Y : ℝ, 0 ≤ W ∧ 0 ≤ X ∧ 0 ≤ Y ∧
      (0 < (den 1000 x).val W X Y ∧
        (num B.d₀ B.d₁ x).val W X Y = d * (den 1000 x).val W X Y) ∧
      (0 < (den u y).val W X Y ∧ (num B.q₀ B.q₁ y).val W X Y = q * (den u y).val W X Y) ∧
      (0 < (den 16000 w).val W X Y ∧
        (num B.t₀ B.t₁ w).val W X Y = t * (den 16000 w).val W X Y) := by
  obtain ⟨X, hX, hX1, hX2⟩ := exists_param (by norm_num) h.1.1 h.1.2
  obtain ⟨Y, hY, hY1, hY2⟩ := exists_param hu h.2.1.1 h.2.1.2
  obtain ⟨W, hW, hW1, hW2⟩ := exists_param (by norm_num) h.2.2.1 h.2.2.2
  refine ⟨W, X, Y, hW, hX, hY, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [val_num, val_den, PolyExpr3.val] <;> assumption

/-! ### The data -/

/-- Polynomials in `d`, `q`, `t` with common denominators, and their degrees: `R` has degree at
most `rd + 1` in `d` and in `t`, `F` exceeds twice that by `fd` and `ft`, and `P`, `Q` have
degrees at most `n`, `m`, `n`. -/
structure Cell where
  R : Poly
  F : Poly
  P : Poly
  Q : Poly
  sR : ℤ
  sF : ℤ
  sP : ℤ
  rd : ℕ
  fd : ℕ
  ft : ℕ
  n : ℕ
  m : ℕ
  /-- Mass shares run through `[q₀ / u, q₁ / u)`. -/
  u : ℤ
  q₀ : ℤ
  q₁ : ℤ

namespace Cell

variable (C : Cell)

noncomputable def radius (d t : ℝ) : ℝ := polyVal d 0 t C.R / C.sR
noncomputable def radius' (d t : ℝ) : ℝ := polyVal d 0 t (derivT C.R) / C.sR
noncomputable def area (d t : ℝ) : ℝ := polyVal d 0 t C.F / C.sF
noncomputable def invP (d q t : ℝ) : ℝ := polyVal d q t C.P / C.sP
noncomputable def invQ (d q t : ℝ) : ℝ := polyVal d q t C.Q / C.sP

/-- Degrees and signs of the data. -/
def shape : Bool :=
  fits (C.rd + 1) 0 (C.rd + 1) C.R && fits (C.rd + 1) 0 C.rd (derivT C.R) &&
  fits (2 * (C.rd + 1) + C.fd) 0 (2 * (C.rd + 1) + C.ft) C.F &&
  fits C.n C.m C.n C.P && fits C.n C.m C.n C.Q &&
  decide (0 < C.sR) && decide (0 < C.sF) && decide (0 < C.sP) && decide (0 < C.u)

/-! ### The inverse distance to the hole at `(a + b q) d` -/

def distCert (l : Poly) (a b : ℤ) (dn dd qn qd tn td : PolyExpr3) : PolyExpr3 :=
  let r := mul (boxE (C.rd + 1) 0 (C.rd + 1) dn dd qn qd tn td C.R) qd
  let z := mul (mul (c C.sR) (mul (add (mul (c a) qd) (mul (c b) qn)) dn))
    (mul (pow dd C.rd) (pow td C.rd))
  add (mul (pow (boxE C.n C.m C.n dn dd qn qd tn td l) 2)
      (add (mul r r) (add (mul (c (-2)) (mul (mul r z) tn)) (pow (mul z td) 2))))
    (mul (c (-1)) (pow (mul (mul (c C.sP) (mul (mul (pow dd C.n) (pow qd C.m)) (pow td C.n)))
      (mul (c C.sR) (mul (mul (pow dd (C.rd + 1)) qd) (pow td (C.rd + 1))))) 2))

/-- Degree of `distCert` in `d` and in `t`. -/
def deg : ℕ := 2 * (C.n + (C.rd + 1))

def distBox (b : ℕ) (l : Poly) (z₀ z₁ : ℤ) (B : Box) : Bool :=
  packed b (2 * C.m + 3) (C.deg + 1) (C.deg + 1) (boxE C.n C.m C.n (num B.d₀ B.d₁ x)
    (den 1000 x) (num B.q₀ B.q₁ y) (den C.u y) (num B.t₀ B.t₁ w) (den 16000 w) l) &&
  packed b (2 * C.m + 3) (C.deg + 1) (C.deg + 1) (C.distCert l z₀ z₁ (num B.d₀ B.d₁ x)
    (den 1000 x) (num B.q₀ B.q₁ y) (den C.u y) (num B.t₀ B.t₁ w) (den 16000 w))

/-- The whole range `0 ≤ d < 1.22`, `-1 ≤ t ≤ 1`. -/
def whole : Box := ⟨0, 1220, C.q₀, C.q₁, -16000, 16001⟩

/-! ### The area element -/

def elemCert (dn dd tn td : PolyExpr3) : PolyExpr3 :=
  let r := boxE (C.rd + 1) 0 (C.rd + 1) dn dd (c 0) (c 1) tn td C.R
  let r' := boxE (C.rd + 1) 0 C.rd dn dd (c 0) (c 1) tn td (derivT C.R)
  let f := boxE (2 * (C.rd + 1) + C.fd) 0 (2 * (C.rd + 1) + C.ft) dn dd (c 0) (c 1) tn td C.F
  add (mul (pow (c C.sR) 4) (pow f 2)) (mul (c (-1)) (mul (pow (mul (c C.sF)
      (mul (pow dd C.fd) (pow td C.ft))) 2)
    (mul (pow r 2) (add (pow r 2) (mul (add (pow td 2) (mul (c (-1)) (pow tn 2))) (pow r' 2))))))

def elemBox (b : ℕ) (B : Box) : Bool :=
  packed b 1 (4 * (C.rd + 1) + 2 * C.fd + 1) (4 * (C.rd + 1) + 2 * C.ft + 1)
    (add (boxE (C.rd + 1) 0 (C.rd + 1) (num B.d₀ B.d₁ x) (den 1000 x) (c 0) (c 1)
      (num B.t₀ B.t₁ w) (den 16000 w) C.R) (c (-1))) &&
  packed b 1 (4 * (C.rd + 1) + 2 * C.fd + 1) (4 * (C.rd + 1) + 2 * C.ft + 1)
    (boxE (2 * (C.rd + 1) + C.fd) 0 (2 * (C.rd + 1) + C.ft) (num B.d₀ B.d₁ x)
      (den 1000 x) (c 0) (c 1) (num B.t₀ B.t₁ w) (den 16000 w) C.F) &&
  packed b 1 (4 * (C.rd + 1) + 2 * C.fd + 1) (4 * (C.rd + 1) + 2 * C.ft + 1)
    (C.elemCert (num B.d₀ B.d₁ x) (den 1000 x) (num B.t₀ B.t₁ w) (den 16000 w))

/-! ### The holes are inside -/

/-- `R(d, t) - (a + b q) d > 0` at `t = s`. -/
def rimCert (s a b : ℤ) : PolyExpr3 :=
  let dn := num 0 1220 x
  let dd := den 1000 x
  let qn := num C.q₀ C.q₁ y
  let qd := den C.u y
  add (add (mul (boxE (C.rd + 1) 0 (C.rd + 1) dn dd (c 0) (c 1) (c s) (c 1) C.R) qd)
    (mul (c (-C.sR)) (mul (mul (add (mul (c a) qd) (mul (c b) qn)) dn) (pow dd C.rd)))) (c (-1))

def rimCheck (b : ℕ) : Bool :=
  packed b 2 (C.rd + 2) 1 (C.rimCert 1 1 (-1)) && packed b 2 (C.rd + 2) 1 (C.rimCert (-1) 0 1)

/-! ### The mean over the sphere -/

def meanCert : PolyExpr3 :=
  let dn := num 0 1220 x
  let dd := den 1000 x
  let qn := num C.q₀ C.q₁ y
  let qd := den C.u y
  let p := boxE C.n C.m C.n dn dd qn qd w (c 1) C.P
  let p' := boxE C.n C.m C.n dn dd qn qd w (c 1) C.Q
  let f := boxE (2 * (C.rd + 1) + C.fd) 0 (2 * (C.rd + 1) + C.ft) dn dd (c 0) (c 1) w (c 1) C.F
  let g := add (mul (c C.sP) (mul (pow dd C.n) (pow qd (C.m + 1))))
    (add (mul qn p) (mul (add qd (mul (c (-1)) qn)) p'))
  add (mul (mul (c (16 * C.sF)) (pow (c C.sP) 4))
      (mul (pow dd (4 * C.n + (2 * (C.rd + 1) + C.fd))) (pow qd (4 * (C.m + 1)))))
    (mul (c (-1)) (mul f (pow g 4)))

def meanCheck (b L : ℕ) : Bool := 
  meanPacked b (4 * (C.m + 1) + 1) (4 * C.n + 2 * (C.rd + 1) + C.fd + 1)
    (4 * C.n + 2 * (C.rd + 1) + C.ft + 1) L C.meanCert

/-! ### Soundness -/

section sound

variable {C : Cell}

theorem shape_spec (h : C.shape = true) :
    (fits (C.rd + 1) 0 (C.rd + 1) C.R = true ∧ fits (C.rd + 1) 0 C.rd (derivT C.R) = true ∧
      fits (2 * (C.rd + 1) + C.fd) 0 (2 * (C.rd + 1) + C.ft) C.F = true ∧
      fits C.n C.m C.n C.P = true ∧ fits C.n C.m C.n C.Q = true) ∧
      (0 : ℝ) < C.sR ∧ (0 : ℝ) < C.sF ∧ (0 : ℝ) < C.sP ∧ 0 < C.u := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5⟩, by exact_mod_cast h6, by exact_mod_cast h7, by exact_mod_cast h8,
    h9⟩

theorem distBox_sound (hC : C.shape = true) {b : ℕ} {l : Poly}
    (hl : fits C.n C.m C.n l = true) {z₀ z₁ : ℤ} {B : Box} (h : C.distBox b l z₀ z₁ B = true)
    {d q t : ℝ} (hB : B.Mem C.u d q t) :
    0 ≤ polyVal d q t l / C.sP ∧ 1 ≤ (polyVal d q t l / C.sP) ^ 2 *
      (C.radius d t ^ 2 - 2 * C.radius d t * ((z₀ + z₁ * q) * d) * t
        + ((z₀ + z₁ * q) * d) ^ 2) := by
  obtain ⟨⟨hR, -⟩, hsR, -, hsP, hu⟩ := shape_spec hC
  obtain ⟨W, X, Y, hW, hX, hY, ⟨hD, hd⟩, ⟨hU, hq⟩, ⟨hT, ht⟩⟩ := hB.param hu
  simp only [distBox, Bool.and_eq_true] at h
  have h1 := nonneg_of_packed h.1 hW hX hY
  have h2 := nonneg_of_packed h.2 hW hX hY
  rw [val_boxE hd hq ht hl] at h1
  simp only [distCert, PolyExpr3.val, val_pow, val_boxE hd hq ht hl, val_boxE hd hq ht hR, hd, hq,
    ht] at h2
  set D := (den 1000 x).val W X Y
  set U := (den C.u y).val W X Y
  set T := (den 16000 w).val W X Y
  rw [polyVal_q hR d q 0 t] at h2
  set r := polyVal d 0 t C.R with hr
  set p := polyVal d q t l
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left h1 (by positivity)
  refine ⟨by positivity, ?_⟩
  have hk : 0 < (D ^ C.n * U ^ C.m * T ^ C.n * (D ^ (C.rd + 1) * U * T ^ (C.rd + 1))) ^ 2 := by
    positivity
  have h3 : 0 ≤ p ^ 2 * (r ^ 2 - 2 * r * (C.sR * ((z₀ + z₁ * q) * d)) * t
      + (C.sR * ((z₀ + z₁ * q) * d)) ^ 2) - (C.sP * C.sR) ^ 2 := by
    refine nonneg_of_mul_nonneg_left (h2.trans_eq ?_) hk
    push_cast
    ring
  have h4 : (p / C.sP) ^ 2 * (C.radius d t ^ 2 - 2 * C.radius d t * ((z₀ + z₁ * q) * d) * t
      + ((z₀ + z₁ * q) * d) ^ 2) = p ^ 2 * (r ^ 2 - 2 * r * (C.sR * ((z₀ + z₁ * q) * d)) * t
      + (C.sR * ((z₀ + z₁ * q) * d)) ^ 2) / (C.sP * C.sR) ^ 2 := by
    rw [radius, ← hr]
    field_simp
  rw [h4, one_le_div (by positivity)]
  linarith

theorem elemBox_sound (hC : C.shape = true) {b : ℕ} {B : Box} (h : C.elemBox b B = true)
    {d q t : ℝ} (hB : B.Mem C.u d q t) (ht1 : t ^ 2 ≤ 1) :
    0 < C.radius d t ∧ Radial.element (C.radius d) (C.radius' d) t ≤ C.area d t := by
  obtain ⟨⟨hR, hR', hF, -⟩, hsR, hsF, -, hu⟩ := shape_spec hC
  obtain ⟨W, X, Y, hW, hX, hY, ⟨hD, hd⟩, -, ⟨hT, ht⟩⟩ := hB.param hu
  simp only [elemBox, Bool.and_eq_true] at h
  have hq : (c 0 : PolyExpr3).val W X Y = 0 * (c 1 : PolyExpr3).val W X Y := by
    simp [PolyExpr3.val]
  have h1 := nonneg_of_packed h.1.1 hW hX hY
  have h2 := nonneg_of_packed h.1.2 hW hX hY
  have h3 := nonneg_of_packed h.2 hW hX hY
  simp only [PolyExpr3.val] at h1
  rw [val_boxE hd hq ht hR] at h1
  rw [val_boxE hd hq ht hF] at h2
  simp only [elemCert, PolyExpr3.val, val_pow, val_boxE hd hq ht hR, val_boxE hd hq ht hR',
    val_boxE hd hq ht hF, ht] at h3
  simp only [PolyExpr3.val] at h1 h2
  set D := (den 1000 x).val W X Y
  set T := (den 16000 w).val W X Y
  set r := polyVal d 0 t C.R with hr
  set r' := polyVal d 0 t (derivT C.R) with hr'
  set f := polyVal d 0 t C.F with hf
  push_cast at h1 h2 h3
  have hr0 : 0 < r := by
    refine pos_of_mul_pos_left (b := D ^ (C.rd + 1) * 1 ^ 0 * T ^ (C.rd + 1)) (by linarith) ?_
    positivity
  have hf0 : 0 ≤ f := nonneg_of_mul_nonneg_left h2 (by positivity)
  have hRp : 0 < C.radius d t := div_pos hr0 hsR
  refine ⟨hRp, ?_⟩
  have hk : 0 < (D ^ (2 * (C.rd + 1) + C.fd) * T ^ (2 * (C.rd + 1) + C.ft)) ^ 2 := by positivity
  have h4 : 0 ≤ (C.sR : ℝ) ^ 4 * f ^ 2 - C.sF ^ 2 * (r ^ 2 * (r ^ 2 + (1 - t ^ 2) * r' ^ 2)) := by
    refine nonneg_of_mul_nonneg_left (h3.trans_eq ?_) hk
    ring
  have h5 : 0 ≤ C.radius d t ^ 2 + (1 - t ^ 2) * C.radius' d t ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hA : 0 ≤ C.area d t := div_nonneg hf0 hsF.le
  refine le_of_sq_le_sq ?_ hA
  rw [Radial.element, mul_pow, sq_sqrt h5, radius, radius', area, ← hr, ← hr', ← hf]
  have h6 : (r / C.sR) ^ 2 * ((r / C.sR) ^ 2 + (1 - t ^ 2) * (r' / C.sR) ^ 2)
      = (r ^ 2 * (r ^ 2 + (1 - t ^ 2) * r' ^ 2)) / C.sR ^ 4 := by
    field_simp
  rw [h6, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rimCert_sound (hC : C.shape = true) {b : ℕ} {s z₀ z₁ : ℤ}
    (h : packed b 2 (C.rd + 2) 1 (C.rimCert s z₀ z₁) = true) {d q : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 61 / 50) (hq0 : (C.q₀ : ℝ) ≤ C.u * q) (hq1 : (C.u : ℝ) * q < C.q₁) :
    (z₀ + z₁ * q) * d < C.radius d s := by
  obtain ⟨⟨hR, -⟩, hsR, -, -, hu⟩ := shape_spec hC
  have hB : (⟨0, 1220, C.q₀, C.q₁, 0, 16000⟩ : Box).Mem C.u d q 0 := by
    refine ⟨⟨?_, ?_⟩, ⟨hq0, hq1⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨W, X, Y, hW, hX, hY, ⟨hD, hd⟩, ⟨hU, hq⟩, -⟩ := hB.param hu
  have h1 := nonneg_of_packed h hW hX hY
  have hq' : (c 0 : PolyExpr3).val W X Y = 0 * (c 1 : PolyExpr3).val W X Y := by
    simp [PolyExpr3.val]
  have ht' : (c s : PolyExpr3).val W X Y = (s : ℝ) * (c 1 : PolyExpr3).val W X Y := by
    simp [PolyExpr3.val]
  simp only [rimCert, PolyExpr3.val, val_pow] at h1
  rw [val_boxE hd hq' ht' hR, hd, hq] at h1
  simp only [PolyExpr3.val] at h1
  set D := (den 1000 x).val W X Y
  set U := (den C.u y).val W X Y
  set r := polyVal d 0 s C.R with hr
  push_cast at h1
  have h2 : 0 < (r - C.sR * ((z₀ + z₁ * q) * d)) * (D ^ (C.rd + 1) * U) := by
    refine lt_of_lt_of_le one_pos (sub_nonneg.1 (h1.trans_eq ?_))
    ring
  have h3 := pos_of_mul_pos_left h2 (by positivity)
  rw [radius, ← hr, lt_div_iff₀ hsR]
  linarith

open MeasureTheory Metric in
open scoped RealInnerProductSpace in
theorem meanCheck_sound (hC : C.shape = true) {b L : ℕ} (h : C.meanCheck b L = true) {e : E3}
    (he : ‖e‖ = 1) {d q : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 61 / 50) (hq0 : (C.q₀ : ℝ) ≤ C.u * q)
    (hq1 : (C.u : ℝ) * q < C.q₁) :
    ∫ ω : sphere (0 : E3) 1, C.area d ⟪e, (ω : E3)⟫ * (1 + (q * C.invP d q ⟪e, (ω : E3)⟫
      + (1 - q) * C.invQ d q ⟪e, (ω : E3)⟫)) ^ 4 ∂(volume : Measure E3).toSphere ≤ 64 * π := by
  obtain ⟨⟨-, -, hF, hP, hQ⟩, -, hsF, hsP, hu⟩ := shape_spec hC
  have hB : (⟨0, 1220, C.q₀, C.q₁, 0, 16000⟩ : Box).Mem C.u d q 0 := by
    refine ⟨⟨?_, ?_⟩, ⟨hq0, hq1⟩, ?_, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨W, X, Y, -, hX, hY, ⟨hD, hd⟩, ⟨hU, hq⟩, -⟩ := hB.param hu
  have h1 := integral_nonneg_of_meanPacked h he hX hY
  set D := (den 1000 x).val W X Y with hDdef
  set U := (den C.u y).val W X Y with hUdef
  set K : ℝ := C.sF * C.sP ^ 4 * (D ^ (4 * C.n + (2 * (C.rd + 1) + C.fd)) * U ^ (4 * (C.m + 1)))
  have hK : 0 < K := by positivity
  set G : ℝ → ℝ := fun t => C.area d t * (1 + (q * C.invP d q t + (1 - q) * C.invQ d q t)) ^ 4
  have hval : ∀ t : ℝ, C.meanCert.val t X Y = K * (16 - G t) := by
    intro t
    have hd' : (num 0 1220 x).val t X Y = d * (den 1000 x).val t X Y := hd
    have hq' : (num C.q₀ C.q₁ y).val t X Y = q * (den C.u y).val t X Y := hq
    have hDt : (den 1000 x).val t X Y = D := rfl
    have hUt : (den C.u y).val t X Y = U := rfl
    have ht' : (w : PolyExpr3).val t X Y = t * (c 1 : PolyExpr3).val t X Y := by
      simp [PolyExpr3.val]
    have hq2 : (c 0 : PolyExpr3).val t X Y = 0 * (c 1 : PolyExpr3).val t X Y := by
      simp [PolyExpr3.val]
    simp only [meanCert, PolyExpr3.val, val_pow, val_boxE hd' hq' ht' hP, val_boxE hd' hq' ht' hQ,
      val_boxE hd' hq2 ht' hF, hq', hDt, hUt]
    simp only [G, K, area, invP, invQ]
    push_cast
    field_simp
    ring
  simp only [hval] at h1
  have hGc : Continuous fun ω : sphere (0 : E3) 1 => G ⟪e, (ω : E3)⟫ := by
    have hg : Continuous fun ω : sphere (0 : E3) 1 => ⟪e, (ω : E3)⟫ := by fun_prop
    have h2 := (continuous_polyVal d 0 C.F hg).div_const (C.sF : ℝ)
    have h3 := (continuous_polyVal d q C.P hg).div_const (C.sP : ℝ)
    have h4 := (continuous_polyVal d q C.Q hg).div_const (C.sP : ℝ)
    exact h2.mul ((continuous_const.add ((continuous_const.mul h3).add
      (continuous_const.mul h4))).pow 4)
  have hGi : Integrable (fun ω : sphere (0 : E3) 1 => G ⟪e, (ω : E3)⟫)
      (volume : Measure E3).toSphere :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul, integral_sub (integrable_const _) hGi, integral_const,
    sphere_measure_univ, smul_eq_mul] at h1
  have h5 := nonneg_of_mul_nonneg_right h1 hK
  change ∫ ω : sphere (0 : E3) 1, G ⟪e, (ω : E3)⟫ ∂(volume : Measure E3).toSphere ≤ 64 * π
  linarith

end sound

end Cell

end Penrose.SurfaceCell

end
