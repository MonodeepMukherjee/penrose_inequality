/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A verified checker for polynomial inequalities on the unit square

Integer polynomials in two variables are lists of lists of coefficients. `PolyExpr` is a syntax
for them, `check` decides a sufficient condition for being nonnegative on `[0, 1]²` by repeated
halving of the square, and `PolyExpr.nonneg_of_check` proves that it is sufficient. The kernel
runs the checker, so no axiom is added.
-/

@[expose] public section

namespace Penrose.PolyCheck

/-- Value of a polynomial in one variable, constant coefficient first. -/
def eval1 : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, y => c + y * eval1 p y

/-- Value of a polynomial in `x` whose coefficients are polynomials in `y`. -/
def eval2 : List (List ℤ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | p :: P, x, y => eval1 p y + x * eval2 P x y

def add1 : List ℤ → List ℤ → List ℤ
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, d :: q => (c + d) :: add1 p q

def smul1 (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => (k * c) :: smul1 k p

def mul1 : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: p, q => add1 (smul1 c q) (0 :: mul1 p q)

def add2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Q => Q
  | p :: P, [] => p :: P
  | p :: P, q :: Q => add1 p q :: add2 P Q

def smul2 (k : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: P => mul1 k p :: smul2 k P

def mul2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | p :: P, Q => add2 (smul2 p Q) ([] :: mul2 P Q)

theorem eval1_add (p q : List ℤ) (y : ℝ) : eval1 (add1 p q) y = eval1 p y + eval1 q y := by
  induction p generalizing q with
  | nil => simp [add1, eval1]
  | cons c p ih =>
    cases q with
    | nil => simp [add1, eval1]
    | cons d q => simp only [add1, eval1, ih, Int.cast_add]; ring

theorem eval1_smul (k : ℤ) (p : List ℤ) (y : ℝ) : eval1 (smul1 k p) y = k * eval1 p y := by
  induction p with
  | nil => simp [smul1, eval1]
  | cons c p ih => simp only [smul1, eval1, ih, Int.cast_mul]; ring

theorem eval1_mul (p q : List ℤ) (y : ℝ) : eval1 (mul1 p q) y = eval1 p y * eval1 q y := by
  induction p with
  | nil => simp [mul1, eval1]
  | cons c p ih => simp only [mul1, eval1, eval1_add, eval1_smul, ih, Int.cast_zero]; ring

theorem eval2_add (P Q : List (List ℤ)) (x y : ℝ) :
    eval2 (add2 P Q) x y = eval2 P x y + eval2 Q x y := by
  induction P generalizing Q with
  | nil => simp [add2, eval2]
  | cons p P ih =>
    cases Q with
    | nil => simp [add2, eval2]
    | cons q Q => simp only [add2, eval2, ih, eval1_add]; ring

theorem eval2_smul (k : List ℤ) (P : List (List ℤ)) (x y : ℝ) :
    eval2 (smul2 k P) x y = eval1 k y * eval2 P x y := by
  induction P with
  | nil => simp [smul2, eval2]
  | cons p P ih => simp only [smul2, eval2, ih, eval1_mul]; ring

theorem eval2_mul (P Q : List (List ℤ)) (x y : ℝ) :
    eval2 (mul2 P Q) x y = eval2 P x y * eval2 Q x y := by
  induction P with
  | nil => simp [mul2, eval2]
  | cons p P ih => simp only [mul2, eval2, eval2_add, eval2_smul, ih, eval1]; ring

/-! ### Syntax -/

/-- Integer polynomial expressions in two variables. -/
inductive PolyExpr where
  | x : PolyExpr
  | y : PolyExpr
  | c : ℤ → PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr

namespace PolyExpr

/-- Sum of a list of expressions. -/
def sum : List PolyExpr → PolyExpr
  | [] => c 0
  | e :: l => add e (sum l)

/-- Powers. -/
def pow (e : PolyExpr) : ℕ → PolyExpr
  | 0 => c 1
  | n + 1 => mul e (pow e n)

/-- The value of an expression. -/
def val (X Y : ℝ) : PolyExpr → ℝ
  | x => X
  | y => Y
  | c k => k
  | add a b => val X Y a + val X Y b
  | mul a b => val X Y a * val X Y b

/-- The coefficients of an expression. -/
def coeffs : PolyExpr → List (List ℤ)
  | x => [[], [1]]
  | y => [[0, 1]]
  | c k => [[k]]
  | add a b => add2 (coeffs a) (coeffs b)
  | mul a b => mul2 (coeffs a) (coeffs b)

theorem eval2_coeffs (e : PolyExpr) (X Y : ℝ) : eval2 e.coeffs X Y = e.val X Y := by
  induction e with
  | x => simp [coeffs, eval2, eval1, val]
  | y => simp [coeffs, eval2, eval1, val]
  | c k => simp [coeffs, eval2, eval1, val]
  | add a b ha hb => rw [coeffs, eval2_add, ha, hb, val]
  | mul a b ha hb => rw [coeffs, eval2_mul, ha, hb, val]

theorem val_pow (e : PolyExpr) (n : ℕ) (X Y : ℝ) : (e.pow n).val X Y = e.val X Y ^ n := by
  induction n with
  | zero => simp [pow, val]
  | succ n ih => rw [pow, val, ih, pow_succ, mul_comm]

end PolyExpr

/-! ### A lower bound on the unit square -/

def low1 : List ℤ → ℤ
  | [] => 0
  | c :: p => c + min 0 (low1 p)

def low2 : List (List ℤ) → ℤ
  | [] => 0
  | p :: P => low1 p + min 0 (low2 P)

theorem min_zero_le_mul {m : ℤ} {x v : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : (m : ℝ) ≤ v) :
    ((min 0 m : ℤ) : ℝ) ≤ x * v := by
  rcases le_total 0 m with hm | hm
  · rw [min_eq_left hm, Int.cast_zero]
    have : (0 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_nonneg h0 (this.trans h)
  · rw [min_eq_right hm]
    have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_left h h0]

theorem low1_le (p : List ℤ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : (low1 p : ℝ) ≤ eval1 p y := by
  induction p with
  | nil => simp [low1, eval1]
  | cons c p ih =>
    rw [low1, eval1, Int.cast_add]
    have := min_zero_le_mul h0 h1 ih
    linarith

theorem low2_le (P : List (List ℤ)) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0 : 0 ≤ y)
    (h1 : y ≤ 1) : (low2 P : ℝ) ≤ eval2 P x y := by
  induction P with
  | nil => simp [low2, eval2]
  | cons p P ih =>
    rw [low2, eval2, Int.cast_add]
    have := min_zero_le_mul hx0 hx1 ih
    have := low1_le p h0 h1
    linarith

/-! ### Halving the square -/

/-- Scale the coefficients so that `y` is replaced by `y / 2`; the factor is `2 ^ length`. -/
def half1 : List ℤ → List ℤ
  | [] => []
  | c :: p => (c * 2 ^ (p.length + 1)) :: half1 p

def half2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: P => smul1 (2 ^ (P.length + 1)) p :: half2 P

/-- Replace `y` by `y + 1`. -/
def shift1 : List ℤ → List ℤ
  | [] => []
  | c :: p => let q := shift1 p; add1 (c :: q) q

def shift2 : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: P => let Q := shift2 P; add2 (p :: Q) Q

theorem eval1_half (p : List ℤ) (y : ℝ) : eval1 (half1 p) y = 2 ^ p.length * eval1 p (y / 2) := by
  induction p with
  | nil => simp [half1, eval1]
  | cons c p ih =>
    simp only [half1, eval1, ih, List.length_cons]
    push_cast
    ring

theorem eval2_half (P : List (List ℤ)) (x y : ℝ) :
    eval2 (half2 P) x y = 2 ^ P.length * eval2 P (x / 2) y := by
  induction P with
  | nil => simp [half2, eval2]
  | cons p P ih =>
    simp only [half2, eval2, ih, eval1_smul, List.length_cons]
    push_cast
    ring

theorem eval1_shift (p : List ℤ) (y : ℝ) : eval1 (shift1 p) y = eval1 p (y + 1) := by
  induction p with
  | nil => simp [shift1, eval1]
  | cons c p ih => simp only [shift1, eval1_add, eval1, ih]; ring

theorem eval2_shift (P : List (List ℤ)) (x y : ℝ) : eval2 (shift2 P) x y = eval2 P (x + 1) y := by
  induction P with
  | nil => simp [shift2, eval2]
  | cons p P ih => simp only [shift2, eval2_add, eval2, ih]; ring

/-- Pad with zeros to length `n`. -/
def pad : ℕ → List ℤ → List ℤ
  | 0, p => p
  | n + 1, [] => 0 :: pad n []
  | n + 1, c :: p => c :: pad n p

theorem eval1_pad (n : ℕ) (p : List ℤ) (y : ℝ) : eval1 (pad n p) y = eval1 p y := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => cases p <;> simp [pad, eval1, ih]

/-- Halve the inner variable in every row; all rows must have length `n`. -/
def halfInner (P : List (List ℤ)) : List (List ℤ) := P.map half1

theorem eval2_halfInner {n : ℕ} {P : List (List ℤ)} (h : P.all (fun p => p.length == n))
    (x y : ℝ) : eval2 (halfInner P) x y = 2 ^ n * eval2 P x (y / 2) := by
  induction P with
  | nil => simp [halfInner, eval2]
  | cons p P ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have := ih h.2
    simp only [halfInner, List.map_cons, eval2] at this ⊢
    rw [this, eval1_half, h.1]
    ring

theorem eval2_map_shift (P : List (List ℤ)) (x y : ℝ) :
    eval2 (P.map shift1) x y = eval2 P x (y + 1) := by
  induction P with
  | nil => simp [eval2]
  | cons p P ih => simp only [List.map_cons, eval2, ih, eval1_shift]

theorem eval2_map_pad (n : ℕ) (P : List (List ℤ)) (x y : ℝ) :
    eval2 (P.map (pad n)) x y = eval2 P x y := by
  induction P with
  | nil => rfl
  | cons p P ih => simp only [List.map_cons, eval2, ih, eval1_pad]

/-- Halve the square in alternating directions until `low2` settles the sign. -/
def check (n : ℕ) : ℕ → Bool → List (List ℤ) → Bool
  | 0, _, P => decide (0 ≤ low2 P)
  | k + 1, true, P => decide (0 ≤ low2 P) ||
      (let H := half2 P; check n k false H && check n k false (shift2 H))
  | k + 1, false, P => decide (0 ≤ low2 P) ||
      (P.all (fun p => p.length == n) &&
        (let H := halfInner P; check n k true H && check n k true (H.map shift1)))

theorem nonneg_of_half {g : ℝ → ℝ} (h0 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g (x / 2))
    (h1 : ∀ x, 0 ≤ x → x ≤ 1 → 0 ≤ g ((x + 1) / 2)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ g x := by
  rcases le_total x (1 / 2) with h | h
  · have := h0 (2 * x) (by linarith) (by linarith)
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
  · have := h1 (2 * x - 1) (by linarith) (by linarith)
    rwa [show (2 * x - 1 + 1) / 2 = x by ring] at this

theorem nonneg_of_check {n k : ℕ} {b : Bool} {P : List (List ℤ)} (h : check n k b P = true)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ eval2 P x y := by
  have hlow : ∀ P : List (List ℤ), 0 ≤ low2 P → ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      0 ≤ eval2 P x y := fun P h x y h1 h2 h3 h4 =>
    (show (0 : ℝ) ≤ low2 P by exact_mod_cast h).trans (low2_le P h1 h2 h3 h4)
  induction k generalizing b P x y with
  | zero => cases b <;> exact hlow P (by simpa [check] using h) x y hx0 hx1 hy0 hy1
  | succ k ih =>
    have hpow : ∀ m : ℕ, (0 : ℝ) < 2 ^ m := fun m => by positivity
    cases b with
    | true =>
      simp only [check, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
      rcases h with h | ⟨h1, h2⟩
      · exact hlow P h x y hx0 hx1 hy0 hy1
      · refine nonneg_of_half (g := fun x => eval2 P x y) (fun x h3 h4 => ?_)
          (fun x h3 h4 => ?_) hx0 hx1
        · have := ih h1 h3 h4 hy0 hy1
          rw [eval2_half] at this
          exact (mul_nonneg_iff_of_pos_left (hpow _)).1 this
        · have := ih h2 h3 h4 hy0 hy1
          rw [eval2_shift, eval2_half] at this
          exact (mul_nonneg_iff_of_pos_left (hpow _)).1 this
    | false =>
      simp only [check, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
      rcases h with h | ⟨h0, h1, h2⟩
      · exact hlow P h x y hx0 hx1 hy0 hy1
      · refine nonneg_of_half (g := fun y => eval2 P x y) (fun y h3 h4 => ?_)
          (fun y h3 h4 => ?_) hy0 hy1
        · have := ih h1 hx0 hx1 h3 h4
          rw [eval2_halfInner h0] at this
          exact (mul_nonneg_iff_of_pos_left (hpow _)).1 this
        · have := ih h2 hx0 hx1 h3 h4
          rw [eval2_map_shift, eval2_halfInner h0] at this
          exact (mul_nonneg_iff_of_pos_left (hpow _)).1 this

/-- Drop leading zero rows, that is, divide by a power of `x`. -/
def strip : List (List ℤ) → List (List ℤ)
  | [] => []
  | p :: P => if p.all (· == 0) then strip P else p :: P

theorem eval1_eq_zero {p : List ℤ} (h : p.all (· == 0)) (y : ℝ) : eval1 p y = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [eval1, h.1, ih h.2]

theorem nonneg_of_strip {P : List (List ℤ)} {x y : ℝ} (hx : 0 ≤ x)
    (h : 0 ≤ eval2 (strip P) x y) : 0 ≤ eval2 P x y := by
  induction P with
  | nil => exact h
  | cons p P ih =>
    rw [strip] at h
    split_ifs at h with hp
    · rw [eval2, eval1_eq_zero hp, zero_add]
      exact mul_nonneg hx (ih h)
    · exact h

/-- The whole check for a list of coefficients. -/
def checkAll (n k : ℕ) (P : List (List ℤ)) : Bool := check n k true ((strip P).map (pad n))

theorem nonneg_of_checkAll {n k : ℕ} {P : List (List ℤ)} (h : checkAll n k P = true) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 ≤ eval2 P x y := by
  have := nonneg_of_check h hx0 hx1 hy0 hy1
  rw [eval2_map_pad] at this
  exact nonneg_of_strip hx0 this

theorem PolyExpr.nonneg_of_check {n k : ℕ} {e : PolyExpr} (h : checkAll n k e.coeffs = true)
    {X Y : ℝ} (hx0 : 0 ≤ X) (hx1 : X ≤ 1) (hy0 : 0 ≤ Y) (hy1 : Y ≤ 1) : 0 ≤ e.val X Y :=
  e.eval2_coeffs X Y ▸ nonneg_of_checkAll h hx0 hx1 hy0 hy1

/-! ### Means over the sphere -/

/-- `L` times the polynomial in `y` obtained by replacing `x ^ j` by `1 / (2 (j + k) + 1)`, the
mean of `t ^ (2 (j + k))` over the unit sphere. -/
def meanFrom (L : ℤ) : ℕ → List (List ℤ) → List ℤ
  | _, [] => []
  | k, p :: P => add1 (smul1 (L / (2 * k + 1)) p) (meanFrom L (k + 1) P)

/-- All the divisions in `meanFrom` are exact. -/
def dvdFrom (L : ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | k, _ :: P => decide (L / (2 * k + 1) * (2 * k + 1) = L) && dvdFrom L (k + 1) P

/-- A polynomial in one variable as one in two, in the outer variable. -/
def outer (p : List ℤ) : List (List ℤ) := p.map fun c => [c]

theorem eval2_outer (p : List ℤ) (x y : ℝ) : eval2 (outer p) x y = eval1 p x := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [outer, List.map_cons, eval2, eval1, mul_zero, add_zero] at ih ⊢
    rw [ih]

end Penrose.PolyCheck

end
