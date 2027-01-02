/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyCheck
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# A verified checker for polynomial inequalities in three variables

`PolyCheck` computes every coefficient, which is too slow for the kernel with three variables.
Here the kernel works with a few very large integers instead.

* **Packing.** An integer polynomial is evaluated at `x = X`, `y = Y`, `z = Z`, powers of two with
  `X` much larger than `Y` and `Y` much larger than `Z`. If the coefficients are small
  against `Z`, they are the digits of the value, and "all coefficients are nonnegative" becomes
  one bitwise test (`nonneg_of_packed`). The size of the coefficients is bounded by `aval`.
* **Boxes.** On the interval `[n / 2 ^ k, (n + 1) / 2 ^ k]` put
  `x = (n + (n + 1) u) / (2 ^ k (1 + u))` with `u ≥ 0` and clear denominators (`hom`). If the
  result has nonnegative coefficients, the polynomial is nonnegative on the interval. Otherwise
  the box is halved. Which variable to halve is read from a `Tree`, found beforehand by a
  search. A wrong tree makes the check fail; it cannot make it accept a false inequality.
* **Means.** `checkMean` bounds the mean over the unit sphere of a polynomial in the axis
  coordinate `x`, whose even powers `x ^ (2 j)` have mean `1 / (2 j + 1)`.
-/

@[expose] public section

namespace Penrose.PolyCheck3

open PolyCheck

open Filter Topology

/-! ### Polynomials with coefficients of any type -/

section Generic

variable {A : Type*}

/-- Value of a polynomial whose coefficients have values `ev`. -/
def evalG (ev : A → ℝ) : List A → ℝ → ℝ
  | [], _ => 0
  | c :: p, u => ev c + u * evalG ev p u

def addG (add : A → A → A) : List A → List A → List A
  | [], q => q
  | c :: p, [] => c :: p
  | c :: p, d :: q => add c d :: addG add p q

variable {ev : A → ℝ} {add : A → A → A}

theorem evalG_add (h : ∀ a b, ev (add a b) = ev a + ev b) (p q : List A) (u : ℝ) :
    evalG ev (addG add p q) u = evalG ev p u + evalG ev q u := by
  induction p generalizing q with
  | nil => simp [addG, evalG]
  | cons c p ih =>
    cases q with
    | nil => simp [addG, evalG]
    | cons d q => simp only [addG, evalG, ih, h]; ring

theorem evalG_congr {ev ev' : A → ℝ} {P : List A} {k k' : ℝ}
    (h : ∀ p ∈ P, k * ev p = k' * ev' p) (u : ℝ) : k * evalG ev P u = k' * evalG ev' P u := by
  induction P with
  | nil => simp [evalG]
  | cons p P ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    simp only [evalG]
    linear_combination h1 + u * h2

theorem evalG_map {B : Type*} (f : B → A) (P : List B) (u : ℝ) :
    evalG ev (P.map f) u = evalG (fun p => ev (f p)) P u := by
  induction P with
  | nil => rfl
  | cons p P ih => simp only [List.map_cons, evalG, ih]

theorem evalG_nonneg {P : List A} (h : ∀ p ∈ P, 0 ≤ ev p) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ evalG ev P u := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    exact add_nonneg (h p (by simp)) (mul_nonneg hu (ih fun q hq => h q (by simp [hq])))

theorem evalG_add_le (h : ∀ a b, ev (add a b) ≤ ev a + ev b) (p q : List A) {u : ℝ}
    (hu : 0 ≤ u) : evalG ev (addG add p q) u ≤ evalG ev p u + evalG ev q u := by
  induction p generalizing q with
  | nil => simp [addG, evalG]
  | cons c p ih =>
    cases q with
    | nil => simp [addG, evalG]
    | cons d q =>
      simp only [addG, evalG]
      have := mul_le_mul_of_nonneg_left (ih q) hu
      linarith [h c d]

theorem evalG_mono {ev ev' : A → ℝ} {P : List A} (h : ∀ p ∈ P, ev p ≤ ev' p) {u : ℝ}
    (hu : 0 ≤ u) : evalG ev P u ≤ evalG ev' P u := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    exact add_le_add (h p (by simp))
      (mul_le_mul_of_nonneg_left (ih fun q hq => h q (by simp [hq])) hu)

theorem le_evalG_one {P : List A} (h : ∀ p ∈ P, 0 ≤ ev p) {p : A} (hp : p ∈ P) :
    ev p ≤ evalG ev P 1 := by
  induction P with
  | nil => simp at hp
  | cons q P ih =>
    have h1 := h q (by simp)
    have h2 := evalG_nonneg (ev := ev) (P := P) (fun r hr => h r (by simp [hr])) zero_le_one
    rw [evalG, one_mul]
    rcases List.mem_cons.1 hp with rfl | hp
    · linarith
    · linarith [ih (fun r hr => h r (by simp [hr])) hp]

end Generic

theorem eval1_eq (p : List ℤ) (y : ℝ) : eval1 p y = evalG (fun c : ℤ => (c : ℝ)) p y := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [eval1, evalG, ih]

theorem eval2_eq (P : List (List ℤ)) (x y : ℝ) : eval2 P x y = evalG (fun p => eval1 p y) P x := by
  induction P with
  | nil => rfl
  | cons p P ih => simp only [eval2, evalG, ih]

/-- Value of a polynomial in three variables. -/
def eval3 (P : List (List (List ℤ))) (x y z : ℝ) : ℝ := evalG (fun p => eval2 p y z) P x

/-! ### Arithmetic of coefficient lists in three variables -/

def smul3 (k : List (List ℤ)) (P : List (List (List ℤ))) : List (List (List ℤ)) := P.map (mul2 k)

def mul3 : List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ))
  | [], _ => []
  | p :: P, Q => addG add2 (smul3 p Q) ([] :: mul3 P Q)

theorem eval3_add (P Q : List (List (List ℤ))) (x y z : ℝ) :
    eval3 (addG add2 P Q) x y z = eval3 P x y z + eval3 Q x y z :=
  evalG_add (fun a b => eval2_add a b y z) P Q x

theorem eval3_smul (k : List (List ℤ)) (P : List (List (List ℤ))) (x y z : ℝ) :
    eval3 (smul3 k P) x y z = eval2 k y z * eval3 P x y z := by
  rw [eval3, smul3, evalG_map, eval3, ← one_mul (evalG _ P x)]
  have := evalG_congr (k := 1) (k' := eval2 k y z) (ev := fun p => eval2 (mul2 k p) y z)
    (ev' := fun p => eval2 p y z) (P := P) (fun p _ => by rw [one_mul, eval2_mul]) x
  rw [one_mul] at this
  rw [this, one_mul]

theorem eval3_mul (P Q : List (List (List ℤ))) (x y z : ℝ) :
    eval3 (mul3 P Q) x y z = eval3 P x y z * eval3 Q x y z := by
  induction P with
  | nil => simp [mul3, eval3, evalG]
  | cons p P ih =>
    rw [mul3, eval3_add, eval3_smul]
    simp only [eval3, evalG] at ih ⊢
    rw [ih, eval2]
    ring

/-! ### The size of the coefficients -/

/-- The value after replacing each coefficient by its absolute value. -/
def norm1 (p : List ℤ) (z : ℝ) : ℝ := evalG (fun c : ℤ => |(c : ℝ)|) p z
def norm2 (P : List (List ℤ)) (y z : ℝ) : ℝ := evalG (fun p => norm1 p z) P y
def norm3 (P : List (List (List ℤ))) (x y z : ℝ) : ℝ := evalG (fun p => norm2 p y z) P x

section Norm

variable {x y z : ℝ}

theorem norm1_nonneg (hz : 0 ≤ z) (p : List ℤ) : 0 ≤ norm1 p z :=
  evalG_nonneg (fun _ _ => abs_nonneg _) hz

theorem norm2_nonneg (hy : 0 ≤ y) (hz : 0 ≤ z) (P : List (List ℤ)) : 0 ≤ norm2 P y z :=
  evalG_nonneg (fun p _ => norm1_nonneg hz p) hy

theorem norm3_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (P : List (List (List ℤ))) :
    0 ≤ norm3 P x y z :=
  evalG_nonneg (fun p _ => norm2_nonneg hy hz p) hx

theorem add1_eq (p q : List ℤ) : add1 p q = addG (· + ·) p q := by
  induction p generalizing q with
  | nil => rfl
  | cons c p ih => cases q <;> simp [add1, addG, ih]

theorem add2_eq (P Q : List (List ℤ)) : add2 P Q = addG add1 P Q := by
  induction P generalizing Q with
  | nil => rfl
  | cons p P ih => cases Q <;> simp [add2, addG, ih]

theorem norm1_add (hz : 0 ≤ z) (p q : List ℤ) : norm1 (add1 p q) z ≤ norm1 p z + norm1 q z := by
  rw [add1_eq]
  exact evalG_add_le (fun a b => by rw [Int.cast_add]; exact abs_add_le _ _) p q hz

theorem norm2_add (hy : 0 ≤ y) (hz : 0 ≤ z) (P Q : List (List ℤ)) :
    norm2 (add2 P Q) y z ≤ norm2 P y z + norm2 Q y z := by
  rw [add2_eq]
  exact evalG_add_le (norm1_add hz) P Q hy

theorem norm3_add (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (P Q : List (List (List ℤ))) :
    norm3 (addG add2 P Q) x y z ≤ norm3 P x y z + norm3 Q x y z :=
  evalG_add_le (norm2_add hy hz) P Q hx

theorem norm1_smul (k : ℤ) (p : List ℤ) : norm1 (smul1 k p) z = |(k : ℝ)| * norm1 p z := by
  induction p with
  | nil => simp [smul1, norm1, evalG]
  | cons c p ih =>
    simp only [norm1] at ih
    simp only [smul1, norm1, evalG, ih, Int.cast_mul, abs_mul]
    ring

theorem norm1_mul (hz : 0 ≤ z) (p q : List ℤ) : norm1 (mul1 p q) z ≤ norm1 p z * norm1 q z := by
  induction p with
  | nil => simp [mul1, norm1, evalG]
  | cons c p ih =>
    have h1 := norm1_add hz (smul1 c q) (0 :: mul1 p q)
    have h2 := mul_le_mul_of_nonneg_left ih hz
    rw [norm1_smul] at h1
    have h3 : norm1 (0 :: mul1 p q) z = z * norm1 (mul1 p q) z := by simp [norm1, evalG]
    have h4 : norm1 (c :: p) z = |(c : ℝ)| + z * norm1 p z := rfl
    rw [mul1, h4]
    rw [h3] at h1
    linarith

theorem norm2_smul (hy : 0 ≤ y) (hz : 0 ≤ z) (k : List ℤ) (P : List (List ℤ)) :
    norm2 (smul2 k P) y z ≤ norm1 k z * norm2 P y z := by
  induction P with
  | nil => simp [smul2, norm2, evalG]
  | cons p P ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 := norm1_mul hz k p
    have h3 : norm2 (smul2 k (p :: P)) y z
        = norm1 (mul1 k p) z + y * norm2 (smul2 k P) y z := rfl
    have h4 : norm2 (p :: P) y z = norm1 p z + y * norm2 P y z := rfl
    rw [h3, h4]
    linarith

theorem norm2_mul (hy : 0 ≤ y) (hz : 0 ≤ z) (P Q : List (List ℤ)) :
    norm2 (mul2 P Q) y z ≤ norm2 P y z * norm2 Q y z := by
  induction P with
  | nil => simp [mul2, norm2, evalG]
  | cons p P ih =>
    have h1 := norm2_add hy hz (smul2 p Q) ([] :: mul2 P Q)
    have h2 := mul_le_mul_of_nonneg_left ih hy
    have h3 : norm2 ([] :: mul2 P Q) y z = y * norm2 (mul2 P Q) y z := by
      simp [norm2, evalG, norm1]
    have h4 : norm2 (p :: P) y z = norm1 p z + y * norm2 P y z := rfl
    have h5 := norm2_smul hy hz p Q
    rw [mul2, h4]
    rw [h3] at h1
    linarith

theorem norm3_smul (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (k : List (List ℤ))
    (P : List (List (List ℤ))) : norm3 (smul3 k P) x y z ≤ norm2 k y z * norm3 P x y z := by
  induction P with
  | nil => simp [smul3, norm3, evalG]
  | cons p P ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hx
    have h2 := norm2_mul hy hz k p
    have h3 : norm3 (smul3 k (p :: P)) x y z
        = norm2 (mul2 k p) y z + x * norm3 (smul3 k P) x y z := rfl
    have h4 : norm3 (p :: P) x y z = norm2 p y z + x * norm3 P x y z := rfl
    rw [h3, h4]
    linarith

theorem norm3_mul (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (P Q : List (List (List ℤ))) :
    norm3 (mul3 P Q) x y z ≤ norm3 P x y z * norm3 Q x y z := by
  induction P with
  | nil => simp [mul3, norm3, evalG]
  | cons p P ih =>
    have h1 := norm3_add hx hy hz (smul3 p Q) ([] :: mul3 P Q)
    have h2 := mul_le_mul_of_nonneg_left ih hx
    have h3 : norm3 ([] :: mul3 P Q) x y z = x * norm3 (mul3 P Q) x y z := by
      simp [norm3, evalG, norm2]
    have h4 : norm3 (p :: P) x y z = norm2 p y z + x * norm3 P x y z := rfl
    have h5 := norm3_smul hx hy hz p Q
    rw [mul3, h4]
    rw [h3] at h1
    linarith

theorem abs_eval1_le (hz : 0 ≤ z) (p : List ℤ) : |eval1 p z| ≤ norm1 p z := by
  induction p with
  | nil => simp [eval1, norm1, evalG]
  | cons c p ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hz
    have h2 := abs_add_le (c : ℝ) (z * eval1 p z)
    rw [abs_mul, abs_of_nonneg hz] at h2
    have h3 : norm1 (c :: p) z = |(c : ℝ)| + z * norm1 p z := rfl
    rw [eval1, h3]
    linarith

theorem abs_eval2_le (hy : 0 ≤ y) (hz : 0 ≤ z) (P : List (List ℤ)) :
    |eval2 P y z| ≤ norm2 P y z := by
  induction P with
  | nil => simp [eval2, norm2, evalG]
  | cons p P ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 := abs_add_le (eval1 p z) (y * eval2 P y z)
    rw [abs_mul, abs_of_nonneg hy] at h2
    have h3 : norm2 (p :: P) y z = norm1 p z + y * norm2 P y z := rfl
    have h4 := abs_eval1_le hz p
    rw [eval2, h3]
    linarith

theorem norm2_le_norm3 (hy : 0 ≤ y) (hz : 0 ≤ z) {P : List (List (List ℤ))}
    {p : List (List ℤ)} (hp : p ∈ P) : norm2 p y z ≤ norm3 P 1 y z :=
  le_evalG_one (ev := fun p => norm2 p y z) (fun q _ => norm2_nonneg hy hz q) hp

theorem norm1_le_norm2 (hz : 0 ≤ z) {P : List (List ℤ)} {p : List ℤ} (hp : p ∈ P) :
    norm1 p z ≤ norm2 P 1 z :=
  le_evalG_one (ev := fun p => norm1 p z) (fun q _ => norm1_nonneg hz q) hp

theorem abs_le_norm1 {p : List ℤ} {c : ℤ} (hc : c ∈ p) : |(c : ℝ)| ≤ norm1 p 1 :=
  le_evalG_one (ev := fun c : ℤ => |(c : ℝ)|) (fun _ _ => abs_nonneg _) hc

end Norm

/-! ### Packed polynomials -/

/-- All digits of `N` in base `2 ^ b` are less than `2 ^ (b - 1)`. -/
def Small (b N : ℕ) : Prop := ∀ i, N.testBit (b * i + (b - 1)) = false

/-- The number whose digits in base `2 ^ b` are `2 ^ (b - 1)`, with `2 ^ k` digits. -/
def mask (b : ℕ) : ℕ → ℕ
  | 0 => 2 ^ (b - 1)
  | k + 1 => let m := mask b k; m ||| (m <<< (b * 2 ^ k))

theorem testBit_mask {b : ℕ} (k : ℕ) {i : ℕ} (hi : i < 2 ^ k) :
    (mask b k).testBit (b * i + (b - 1)) = true := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [mask]
  | succ k ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rcases lt_or_ge i (2 ^ k) with h | h
    · exact Or.inl (ih h)
    · right
      have h1 : b * 2 ^ k ≤ b * i := Nat.mul_le_mul_left b h
      refine ⟨by omega, ?_⟩
      have h2 : b * i + (b - 1) - b * 2 ^ k = b * (i - 2 ^ k) + (b - 1) := by
        rw [Nat.mul_sub]
        omega
      rw [h2]
      exact ih (by rw [pow_succ] at hi; omega)

theorem small_of_mask {b k N : ℕ} (h0 : N < 2 ^ (b * 2 ^ k)) (h : N &&& mask b k = 0) :
    Small b N := by
  intro i
  rcases lt_or_ge i (2 ^ k) with hi | hi
  · have h1 := congrArg (fun n => n.testBit (b * i + (b - 1))) h
    simpa [Nat.testBit_and, testBit_mask k hi] using h1
  · refine Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right two_pos ?_))
    exact (Nat.mul_le_mul_left b hi).trans (Nat.le_add_right _ _)

theorem Small.mod {b N : ℕ} (h : Small b N) (n : ℕ) : Small b (N % 2 ^ (b * n)) := fun i => by
  rw [Nat.testBit_mod_two_pow, h i, Bool.and_false]

theorem Small.div {b N : ℕ} (h : Small b N) (n : ℕ) : Small b (N / 2 ^ (b * n)) := fun i => by
  rw [Nat.testBit_div_two_pow]
  convert h (i + n) using 2
  ring

/-- A number with small digits is less than half the power that bounds it. -/
theorem Small.two_mul_lt {b N n : ℕ} (h : Small b N) (hb : 0 < b) (hn : 0 < n)
    (hN : N < 2 ^ (b * n)) : 2 * N < 2 ^ (b * n) := by
  have hbn : 0 < b * n := Nat.mul_pos hb hn
  have h1 : b * (n - 1) + (b - 1) = b * n - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, mul_add]
    omega
  have h2 := h (n - 1)
  rw [h1] at h2
  have h3 : N < 2 ^ (b * n - 1) := by
    refine Nat.lt_pow_two_of_testBit N fun i hi => ?_
    rcases hi.eq_or_lt with rfl | hi
    · exact h2
    · exact Nat.testBit_lt_two_pow (hN.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have h4 : 2 ^ (b * n) = 2 * 2 ^ (b * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- The digits of the value of a polynomial at a large power of two are its coefficients. -/
theorem packed_step {A : Type*} {ev : A → ℤ} {b n : ℕ} (hb : 0 < b) (hn : 0 < n) {P : List A}
    (hP : ∀ p ∈ P, 2 * |ev p| < 2 ^ (b * n)) {N : ℕ} (hN : Small b N)
    (h : (N : ℝ) = evalG (fun p => (ev p : ℝ)) P (2 ^ (b * n))) :
    ∀ p ∈ P, ∃ m : ℕ, Small b m ∧ ev p = m := by
  induction P generalizing N with
  | nil => simp
  | cons p P ih =>
    set X : ℕ := 2 ^ (b * n) with hX
    have hX0 : 0 < X := by positivity
    have hXr : ((2 : ℝ) ^ (b * n)) = X := by rw [hX]; push_cast; rfl
    have hint : ∀ P : List A, ∃ r : ℤ, evalG (fun p => (ev p : ℝ)) P (2 ^ (b * n)) = r := by
      intro P
      induction P with
      | nil => exact ⟨0, by simp [evalG]⟩
      | cons p P ih =>
        obtain ⟨r, hr⟩ := ih
        exact ⟨ev p + X * r, by rw [evalG, hr, hXr]; push_cast; ring⟩
    obtain ⟨r, hr⟩ := hint P
    have h1 : (N : ℤ) = ev p + X * r := by
      rw [evalG, hr, hXr] at h
      exact_mod_cast h
    have h2 := (hN.mod n).two_mul_lt hb hn (Nat.mod_lt _ hX0)
    have h3 := hP p (by simp)
    have h4 : (N : ℤ) = (N % X : ℕ) + X * (N / X : ℕ) := by
      exact_mod_cast (Nat.mod_add_div N X).symm
    have h5 : ((2 : ℤ) ^ (b * n)) = X := by rw [hX]; push_cast; rfl
    rw [h5] at h3
    have h6 : 2 * ((N % X : ℕ) : ℤ) < X := by exact_mod_cast h2
    have h7 : 0 ≤ ((N % X : ℕ) : ℤ) := Int.natCast_nonneg _
    have h8 := abs_lt.1 (show |ev p| < X by have := abs_nonneg (ev p); omega)
    have h9 : r = (N / X : ℕ) := by
      have hd : (X : ℤ) * (r - (N / X : ℕ)) = (N % X : ℕ) - ev p := by linear_combination h4 - h1
      have h10 := abs_le.1 (le_refl |ev p|)
      have hXp : (0 : ℤ) < X := by exact_mod_cast hX0
      have h11 : r - (N / X : ℕ) < 1 := by
        by_contra! hc
        nlinarith
      have h12 : -1 < r - (N / X : ℕ) := by
        by_contra! hc
        nlinarith
      omega
    have h10 : ev p = (N % X : ℕ) := by rw [h9] at h1; linarith
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨N % X, hN.mod n, h10⟩
    · refine ih (fun q hq => hP q (by simp [hq])) (hN.div n) ?_ q hq
      rw [hr, h9]
      push_cast
      rfl

theorem exists_int_eval1 (p : List ℤ) (Z : ℤ) : ∃ r : ℤ, eval1 p Z = r := by
  induction p with
  | nil => exact ⟨0, by simp [eval1]⟩
  | cons c p ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨c + Z * r, by rw [eval1, hr]; push_cast; ring⟩

theorem exists_int_eval2 (P : List (List ℤ)) (Y Z : ℤ) : ∃ r : ℤ, eval2 P Y Z = r := by
  induction P with
  | nil => exact ⟨0, by simp [eval2]⟩
  | cons p P ih =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := exists_int_eval1 p Z
    exact ⟨s + Y * r, by rw [eval2, hr, hs]; push_cast; ring⟩

/-- **One number decides that all coefficients are nonnegative.** -/
theorem nonneg_of_packed {b n m k N : ℕ} (hb : 0 < b) (hn : 0 < n) (hm : 0 < m)
    {P : List (List (List ℤ))} (hN : (N : ℝ) = eval3 P (2 ^ (b * (n * m))) (2 ^ (b * n)) (2 ^ b))
    (h0 : N < 2 ^ (b * 2 ^ k)) (hmask : N &&& mask b k = 0)
    (hx : 2 * norm3 P 1 (2 ^ (b * n)) (2 ^ b) < 2 ^ (b * (n * m)))
    (hy : 2 * norm3 P 1 1 (2 ^ b) < 2 ^ (b * n)) (hz : 2 * norm3 P 1 1 1 < 2 ^ b) {x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) : 0 ≤ eval3 P x y z := by
  have hZ : (0 : ℝ) ≤ 2 ^ b := by positivity
  have hY : (0 : ℝ) ≤ 2 ^ (b * n) := by positivity
  choose e2 he2 using fun p : List (List ℤ) => exists_int_eval2 p (2 ^ (b * n)) (2 ^ b)
  choose e1 he1 using fun p : List ℤ => exists_int_eval1 p (2 ^ b)
  push_cast at he1 he2
  have h1 := packed_step (ev := e2) hb (Nat.mul_pos hn hm) (P := P) (fun p hp => by
    have h2 := abs_eval2_le hY hZ p
    have h3 := norm2_le_norm3 hY hZ hp
    rw [he2] at h2
    have h4 : 2 * |(e2 p : ℝ)| < 2 ^ (b * (n * m)) := by linarith
    exact_mod_cast h4) (small_of_mask h0 hmask) (by
      rw [hN, eval3]
      congr 1
      ext p
      exact he2 p)
  refine evalG_nonneg (fun p hp => ?_) hx0
  obtain ⟨M, hM, hpM⟩ := h1 p hp
  have h2 := packed_step (ev := e1) hb hn (P := p) (fun q hq => by
    have h2 := abs_eval1_le hZ q
    have h3 := norm1_le_norm2 hZ hq
    have h4 := norm2_le_norm3 zero_le_one hZ hp
    rw [he1] at h2
    have h5 : 2 * |(e1 q : ℝ)| < 2 ^ (b * n) := by linarith
    exact_mod_cast h5) hM (by
      have h3 := he2 p
      rw [hpM, eval2_eq] at h3
      rw [← Int.cast_natCast, ← h3]
      congr 1
      ext q
      exact he1 q)
  rw [eval2_eq]
  refine evalG_nonneg (fun q hq => ?_) hy0
  obtain ⟨M', hM', hqM⟩ := h2 q hq
  have h3 := packed_step (ev := fun c : ℤ => c) hb one_pos (P := q) (fun c hc => by
    have h2 := abs_le_norm1 hc
    have h3 := norm1_le_norm2 zero_le_one hq
    have h4 := norm2_le_norm3 zero_le_one zero_le_one hp
    have h5 : 2 * |(c : ℝ)| < 2 ^ (b * 1) := by rw [mul_one]; linarith
    exact_mod_cast h5) hM' (by
      have h3 := he1 q
      rw [hqM, eval1_eq] at h3
      rw [mul_one, ← Int.cast_natCast, ← h3])
  rw [eval1_eq]
  refine evalG_nonneg (fun c hc => ?_) hz0
  obtain ⟨r, -, hr⟩ := h3 c hc
  have : (0 : ℤ) ≤ c := hr ▸ Int.natCast_nonneg r
  exact_mod_cast this

/-! ### Syntax -/

/-- Integer polynomial expressions in three variables. -/
inductive PolyExpr3 where
  | x : PolyExpr3
  | y : PolyExpr3
  | z : PolyExpr3
  | c : ℤ → PolyExpr3
  | add : PolyExpr3 → PolyExpr3 → PolyExpr3
  | mul : PolyExpr3 → PolyExpr3 → PolyExpr3
  | sq : PolyExpr3 → PolyExpr3

namespace PolyExpr3

/-- The value of an expression. -/
def val (X Y Z : ℝ) : PolyExpr3 → ℝ
  | x => X
  | y => Y
  | z => Z
  | c k => k
  | add a b => val X Y Z a + val X Y Z b
  | mul a b => val X Y Z a * val X Y Z b
  | sq a => val X Y Z a ^ 2

/-- The coefficients of an expression. -/
def coeffs : PolyExpr3 → List (List (List ℤ))
  | x => [[], [[1]]]
  | y => [[[], [1]]]
  | z => [[[0, 1]]]
  | c k => [[[k]]]
  | add a b => addG add2 (coeffs a) (coeffs b)
  | mul a b => mul3 (coeffs a) (coeffs b)
  | sq a => let P := coeffs a; mul3 P P

theorem eval3_coeffs (e : PolyExpr3) (X Y Z : ℝ) : eval3 e.coeffs X Y Z = e.val X Y Z := by
  induction e with
  | x => simp [coeffs, eval3, evalG, eval2, eval1, val]
  | y => simp [coeffs, eval3, evalG, eval2, eval1, val]
  | z => simp [coeffs, eval3, evalG, eval2, eval1, val]
  | c k => simp [coeffs, eval3, evalG, eval2, eval1, val]
  | add a b ha hb => rw [coeffs, eval3_add, ha, hb, val]
  | mul a b ha hb => rw [coeffs, eval3_mul, ha, hb, val]
  | sq a ha => simp only [coeffs, eval3_mul, ha, val]; ring

/-- Substitute three expressions into a polynomial. -/
def subst1 (Z : PolyExpr3) : List ℤ → PolyExpr3
  | [] => c 0
  | k :: p => add (c k) (mul Z (subst1 Z p))

def subst2 (Y Z : PolyExpr3) : List (List ℤ) → PolyExpr3
  | [] => c 0
  | p :: P => add (subst1 Z p) (mul Y (subst2 Y Z P))

def subst3 (X Y Z : PolyExpr3) : List (List (List ℤ)) → PolyExpr3
  | [] => c 0
  | p :: P => add (subst2 Y Z p) (mul X (subst3 X Y Z P))

theorem val_subst1 (Z : PolyExpr3) (p : List ℤ) (a b d : ℝ) :
    (subst1 Z p).val a b d = eval1 p (Z.val a b d) := by
  induction p with
  | nil => simp [subst1, val, eval1]
  | cons k p ih => simp only [subst1, val, eval1, ih]

theorem val_subst2 (Y Z : PolyExpr3) (P : List (List ℤ)) (a b d : ℝ) :
    (subst2 Y Z P).val a b d = eval2 P (Y.val a b d) (Z.val a b d) := by
  induction P with
  | nil => simp [subst2, val, eval2]
  | cons p P ih => simp only [subst2, val, eval2, ih, val_subst1]

theorem val_subst3 (X Y Z : PolyExpr3) (P : List (List (List ℤ))) (a b d : ℝ) :
    (subst3 X Y Z P).val a b d = eval3 P (X.val a b d) (Y.val a b d) (Z.val a b d) := by
  induction P with
  | nil => simp [subst3, val, eval3, evalG]
  | cons p P ih =>
    simp only [eval3] at ih
    simp only [subst3, val, eval3, evalG, ih, val_subst2]

/-! ### Packed values of expressions -/

/-- Integer value. -/
def ival (X Y Z : ℤ) : PolyExpr3 → ℤ
  | x => X
  | y => Y
  | z => Z
  | c k => k
  | add a b => ival X Y Z a + ival X Y Z b
  | mul a b => ival X Y Z a * ival X Y Z b
  | sq a => let v := ival X Y Z a; v * v

theorem cast_ival (e : PolyExpr3) (X Y Z : ℤ) : (e.ival X Y Z : ℝ) = e.val X Y Z := by
  induction e with
  | x => rfl
  | y => rfl
  | z => rfl
  | c k => rfl
  | add a b ha hb => rw [ival, Int.cast_add, ha, hb, val]
  | mul a b ha hb => rw [ival, Int.cast_mul, ha, hb, val]
  | sq a ha => simp only [ival, Int.cast_mul, ha, val]; ring

/-- Value with the absolute values of all constants. -/
def aval (X Y Z : ℕ) : PolyExpr3 → ℕ
  | x => X
  | y => Y
  | z => Z
  | c k => k.natAbs
  | add a b => aval X Y Z a + aval X Y Z b
  | mul a b => aval X Y Z a * aval X Y Z b
  | sq a => let v := aval X Y Z a; v * v

theorem norm3_coeffs_le (e : PolyExpr3) (X Y Z : ℕ) : norm3 e.coeffs X Y Z ≤ e.aval X Y Z := by
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  induction e with
  | x => simp [coeffs, norm3, norm2, norm1, evalG, aval]
  | y => simp [coeffs, norm3, norm2, norm1, evalG, aval]
  | z => simp [coeffs, norm3, norm2, norm1, evalG, aval]
  | c k => simp [coeffs, norm3, norm2, norm1, evalG, aval, Nat.cast_natAbs]
  | add a b ha hb =>
    refine (norm3_add hX hY hZ _ _).trans ?_
    rw [aval, Nat.cast_add]
    exact add_le_add ha hb
  | mul a b ha hb =>
    refine (norm3_mul hX hY hZ _ _).trans ?_
    rw [aval, Nat.cast_mul]
    exact mul_le_mul ha hb (norm3_nonneg hX hY hZ _) (Nat.cast_nonneg _)
  | sq a ha =>
    refine (norm3_mul hX hY hZ _ _).trans ?_
    simp only [aval, Nat.cast_mul]
    exact mul_le_mul ha ha (norm3_nonneg hX hY hZ _) (Nat.cast_nonneg _)

/-- The coefficient sizes of `e` fit the packing. -/
def fits (b n m : ℕ) (e : PolyExpr3) : Bool :=
  decide (0 < b) && (decide (0 < n) && (decide (0 < m) &&
    (decide (2 * e.aval 1 (2 ^ (b * n)) (2 ^ b) < 2 ^ (b * (n * m))) &&
      (decide (2 * e.aval 1 1 (2 ^ b) < 2 ^ (b * n)) && decide (2 * e.aval 1 1 1 < 2 ^ b)))))

/-- All digits of `N` are small. -/
def digitsOk (b k : ℕ) (N : ℤ) : Bool :=
  decide (0 ≤ N) && (decide (N.toNat < 2 ^ (b * 2 ^ k)) && decide (N.toNat &&& mask b k = 0))

theorem nonneg_of_digits {b n m k : ℕ} {e : PolyExpr3} (hf : fits b n m e = true)
    (hd : digitsOk b k (e.ival (2 ^ (b * (n * m))) (2 ^ (b * n)) (2 ^ b)) = true) {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : 0 ≤ e.val X Y Z := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  simp only [digitsOk, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨hb, hn, hm, h1, h2, h3⟩ := hf
  obtain ⟨h4, h5, h6⟩ := hd
  rw [← eval3_coeffs]
  have hle := fun X Y Z : ℕ => norm3_coeffs_le e X Y Z
  have g1 := hle 1 (2 ^ (b * n)) (2 ^ b)
  have g2 := hle 1 1 (2 ^ b)
  have g3 := hle 1 1 1
  push_cast at g1 g2 g3
  refine nonneg_of_packed hb hn hm ?_ h5 h6 ?_ ?_ ?_ hX hY hZ
  · rw [eval3_coeffs, ← Int.cast_natCast, Int.toNat_of_nonneg h4, cast_ival]
    push_cast
    rfl
  · have h : (2 * e.aval 1 (2 ^ (b * n)) (2 ^ b) : ℝ) < 2 ^ (b * (n * m)) := by exact_mod_cast h1
    linarith
  · have h : (2 * e.aval 1 1 (2 ^ b) : ℝ) < 2 ^ (b * n) := by exact_mod_cast h2
    linarith
  · have h : (2 * e.aval 1 1 1 : ℝ) < 2 ^ b := by exact_mod_cast h3
    linarith

/-! ### Clearing denominators -/

/-- Powers. -/
def pow (e : PolyExpr3) : ℕ → PolyExpr3
  | 0 => c 1
  | n + 1 => mul e (pow e n)

theorem val_pow (e : PolyExpr3) (n : ℕ) (X Y Z : ℝ) :
    (e.pow n).val X Y Z = e.val X Y Z ^ n := by
  induction n with
  | zero => simp [pow, val]
  | succ n ih => rw [pow, val, ih, pow_succ, mul_comm]

/-- Bounds for the degrees in the three variables. -/
def degs : PolyExpr3 → ℕ × ℕ × ℕ
  | x => (1, 0, 0)
  | y => (0, 1, 0)
  | z => (0, 0, 1)
  | c _ => (0, 0, 0)
  | add a b => let p := degs a; let q := degs b
    (max p.1 q.1, max p.2.1 q.2.1, max p.2.2 q.2.2)
  | mul a b => let p := degs a; let q := degs b; (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)
  | sq a => let p := degs a; (2 * p.1, 2 * p.2.1, 2 * p.2.2)

/-- Numerators and denominators to put for the three variables. -/
structure Frac where
  xn : PolyExpr3
  xd : PolyExpr3
  yn : PolyExpr3
  yd : PolyExpr3
  zn : PolyExpr3
  zd : PolyExpr3

/-- Multiply by powers of the denominators. -/
def lift (F : Frac) (p q : ℕ × ℕ × ℕ) (e : PolyExpr3) : PolyExpr3 :=
  mul (mul (pow F.xd (q.1 - p.1)) (mul (pow F.yd (q.2.1 - p.2.1)) (pow F.zd (q.2.2 - p.2.2)))) e

/-- Substitute fractions and multiply by `xd ^ i yd ^ j zd ^ k`, where `(i, j, k) = degs e`. -/
def hom (F : Frac) : PolyExpr3 → PolyExpr3
  | x => F.xn
  | y => F.yn
  | z => F.zn
  | c k => c k
  | add a b => add (lift F (degs a) (degs (add a b)) (hom F a))
      (lift F (degs b) (degs (add a b)) (hom F b))
  | mul a b => mul (hom F a) (hom F b)
  | sq a => sq (hom F a)

/-- The factor by which `hom` multiplies. -/
noncomputable def den (F : Frac) (p : ℕ × ℕ × ℕ) (X Y Z : ℝ) : ℝ :=
  F.xd.val X Y Z ^ p.1 * (F.yd.val X Y Z ^ p.2.1 * F.zd.val X Y Z ^ p.2.2)

theorem val_lift (F : Frac) {p q : ℕ × ℕ × ℕ} (h1 : p.1 ≤ q.1) (h2 : p.2.1 ≤ q.2.1)
    (h3 : p.2.2 ≤ q.2.2) {e : PolyExpr3} {X Y Z v : ℝ} (h : e.val X Y Z = den F p X Y Z * v) :
    (lift F p q e).val X Y Z = den F q X Y Z * v := by
  simp only [lift, val, val_pow, h, den]
  rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2, ← Nat.sub_add_cancel h3]
  simp only [Nat.add_sub_cancel, pow_add]
  ring

theorem val_hom (F : Frac) {X Y Z : ℝ} (hx : F.xd.val X Y Z ≠ 0) (hy : F.yd.val X Y Z ≠ 0)
    (hz : F.zd.val X Y Z ≠ 0) (e : PolyExpr3) :
    (hom F e).val X Y Z = den F (degs e) X Y Z * e.val (F.xn.val X Y Z / F.xd.val X Y Z)
      (F.yn.val X Y Z / F.yd.val X Y Z) (F.zn.val X Y Z / F.zd.val X Y Z) := by
  induction e with
  | x => simp [hom, den, degs, val, mul_div_cancel₀ _ hx]
  | y => simp [hom, den, degs, val, mul_div_cancel₀ _ hy]
  | z => simp [hom, den, degs, val, mul_div_cancel₀ _ hz]
  | c k => simp [hom, den, degs, val]
  | add a b ha hb =>
    rw [hom, val, val_lift F (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) ha,
      val_lift F (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hb, val, mul_add]
  | mul a b ha hb =>
    rw [hom, val, ha, hb, val]
    simp only [den, degs, pow_add]
    ring
  | sq a ha =>
    rw [hom, val, ha, val]
    simp only [den, degs, pow_mul']
    ring

/-! ### The check on the unit cube -/

/-- How to subdivide. A leaf has the parameters of the packing. -/
inductive Tree where
  | leaf (b n m k : ℕ) : Tree
  | a : Tree → Tree → Tree
  | b : Tree → Tree → Tree
  | c : Tree → Tree → Tree

/-- `n + (n + 1) u`. -/
def boxNum (n : ℕ) (u : PolyExpr3) : PolyExpr3 := add (c n) (mul (c (n + 1)) u)

/-- `2 ^ k (1 + u)`. -/
def boxDen (k : ℕ) (u : PolyExpr3) : PolyExpr3 := mul (c (2 ^ k)) (add (c 1) u)

/-- The box `[n / 2 ^ k, (n + 1) / 2 ^ k]` in each variable. -/
def boxFrac (i j l : ℕ × ℕ) : Frac :=
  ⟨boxNum i.1 x, boxDen i.2 x, boxNum j.1 y, boxDen j.2 y, boxNum l.1 z, boxDen l.2 z⟩

/-- The two halves of an interval. -/
def lo (i : ℕ × ℕ) : ℕ × ℕ := (2 * i.1, i.2 + 1)
def hi (i : ℕ × ℕ) : ℕ × ℕ := (2 * i.1 + 1, i.2 + 1)

/-- Check `e` on a box. -/
def checkBox (e : PolyExpr3) : Tree → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | .leaf b n m k, i, j, l => let h := hom (boxFrac i j l) e
    fits b n m h && digitsOk b k (h.ival (2 ^ (b * (n * m))) (2 ^ (b * n)) (2 ^ b))
  | .a s t, i, j, l => checkBox e s (lo i) j l && checkBox e t (hi i) j l
  | .b s t, i, j, l => checkBox e s i (lo j) l && checkBox e t i (hi j) l
  | .c s t, i, j, l => checkBox e s i j (lo l) && checkBox e t i j (hi l)

/-- Check `e` on the unit cube. -/
def checkCube (e : PolyExpr3) (t : Tree) : Bool := checkBox e t (0, 0) (0, 0) (0, 0)

/-- The interval `[n / 2 ^ k, (n + 1) / 2 ^ k]`. -/
def InBox (i : ℕ × ℕ) (u : ℝ) : Prop := (i.1 : ℝ) ≤ 2 ^ i.2 * u ∧ 2 ^ i.2 * u ≤ i.1 + 1

theorem InBox.split {i : ℕ × ℕ} {u : ℝ} (h : InBox i u) : InBox (lo i) u ∨ InBox (hi i) u := by
  simp only [InBox, lo, hi, pow_succ] at h ⊢
  push_cast
  rcases le_total (2 ^ i.2 * u) (i.1 + 1 / 2) with h1 | h1
  · exact Or.inl ⟨by linarith [h.1], by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith [h.2]⟩

/-- Away from the right end, a point of the interval is a fraction as in `boxFrac`. -/
theorem InBox.exists_param {i : ℕ × ℕ} {u : ℝ} (h : InBox i u) (h1 : 2 ^ i.2 * u < i.1 + 1) :
    ∃ v : ℝ, 0 ≤ v ∧ (i.1 + (i.1 + 1) * v) / (2 ^ i.2 * (1 + v)) = u := by
  have h2 : 0 < (i.1 : ℝ) + 1 - 2 ^ i.2 * u := by linarith
  refine ⟨(2 ^ i.2 * u - i.1) / (i.1 + 1 - 2 ^ i.2 * u),
    div_nonneg (by linarith [h.1]) h2.le, ?_⟩
  have h3 : (2 : ℝ) ^ i.2 ≠ 0 := by positivity
  have h4 : 1 + (2 ^ i.2 * u - i.1) / (i.1 + 1 - 2 ^ i.2 * u) = 1 / (i.1 + 1 - 2 ^ i.2 * u) := by
    field_simp
    ring
  rw [h4]
  field_simp
  ring

/-- The right end is reached by continuity. -/
theorem InBox.induction {i : ℕ × ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ v, 0 ≤ v → 0 ≤ f ((i.1 + (i.1 + 1) * v) / (2 ^ i.2 * (1 + v)))) {u : ℝ}
    (hu : InBox i u) : 0 ≤ f u := by
  have hlt : ∀ u, InBox i u → 2 ^ i.2 * u < i.1 + 1 → 0 ≤ f u := fun u hu h1 => by
    obtain ⟨v, hv, rfl⟩ := hu.exists_param h1
    exact h v hv
  rcases hu.2.lt_or_eq with h1 | h1
  · exact hlt u hu h1
  · have ht : Tendsto f (𝓝[<] u) (𝓝 (f u)) := (hf.tendsto u).mono_left nhdsWithin_le_nhds
    have h2 : (0 : ℝ) < 2 ^ i.2 := by positivity
    refine ge_of_tendsto ht ?_
    have h3 : u - 1 / 2 ^ i.2 < u := by
      have : (0 : ℝ) < 1 / 2 ^ i.2 := by positivity
      linarith
    filter_upwards [Ioo_mem_nhdsLT h3] with w hw
    have h4 := mul_lt_mul_of_pos_left hw.1 h2
    have h5 := mul_lt_mul_of_pos_left hw.2 h2
    have h6 : (2 : ℝ) ^ i.2 * (u - 1 / 2 ^ i.2) = 2 ^ i.2 * u - 1 := by field_simp
    exact hlt w ⟨by linarith, by linarith⟩ (by linarith)

theorem continuous_val (e : PolyExpr3) {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) : Continuous fun t => e.val (f t) (g t) (h t) := by
  induction e with
  | x => exact hf
  | y => exact hg
  | z => exact hh
  | c k => exact continuous_const
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | sq a ha => exact ha.pow 2

theorem nonneg_of_checkBox {e : PolyExpr3} {t : Tree} {i j l : ℕ × ℕ}
    (h : checkBox e t i j l = true) {X Y Z : ℝ} (hX : InBox i X) (hY : InBox j Y)
    (hZ : InBox l Z) : 0 ≤ e.val X Y Z := by
  induction t generalizing i j l with
  | leaf b n m k =>
    simp only [checkBox, Bool.and_eq_true] at h
    refine InBox.induction (continuous_val e continuous_id continuous_const continuous_const)
      (fun u hu => ?_) hX
    refine InBox.induction (continuous_val e continuous_const continuous_id continuous_const)
      (fun v hv => ?_) hY
    refine InBox.induction (continuous_val e continuous_const continuous_const continuous_id)
      (fun w hw => ?_) hZ
    have h1 := nonneg_of_digits h.1 h.2 hu hv hw
    have hpos : ∀ (k : ℕ) (u : ℝ), 0 ≤ u → (0 : ℝ) < 2 ^ k * (1 + u) := fun k u hu => by
      positivity
    have hd : ∀ (k : ℕ) (e : PolyExpr3), (boxDen k e).val u v w = 2 ^ k * (1 + e.val u v w) :=
      fun k e => by simp [boxDen, val]
    have hn : ∀ (k : ℕ) (e : PolyExpr3),
        (boxNum k e).val u v w = k + (k + 1) * e.val u v w := fun k e => by simp [boxNum, val]
    have hx' := hpos i.2 u hu
    have hy' := hpos j.2 v hv
    have hz' := hpos l.2 w hw
    have hhom := val_hom (boxFrac i j l) (X := u) (Y := v) (Z := w)
      (by simp only [boxFrac, hd, val]; exact hx'.ne')
      (by simp only [boxFrac, hd, val]; exact hy'.ne')
      (by simp only [boxFrac, hd, val]; exact hz'.ne') e
    rw [hhom] at h1
    have hden : 0 < den (boxFrac i j l) (degs e) u v w := by
      simp only [den, boxFrac, hd, val]
      positivity
    have h2 := (mul_nonneg_iff_of_pos_left hden).1 h1
    simpa only [boxFrac, hd, hn, val, id] using h2
  | a s t hs ht =>
    simp only [checkBox, Bool.and_eq_true] at h
    exact hX.split.elim (fun hX => hs h.1 hX hY hZ) fun hX => ht h.2 hX hY hZ
  | b s t hs ht =>
    simp only [checkBox, Bool.and_eq_true] at h
    exact hY.split.elim (fun hY => hs h.1 hX hY hZ) fun hY => ht h.2 hX hY hZ
  | c s t hs ht =>
    simp only [checkBox, Bool.and_eq_true] at h
    exact hZ.split.elim (fun hZ => hs h.1 hX hY hZ) fun hZ => ht h.2 hX hY hZ

theorem nonneg_of_checkCube {e : PolyExpr3} {t : Tree} (h : checkCube e t = true) {X Y Z : ℝ}
    (hx0 : 0 ≤ X) (hx1 : X ≤ 1) (hy0 : 0 ≤ Y) (hy1 : Y ≤ 1) (hz0 : 0 ≤ Z) (hz1 : Z ≤ 1) :
    0 ≤ e.val X Y Z := by
  have hbox : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → InBox (0, 0) u := fun u h0 h1 => by
    simp [InBox, h0, h1]
  exact nonneg_of_checkBox h (hbox X hx0 hx1) (hbox Y hy0 hy1) (hbox Z hz0 hz1)

/-! ### Means over the sphere -/

/-- `L` times the mean in `x`, as a polynomial in the other two variables. -/
def meanList (L : ℤ) : ℕ → List (List (List ℤ)) → List (List ℤ)
  | _, [] => []
  | j, [p] => smul2 [L / (2 * j + 1)] p
  | j, p :: _ :: P => add2 (smul2 [L / (2 * j + 1)] p) (meanList L (j + 1) P)

/-- The last digit of `N` in base `X`, between `-X / 2` and `X / 2`. -/
def digit (X N : ℤ) : ℤ := (N + X / 2) % X - X / 2

/-- The other digits. -/
def other (X N : ℤ) : ℤ := (N - digit X N) / X

/-- The value of `meanList` from the packed value, for at most `2 k` digits. -/
def evenSum (X L : ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | k + 1, j, N => L / (2 * j + 1) * digit X N + evenSum X L k (j + 1) (other X (other X N))

theorem digit_eq {X a M : ℤ} (h : 2 * |a| < X) : digit X (a + X * M) = a := by
  have h1 := abs_lt.1 (show |a| < X by have := abs_nonneg a; omega)
  have h2 := le_abs_self a
  have h3 := neg_abs_le a
  rw [digit, show a + X * M + X / 2 = a + X / 2 + X * M by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  ring

theorem other_eq {X a M : ℤ} (h : 2 * |a| < X) : other X (a + X * M) = M := by
  have hX : X ≠ 0 := by have := abs_nonneg a; omega
  rw [other, digit_eq h, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hX]

theorem evenSum_zero {X : ℤ} (hX : 0 < X) (L : ℤ) (k j : ℕ) : evenSum X L k j 0 = 0 := by
  have h1 : 2 * |(0 : ℤ)| < X := by simpa using hX
  have h2 := digit_eq (M := 0) h1
  have h3 := other_eq (M := 0) h1
  rw [mul_zero, add_zero] at h2 h3
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [evenSum, h2, h3, h3, ih, mul_zero, add_zero]

theorem eval2_smul_const (k : ℤ) (p : List (List ℤ)) (y z : ℝ) :
    eval2 (smul2 [k] p) y z = k * eval2 p y z := by
  rw [eval2_smul]
  simp [eval1]

theorem evenSum_eq {X L : ℤ} {y z : ℝ} {e : List (List ℤ) → ℤ} (he : ∀ p, eval2 p y z = e p)
    (hX : 0 < X) (k j : ℕ) {P : List (List (List ℤ))} (hk : P.length ≤ 2 * k)
    (hP : ∀ p ∈ P, 2 * |e p| < X) {N : ℤ} (hN : (N : ℝ) = eval3 P X y z) :
    (evenSum X L k j N : ℝ) = eval2 (meanList L j P) y z := by
  have hint : ∀ P : List (List (List ℤ)), ∃ r : ℤ, eval3 P X y z = r := by
    intro P
    induction P with
    | nil => exact ⟨0, by simp [eval3, evalG]⟩
    | cons p P ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨e p + X * r, ?_⟩
      rw [eval3] at hr ⊢
      rw [evalG, hr, he]
      push_cast
      rfl
  have hcons : ∀ p P, eval3 (p :: P) X y z = e p + X * eval3 P X y z := fun p P => by
    rw [← he]; rfl
  induction k generalizing j P N with
  | zero =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
    simp [evenSum, meanList, eval2]
  | succ k ih =>
    match P with
    | [] =>
      have : N = 0 := by
        have : (N : ℝ) = 0 := by rw [hN]; rfl
        exact_mod_cast this
      rw [this, evenSum_zero hX]
      simp [meanList, eval2]
    | [p] =>
      have h1 := hP p (by simp)
      have h2 : N = e p + X * 0 := by
        rw [hcons, show eval3 [] (X : ℝ) y z = 0 from rfl] at hN
        rw [mul_zero] at hN ⊢
        exact_mod_cast hN
      have h3 : other X 0 = 0 := by
        have := other_eq (X := X) (a := 0) (M := 0) (by simpa using hX)
        rwa [mul_zero, add_zero] at this
      rw [evenSum, h2, digit_eq h1, other_eq h1, h3, evenSum_zero hX, meanList,
        eval2_smul_const, he]
      push_cast
      ring
    | p :: q :: P =>
      have h1 := hP p (by simp)
      have h2 := hP q (by simp)
      obtain ⟨r, hr⟩ := hint P
      have h3 : N = e p + X * (e q + X * r) := by
        rw [hcons, hcons, hr] at hN
        exact_mod_cast hN
      have h4 := ih (j + 1) (P := P) (by simp only [List.length_cons] at hk; omega)
        (fun p hp => hP p (by simp [hp])) hr.symm
      rw [evenSum, h3, digit_eq h1, other_eq h1, other_eq h2, meanList, eval2_add,
        eval2_smul_const, he, ← h4]
      push_cast
      ring

theorem norm2_meanList_le {L : ℤ} (hL : 0 ≤ L) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (j : ℕ)
    (P : List (List (List ℤ))) : norm2 (meanList L j P) y z ≤ L * norm3 P 1 y z := by
  have hc : ∀ (j : ℕ) (p : List (List ℤ)),
      norm2 (smul2 [L / (2 * j + 1)] p) y z ≤ L * norm2 p y z := fun j p => by
    refine (norm2_smul hy hz _ _).trans ?_
    have h1 : 0 ≤ L / (2 * (j : ℤ) + 1) := Int.ediv_nonneg hL (by positivity)
    have h2 : L / (2 * (j : ℤ) + 1) ≤ L := Int.ediv_le_self _ hL
    have h3 : norm1 [L / (2 * (j : ℤ) + 1)] z ≤ L := by
      simp only [norm1, evalG, mul_zero, add_zero]
      rw [abs_of_nonneg (by exact_mod_cast h1)]
      exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right h3 (norm2_nonneg hy hz p)
  have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
  have hcons : ∀ p P, norm3 (p :: P) 1 y z = norm2 p y z + norm3 P 1 y z := fun p P => by
    rw [norm3, evalG, one_mul]; rfl
  fun_induction meanList L j P with
  | case1 j => simp [norm2, norm3, evalG]
  | case2 j p =>
    rw [hcons, show norm3 [] 1 y z = 0 from rfl, add_zero]
    exact hc j p
  | case3 j p q P ih =>
    rw [hcons, hcons]
    have h1 := norm2_add hy hz (smul2 [L / (2 * (j : ℤ) + 1)] p) (meanList L (j + 1) P)
    have h2 := hc j p
    have h3 := mul_nonneg hL' (norm2_nonneg hy hz q)
    linarith

theorem length_addG {A : Type*} (add : A → A → A) (p q : List A) :
    (addG add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addG]
  | cons c p ih => cases q <;> simp [addG, ih]

theorem length_mul3 {P Q : List (List (List ℤ))} {m n : ℕ} (hP : P.length ≤ m + 1)
    (hQ : Q.length ≤ n + 1) : (mul3 P Q).length ≤ m + n + 1 := by
  induction P generalizing m with
  | nil => simp [mul3]
  | cons p P ih =>
    rw [mul3, length_addG, smul3, List.length_map, List.length_cons]
    rw [List.length_cons] at hP
    refine max_le (by omega) ?_
    rcases m with - | m
    · obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
      simp [mul3]
    · have := ih (m := m) (by omega)
      omega

theorem length_coeffs_le (e : PolyExpr3) : e.coeffs.length ≤ (degs e).1 + 1 := by
  induction e with
  | x => simp [coeffs, degs]
  | y => simp [coeffs]
  | z => simp [coeffs]
  | c k => simp [coeffs]
  | add a b ha hb => rw [coeffs, length_addG]; simp only [degs]; omega
  | mul a b ha hb => exact length_mul3 ha hb
  | sq a ha =>
    have := length_mul3 ha ha
    simp only [coeffs, degs]
    omega

/-- Leave `x` alone, and let `y` and `z` run over `[0, 1]`. -/
def meanFrac : Frac := ⟨x, c 1, boxNum 0 y, boxDen 0 y, boxNum 0 z, boxDen 0 z⟩

/-- `K` with the denominators of `hom meanFrac e` and the factor `L`. -/
def lead (K L : ℤ) (e : PolyExpr3) : PolyExpr3 :=
  mul (c (K * L)) (mul (pow (boxDen 0 y) (degs e).2.1) (pow (boxDen 0 z) (degs e).2.2))

/-- Check that the mean of `e` is at most `K`. `L` must be divisible by `1, 3, …, 2 k - 1`, and
the degree in `x` must be less than `2 k`. -/
def checkMean (e : PolyExpr3) (K L : ℤ) (b n m k d : ℕ) : Bool :=
  let h := hom meanFrac e
  let f := lead K L e
  let l := L.toNat
  let X := 2 ^ (b * (n * m))
  let Y := 2 ^ (b * n)
  let Z := 2 ^ b
  (decide (0 < b) && (decide (0 < n) && (decide (0 < m) && (decide (0 < L) &&
    (decide ((degs h).1 + 1 ≤ 2 * k) &&
      (List.range k).all fun j => decide (L / (2 * j + 1) * (2 * j + 1) = L)))))) &&
  ((decide (2 * (f.aval 1 Y Z + l * h.aval 1 Y Z) < X) &&
    (decide (2 * (f.aval 1 1 Z + l * h.aval 1 1 Z) < Y) &&
      decide (2 * (f.aval 1 1 1 + l * h.aval 1 1 1) < Z))) &&
  digitsOk b d (f.ival X Y Z - evenSum X L k 0 (h.ival X Y Z)))

/-- What `checkMean` proves: a bound for `meanList`, all divisions exact. -/
theorem meanList_le_of_check {e : PolyExpr3} {K L : ℤ} {b n m k d : ℕ}
    (h : checkMean e K L b n m k d = true) :
    0 < L ∧ (hom meanFrac e).coeffs.length ≤ 2 * k ∧
      (∀ j < k, L / (2 * (j : ℤ) + 1) * (2 * j + 1) = L) ∧
      ∀ v w : ℝ, 0 ≤ v → 0 ≤ w → eval2 (meanList L 0 (hom meanFrac e).coeffs) v w
        ≤ K * L * ((1 + v) ^ (degs e).2.1 * (1 + w) ^ (degs e).2.2) := by
  simp only [checkMean, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hb, hn, hm, hL, hk, hdvd⟩, ⟨h1, h2, h3⟩, h4⟩ := h
  set g := hom meanFrac e
  set f := lead K L e
  have hlen := (length_coeffs_le g).trans hk
  refine ⟨hL, hlen, hdvd, fun v w hv hw => ?_⟩
  simp only [digitsOk, Bool.and_eq_true, decide_eq_true_eq] at h4
  obtain ⟨h4, h5, h6⟩ := h4
  set P := addG add2 f.coeffs [smul2 [-1] (meanList L 0 g.coeffs)] with hP
  have hlr : ((L.toNat : ℕ) : ℝ) = L := by exact_mod_cast Int.toNat_of_nonneg hL.le
  have hnorm : ∀ Y Z : ℕ, norm3 P 1 Y Z ≤ f.aval 1 Y Z + L * g.aval 1 Y Z := fun Y Z => by
    have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
    have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
    have g1 := norm3_coeffs_le f 1 Y Z
    have g2 := norm3_coeffs_le g 1 Y Z
    rw [Nat.cast_one] at g1 g2
    have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL.le
    refine (norm3_add zero_le_one hY hZ _ _).trans (add_le_add g1 ?_)
    rw [norm3, evalG, evalG, mul_zero, add_zero]
    refine (norm2_smul hY hZ _ _).trans ?_
    have g3 : norm1 [-1] (Z : ℝ) = 1 := by simp [norm1, evalG]
    rw [g3, one_mul]
    exact (norm2_meanList_le hL.le hY hZ 0 _).trans (mul_le_mul_of_nonneg_left g2 hL')
  have hval : ∀ x y z : ℝ, eval3 P x y z = f.val x y z - eval2 (meanList L 0 g.coeffs) y z :=
    fun x y z => by
      rw [hP, eval3_add, eval3_coeffs, sub_eq_add_neg]
      congr 1
      rw [eval3, evalG, evalG, mul_zero, add_zero, eval2_smul_const]
      push_cast
      ring
  have c1 := hnorm (2 ^ (b * n)) (2 ^ b)
  have c2 := hnorm 1 (2 ^ b)
  have c3 := hnorm 1 1
  push_cast at c1 c2 c3
  have hZ0 : (0 : ℝ) ≤ 2 ^ b := by positivity
  have hY0 : (0 : ℝ) ≤ 2 ^ (b * n) := by positivity
  have d1 : 2 * (f.aval 1 (2 ^ (b * n)) (2 ^ b) + L * g.aval 1 (2 ^ (b * n)) (2 ^ b) : ℝ)
      < 2 ^ (b * (n * m)) := by rw [← hlr]; exact_mod_cast h1
  have d2 : 2 * (f.aval 1 1 (2 ^ b) + L * g.aval 1 1 (2 ^ b) : ℝ) < 2 ^ (b * n) := by
    rw [← hlr]; exact_mod_cast h2
  have d3 : 2 * (f.aval 1 1 1 + L * g.aval 1 1 1 : ℝ) < 2 ^ b := by
    rw [← hlr]; exact_mod_cast h3
  choose e2 he2 using fun p : List (List ℤ) => exists_int_eval2 p (2 ^ (b * n)) (2 ^ b)
  push_cast at he2
  have hsum := evenSum_eq (X := 2 ^ (b * (n * m))) (L := L) he2 (by positivity) k 0 hlen
    (fun p hp => by
      have g1 := abs_eval2_le hY0 hZ0 p
      have g2 := norm2_le_norm3 hY0 hZ0 hp
      have g3 := norm3_coeffs_le g 1 (2 ^ (b * n)) (2 ^ b)
      have g4 : (0 : ℝ) ≤ f.aval 1 (2 ^ (b * n)) (2 ^ b) := Nat.cast_nonneg _
      have g5 : (1 : ℝ) ≤ L := by exact_mod_cast hL
      push_cast at g3
      have g6 : (g.aval 1 (2 ^ (b * n)) (2 ^ b) : ℝ) ≤ L * g.aval 1 (2 ^ (b * n)) (2 ^ b) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) g5
      rw [he2] at g1
      have g7 : 2 * |(e2 p : ℝ)| < 2 ^ (b * (n * m)) := by linarith
      exact_mod_cast g7)
    (N := g.ival (2 ^ (b * (n * m))) (2 ^ (b * n)) (2 ^ b)) (by
      rw [cast_ival, eval3_coeffs]
      push_cast
      rfl)
  have hmain := nonneg_of_packed hb hn hm (P := P) (k := d) ?_ h5 h6 (by linarith) (by linarith)
    (by linarith) le_rfl hv hw
  · rw [hval] at hmain
    have hf : f.val 0 v w = K * L * ((1 + v) ^ (degs e).2.1 * (1 + w) ^ (degs e).2.2) := by
      simp only [f, lead, val, val_pow, boxDen]
      push_cast
      ring
    linarith
  · rw [hval, ← hsum, ← Int.cast_natCast, Int.toNat_of_nonneg h4, Int.cast_sub, cast_ival]
    push_cast
    rfl

/-- The polynomial behind `meanList`. -/
theorem val_hom_meanFrac (e : PolyExpr3) (x : ℝ) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    eval3 (hom meanFrac e).coeffs x v w = (1 + v) ^ (degs e).2.1 * (1 + w) ^ (degs e).2.2
      * e.val x (v / (1 + v)) (w / (1 + w)) := by
  have hy : (boxDen 0 y).val x v w = 1 + v := by simp [boxDen, val]
  have hz : (boxDen 0 z).val x v w = 1 + w := by simp [boxDen, val]
  have hv' : 1 + v ≠ 0 := by positivity
  have hw' : 1 + w ≠ 0 := by positivity
  rw [eval3_coeffs, val_hom meanFrac (by simp [meanFrac, val]) (by simpa only [meanFrac, hy])
    (by simpa only [meanFrac, hz])]
  simp only [den, meanFrac, hy, hz]
  simp [val, boxNum]

end PolyExpr3

end Penrose.PolyCheck3

end
