/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyCheck

/-!
# Nonnegative coefficients, checked with one large integer

`PolyExpr3` is a syntax for integer polynomials in three variables. `packed` decides a sufficient
condition for all coefficients to be nonnegative, without expanding the polynomial: it evaluates
it at powers of a large number `B` and reads the coefficients off as digits in base `B`. This is
sound because the sum of the absolute values of the coefficients, bounded by `norm`, is below
`B / 2`. The kernel then needs few operations, on large integers, and no axiom is added.

To prove that `p` is nonnegative on `[a, b]`, one applies this to the numerator of
`p ((a + b u) / (1 + u))`.
-/

@[expose] public section

namespace Penrose.PolyCheck

/-! ### Reading digits -/

/-- The lowest `n` digits of `K` in base `B` are all below `B / 2`. -/
def dig1 (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, K => Nat.blt (2 * (K % B)) B && dig1 B n (K / B)

/-- The same for `n` blocks of `m` digits. -/
def dig2 (B m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, K => dig1 B m (K % B ^ m) && dig2 B m n (K / B ^ m)

/-- The same for `n` blocks of `k` blocks of `m` digits. -/
def dig3 (B m k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, K => dig2 B m k (K % (B ^ m) ^ k) && dig3 B m k n (K / (B ^ m) ^ k)

/-- Integer value of a polynomial in one variable. -/
def evz1 : List ℤ → ℤ → ℤ
  | [], _ => 0
  | c :: p, y => c + y * evz1 p y

def evz2 : List (List ℤ) → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | p :: P, x, y => evz1 p y + x * evz2 P x y

def evz3 : List (List (List ℤ)) → ℤ → ℤ → ℤ → ℤ
  | [], _, _, _ => 0
  | P :: Q, w, x, y => evz2 P x y + w * evz3 Q w x y

/-- Sum of the absolute values of the coefficients. -/
def l1 : List ℤ → ℕ
  | [] => 0
  | c :: p => c.natAbs + l1 p

def l2 : List (List ℤ) → ℕ
  | [] => 0
  | p :: P => l1 p + l2 P

def l3 : List (List (List ℤ)) → ℕ
  | [] => 0
  | P :: Q => l2 P + l3 Q

theorem digit_step {B K : ℕ} {c Y : ℤ} (hc : 2 * c.natAbs < B) (hK : (K : ℤ) = c + B * Y)
    (hd : 2 * (K % B) < B) : 0 ≤ c ∧ ((K / B : ℕ) : ℤ) = Y := by
  have hB : (0 : ℤ) < B := by omega
  have h1 : ((K % B : ℕ) : ℤ) + B * ((K / B : ℕ) : ℤ) = K := by exact_mod_cast Nat.mod_add_div K B
  set r : ℤ := ((K % B : ℕ) : ℤ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : 2 * r < B := by rw [hr]; exact_mod_cast hd
  have h2 : (B : ℤ) * (((K / B : ℕ) : ℤ) - Y) = c - r := by linarith
  have h3 : ((K / B : ℕ) : ℤ) - Y = 0 := by
    have h4 : 2 * |c| < B := by rw [Int.abs_eq_natAbs]; exact_mod_cast hc
    have h6 := neg_abs_le c
    have h7 := le_abs_self c
    have h8 : (B : ℤ) * (((K / B : ℕ) : ℤ) - Y) < B * 1 := by linarith
    have h9 : (B : ℤ) * (-1) < B * (((K / B : ℕ) : ℤ) - Y) := by linarith
    have := lt_of_mul_lt_mul_left h8 hB.le
    have := lt_of_mul_lt_mul_left h9 hB.le
    omega
  rw [h3, mul_zero] at h2
  exact ⟨by linarith, by linarith⟩

theorem dig1_spec {B : ℕ} (hB : 0 < B) (n : ℕ) (p : List ℤ) (K : ℕ) (R : ℤ) (hn : p.length ≤ n)
    (hp : 2 * l1 p < B) (hK : (K : ℤ) = evz1 p B + B ^ n * R) (hd : dig1 B n K = true) :
    (∀ c ∈ p, 0 ≤ c) ∧ ((K / B ^ n : ℕ) : ℤ) = R := by
  induction n generalizing p K with
  | zero =>
    obtain rfl : p = [] := List.length_eq_zero_iff.1 (by omega)
    simpa [evz1] using hK
  | succ n ih =>
    simp only [dig1, Bool.and_eq_true, Nat.blt_eq] at hd
    obtain ⟨c, q, hc, hl, hq, he, hs⟩ : ∃ (c : ℤ) (q : List ℤ), 2 * c.natAbs < B ∧ q.length ≤ n ∧
        2 * l1 q < B ∧ evz1 p B = c + B * evz1 q B ∧ ((0 ≤ c ∧ ∀ d ∈ q, 0 ≤ d) → ∀ d ∈ p, 0 ≤ d) :=
      match p with
      | [] => ⟨0, [], by simpa using hB, by simp, by simpa [l1] using hB, by simp [evz1], by simp⟩
      | c :: q => ⟨c, q, by simp only [l1] at hp; omega, by simpa using hn,
          by simp only [l1] at hp; omega, rfl, by simp⟩
    obtain ⟨h1, h2⟩ := digit_step (Y := evz1 q B + B ^ n * R) hc (by rw [hK, he]; ring) hd.1
    obtain ⟨h3, h4⟩ := ih q _ hl hq h2 hd.2
    exact ⟨hs ⟨h1, h3⟩, by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩

/-- Splitting off one block of digits. -/
theorem block_step {M K : ℕ} {a Y : ℤ} (hK : (K : ℤ) = a + M * Y)
    (h : ∀ R : ℤ, ((K % M : ℕ) : ℤ) = a + M * R → ((K % M / M : ℕ) : ℤ) = R) :
    ((K % M : ℕ) : ℤ) = a + M * (Y - ((K / M : ℕ) : ℤ)) ∧ ((K / M : ℕ) : ℤ) = Y := by
  have h1 : ((K % M : ℕ) : ℤ) + M * ((K / M : ℕ) : ℤ) = K := by exact_mod_cast Nat.mod_add_div K M
  have h2 : ((K % M : ℕ) : ℤ) = a + M * (Y - ((K / M : ℕ) : ℤ)) := by linarith
  have h3 := h _ h2
  rw [Nat.mod_div_self, Nat.cast_zero] at h3
  exact ⟨h2, by linarith⟩

theorem dig2_spec {B m : ℕ} (hB : 0 < B) (n : ℕ) (P : List (List ℤ)) (K : ℕ) (R : ℤ)
    (hn : P.length ≤ n) (hm : ∀ p ∈ P, p.length ≤ m) (hp : 2 * l2 P < B)
    (hK : (K : ℤ) = evz2 P (B ^ m) B + (B ^ m) ^ n * R) (hd : dig2 B m n K = true) :
    (∀ p ∈ P, ∀ c ∈ p, 0 ≤ c) ∧ ((K / (B ^ m) ^ n : ℕ) : ℤ) = R := by
  induction n generalizing P K with
  | zero =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
    simpa [evz2] using hK
  | succ n ih =>
    simp only [dig2, Bool.and_eq_true] at hd
    obtain ⟨p, Q, hc, hpm, hl, hQm, hq, he, hs⟩ : ∃ (p : List ℤ) (Q : List (List ℤ)),
        2 * l1 p < B ∧ p.length ≤ m ∧ Q.length ≤ n ∧ (∀ q ∈ Q, q.length ≤ m) ∧ 2 * l2 Q < B ∧
        evz2 P (B ^ m) B = evz1 p B + B ^ m * evz2 Q (B ^ m) B ∧
        (((∀ c ∈ p, 0 ≤ c) ∧ ∀ q ∈ Q, ∀ c ∈ q, 0 ≤ c) → ∀ q ∈ P, ∀ c ∈ q, 0 ≤ c) :=
      match P with
      | [] => ⟨[], [], by simpa [l1] using hB, by simp, by simp, by simp, by simpa [l2] using hB,
          by simp [evz1, evz2], by simp⟩
      | p :: Q => ⟨p, Q, by simp only [l2] at hp; omega, hm p (by simp), by simpa using hn,
          fun q hq => hm q (by simp [hq]), by simp only [l2] at hp; omega, rfl,
          fun h => by simpa using h⟩
    obtain ⟨h1, h2⟩ := block_step (M := B ^ m) (K := K) (a := evz1 p B)
      (Y := evz2 Q (B ^ m) B + (B ^ m) ^ n * R) (by rw [hK, he]; push_cast; ring)
      (fun R' hR => (dig1_spec hB m p _ R' hpm hc (by push_cast at hR ⊢; exact hR) hd.1).2)
    have h3 := (dig1_spec hB m p _ _ hpm hc (by push_cast at h1 ⊢; exact h1) hd.1).1
    obtain ⟨h4, h5⟩ := ih Q _ hl hQm hq h2 hd.2
    exact ⟨hs ⟨h3, h4⟩, by rwa [pow_succ' (B ^ m), ← Nat.div_div_eq_div_mul]⟩

theorem dig3_spec {B m k : ℕ} (hB : 0 < B) (n : ℕ) (P : List (List (List ℤ))) (K : ℕ) (R : ℤ)
    (hn : P.length ≤ n) (hk : ∀ p ∈ P, p.length ≤ k) (hm : ∀ p ∈ P, ∀ q ∈ p, q.length ≤ m)
    (hp : 2 * l3 P < B)
    (hK : (K : ℤ) = evz3 P ((B ^ m) ^ k) (B ^ m) B + ((B ^ m) ^ k) ^ n * R)
    (hd : dig3 B m k n K = true) : ∀ p ∈ P, ∀ q ∈ p, ∀ c ∈ q, 0 ≤ c := by
  induction n generalizing P K with
  | zero =>
    obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
    simp
  | succ n ih =>
    simp only [dig3, Bool.and_eq_true] at hd
    cases P with
    | nil => simp
    | cons p Q =>
      simp only [l3] at hp
      have hpk := hk p (by simp)
      have hpm := hm p (by simp)
      obtain ⟨h1, h2⟩ := block_step (M := (B ^ m) ^ k) (K := K) (a := evz2 p (B ^ m) B)
        (Y := evz3 Q ((B ^ m) ^ k) (B ^ m) B + ((B ^ m) ^ k) ^ n * R)
        (by rw [hK, evz3]; push_cast; ring)
        (fun R' hR => (dig2_spec hB k p _ R' hpk hpm (by omega)
          (by push_cast at hR ⊢; exact hR) hd.1).2)
      have h3 := (dig2_spec hB k p _ _ hpk hpm (by omega) (by push_cast at h1 ⊢; exact h1) hd.1).1
      have h4 := ih Q _ (by simpa using hn) (fun q hq => hk q (by simp [hq]))
        (fun q hq => hm q (by simp [hq])) (by omega) h2 hd.2
      simpa using ⟨h3, h4⟩

/-! ### Size of sums and products -/

theorem l1_add (p q : List ℤ) : l1 (add1 p q) ≤ l1 p + l1 q := by
  induction p generalizing q with
  | nil => simp [add1, l1]
  | cons c p ih =>
    cases q with
    | nil => simp [add1, l1]
    | cons d q =>
      have := ih q
      have := Int.natAbs_add_le c d
      simp only [add1, l1]
      omega

theorem l1_smul (k : ℤ) (p : List ℤ) : l1 (smul1 k p) = k.natAbs * l1 p := by
  induction p with
  | nil => simp [smul1, l1]
  | cons c p ih => simp only [smul1, l1, ih, Int.natAbs_mul]; ring

theorem l1_mul (p q : List ℤ) : l1 (mul1 p q) ≤ l1 p * l1 q := by
  induction p with
  | nil => simp [mul1, l1]
  | cons c p ih =>
    refine (l1_add _ _).trans ?_
    simp only [l1, l1_smul, Int.natAbs_zero, add_mul]
    omega

theorem l2_add (P Q : List (List ℤ)) : l2 (add2 P Q) ≤ l2 P + l2 Q := by
  induction P generalizing Q with
  | nil => simp [add2, l2]
  | cons p P ih =>
    cases Q with
    | nil => simp [add2, l2]
    | cons q Q =>
      have := ih Q
      have := l1_add p q
      simp only [add2, l2]
      omega

theorem l2_smul (p : List ℤ) (Q : List (List ℤ)) : l2 (smul2 p Q) ≤ l1 p * l2 Q := by
  induction Q with
  | nil => simp [smul2, l2]
  | cons q Q ih =>
    have := l1_mul p q
    simp only [smul2, l2, mul_add]
    omega

theorem l2_mul (P Q : List (List ℤ)) : l2 (mul2 P Q) ≤ l2 P * l2 Q := by
  induction P with
  | nil => simp [mul2, l2]
  | cons p P ih =>
    have := l2_smul p Q
    refine (l2_add _ _).trans ?_
    simp only [l2, l1, add_mul]
    omega

/-- Every row has length at most `b + 1`, and there are at most `a + 1` rows. -/
def Size2 (a b : ℕ) (P : List (List ℤ)) : Prop := P.length ≤ a + 1 ∧ ∀ p ∈ P, p.length ≤ b + 1

theorem length_add1 (p q : List ℤ) : (add1 p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add1]
  | cons c p ih =>
    cases q with
    | nil => simp [add1]
    | cons d q =>
      have := ih q
      simp only [add1, List.length_cons]
      omega

theorem length_smul1 (k : ℤ) (p : List ℤ) : (smul1 k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [smul1, ih]

theorem length_mul1 {a b : ℕ} {p q : List ℤ} (hp : p.length ≤ a + 1) (hq : q.length ≤ b + 1) :
    (mul1 p q).length ≤ a + b + 1 := by
  induction p generalizing a with
  | nil => simp [mul1]
  | cons c p ih =>
    have h1 := length_add1 (smul1 c q) (0 :: mul1 p q)
    rw [length_smul1, List.length_cons] at h1
    rw [List.length_cons] at hp
    have h2 : (mul1 p q).length ≤ a + b := by
      cases a with
      | zero =>
        obtain rfl : p = [] := List.length_eq_zero_iff.1 (by omega)
        simp [mul1]
      | succ a =>
        have := ih (a := a) (by omega)
        omega
    simp only [mul1]
    omega

theorem Size2.mono {a b a' b' : ℕ} {P : List (List ℤ)} (h : Size2 a b P) (ha : a ≤ a')
    (hb : b ≤ b') : Size2 a' b' P :=
  ⟨h.1.trans (by omega), fun p hp => (h.2 p hp).trans (by omega)⟩

theorem Size2.add {a b : ℕ} {P Q : List (List ℤ)} (hP : Size2 a b P) (hQ : Size2 a b Q) :
    Size2 a b (add2 P Q) := by
  induction P generalizing a Q with
  | nil => exact hQ
  | cons p P ih =>
    cases Q with
    | nil => exact hP
    | cons q Q =>
      obtain ⟨h1, h2⟩ := hP
      obtain ⟨h3, h4⟩ := hQ
      rw [List.length_cons] at h1 h3
      have h5 := length_add1 p q
      have h6 := h2 p (by simp)
      have h7 := h4 q (by simp)
      cases a with
      | zero =>
        obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
        obtain rfl : Q = [] := List.length_eq_zero_iff.1 (by omega)
        refine ⟨by simp [add2], fun r hr => ?_⟩
        simp only [add2, List.mem_singleton] at hr
        subst hr
        omega
      | succ a =>
        have h8 := ih (a := a) ⟨by omega, fun r hr => h2 r (by simp [hr])⟩
          (Q := Q) ⟨by omega, fun r hr => h4 r (by simp [hr])⟩
        refine ⟨by simpa [add2] using h8.1, fun r hr => ?_⟩
        simp only [add2, List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact h8.2 r hr

theorem size2_smul {a b b' : ℕ} {p : List ℤ} {Q : List (List ℤ)} (hp : p.length ≤ b + 1)
    (hQ : Size2 a b' Q) : Size2 a (b + b') (smul2 p Q) := by
  have h1 : ∀ Q : List (List ℤ), (smul2 p Q).length = Q.length := fun Q => by
    induction Q with
    | nil => rfl
    | cons q Q ih => simp [smul2, ih]
  refine ⟨(h1 Q).le.trans hQ.1, ?_⟩
  have h2 := hQ.2
  clear hQ
  induction Q with
  | nil => simp [smul2]
  | cons q Q ih =>
    intro r hr
    simp only [smul2, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact length_mul1 hp (h2 q (by simp))
    · exact ih (fun r hr => h2 r (by simp [hr])) r hr

theorem Size2.mul {a b a' b' : ℕ} {P Q : List (List ℤ)} (hP : Size2 a b P) (hQ : Size2 a' b' Q) :
    Size2 (a + a') (b + b') (mul2 P Q) := by
  induction P generalizing a with
  | nil => exact ⟨by simp [mul2], by simp [mul2]⟩
  | cons p P ih =>
    have h1 := size2_smul (hP.2 p (by simp)) hQ
    refine (h1.mono (by omega) le_rfl).add ?_
    have hl := hP.1
    rw [List.length_cons] at hl
    cases a with
    | zero =>
      obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
      exact ⟨by simp [mul2], by simp [mul2]⟩
    | succ a =>
      have h2 := ih (a := a) ⟨by omega, fun r hr => hP.2 r (by simp [hr])⟩
      refine ⟨by have := h2.1; rw [List.length_cons]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · simp
      · exact h2.2 r hr

/-! ### Three variables -/

/-- Value of a polynomial in `w` whose coefficients are polynomials in `x` and `y`. -/
def eval3 : List (List (List ℤ)) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | P :: Q, w, x, y => eval2 P x y + w * eval3 Q w x y

def add3 : List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ))
  | [], Q => Q
  | p :: P, [] => p :: P
  | p :: P, q :: Q => add2 p q :: add3 P Q

def smul3 (p : List (List ℤ)) : List (List (List ℤ)) → List (List (List ℤ))
  | [] => []
  | q :: Q => mul2 p q :: smul3 p Q

def mul3 : List (List (List ℤ)) → List (List (List ℤ)) → List (List (List ℤ))
  | [], _ => []
  | p :: P, Q => add3 (smul3 p Q) ([] :: mul3 P Q)

theorem eval3_add (P Q : List (List (List ℤ))) (w x y : ℝ) :
    eval3 (add3 P Q) w x y = eval3 P w x y + eval3 Q w x y := by
  induction P generalizing Q with
  | nil => simp [add3, eval3]
  | cons p P ih =>
    cases Q with
    | nil => simp [add3, eval3]
    | cons q Q => simp only [add3, eval3, ih, eval2_add]; ring

theorem eval3_smul (p : List (List ℤ)) (Q : List (List (List ℤ))) (w x y : ℝ) :
    eval3 (smul3 p Q) w x y = eval2 p x y * eval3 Q w x y := by
  induction Q with
  | nil => simp [smul3, eval3]
  | cons q Q ih => simp only [smul3, eval3, ih, eval2_mul]; ring

theorem eval3_mul (P Q : List (List (List ℤ))) (w x y : ℝ) :
    eval3 (mul3 P Q) w x y = eval3 P w x y * eval3 Q w x y := by
  induction P with
  | nil => simp [mul3, eval3]
  | cons p P ih => simp only [mul3, eval3, eval3_add, eval3_smul, ih, eval2]; ring

theorem l3_add (P Q : List (List (List ℤ))) : l3 (add3 P Q) ≤ l3 P + l3 Q := by
  induction P generalizing Q with
  | nil => simp [add3, l3]
  | cons p P ih =>
    cases Q with
    | nil => simp [add3, l3]
    | cons q Q =>
      have := ih Q
      have := l2_add p q
      simp only [add3, l3]
      omega

theorem l3_smul (p : List (List ℤ)) (Q : List (List (List ℤ))) :
    l3 (smul3 p Q) ≤ l2 p * l3 Q := by
  induction Q with
  | nil => simp [smul3, l3]
  | cons q Q ih =>
    have := l2_mul p q
    simp only [smul3, l3, mul_add]
    omega

theorem l3_mul (P Q : List (List (List ℤ))) : l3 (mul3 P Q) ≤ l3 P * l3 Q := by
  induction P with
  | nil => simp [mul3, l3]
  | cons p P ih =>
    have := l3_smul p Q
    refine (l3_add _ _).trans ?_
    simp only [l3, l2, add_mul]
    omega

/-- At most `d + 1` blocks, each of size at most `a`, `b`. -/
def Size3 (d a b : ℕ) (P : List (List (List ℤ))) : Prop :=
  P.length ≤ d + 1 ∧ ∀ p ∈ P, Size2 a b p

theorem Size3.mono {d a b d' a' b' : ℕ} {P : List (List (List ℤ))} (h : Size3 d a b P)
    (hd : d ≤ d') (ha : a ≤ a') (hb : b ≤ b') : Size3 d' a' b' P :=
  ⟨h.1.trans (by omega), fun p hp => (h.2 p hp).mono ha hb⟩

theorem Size3.add {d a b : ℕ} {P Q : List (List (List ℤ))} (hP : Size3 d a b P)
    (hQ : Size3 d a b Q) : Size3 d a b (add3 P Q) := by
  obtain ⟨h1, h2⟩ := hP
  obtain ⟨h3, h4⟩ := hQ
  constructor
  · have : ∀ P Q : List (List (List ℤ)), (add3 P Q).length ≤ max P.length Q.length := by
      intro P
      induction P with
      | nil => simp [add3]
      | cons p P ih =>
        intro Q
        cases Q with
        | nil => simp [add3]
        | cons q Q =>
          have := ih Q
          simp only [add3, List.length_cons]
          omega
    have := this P Q
    omega
  · clear h1 h3
    induction P generalizing Q with
    | nil => exact h4
    | cons p P ih =>
      cases Q with
      | nil => exact h2
      | cons q Q =>
        intro r hr
        simp only [add3, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact (h2 p (by simp)).add (h4 q (by simp))
        · exact ih (fun r hr => h2 r (by simp [hr])) (fun r hr => h4 r (by simp [hr])) r hr

theorem size3_smul {d a b a' b' : ℕ} {p : List (List ℤ)} {Q : List (List (List ℤ))}
    (hp : Size2 a b p) (hQ : Size3 d a' b' Q) : Size3 d (a + a') (b + b') (smul3 p Q) := by
  obtain ⟨h1, h2⟩ := hQ
  have h3 : (smul3 p Q).length = Q.length := by
    clear h1 h2
    induction Q with
    | nil => rfl
    | cons q Q ih => simp [smul3, ih]
  refine ⟨h3.le.trans h1, ?_⟩
  clear h1 h3
  induction Q with
  | nil => simp [smul3]
  | cons q Q ih =>
    intro r hr
    simp only [smul3, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hp.mul (h2 q (by simp))
    · exact ih (fun r hr => h2 r (by simp [hr])) r hr

theorem Size3.mul {d a b d' a' b' : ℕ} {P Q : List (List (List ℤ))} (hP : Size3 d a b P)
    (hQ : Size3 d' a' b' Q) : Size3 (d + d') (a + a') (b + b') (mul3 P Q) := by
  induction P generalizing d with
  | nil => exact ⟨by simp [mul3], by simp [mul3]⟩
  | cons p P ih =>
    have h1 := size3_smul (hP.2 p (by simp)) hQ
    refine (h1.mono (by omega) le_rfl le_rfl).add ?_
    have hl := hP.1
    have h0 : Size2 (a + a') (b + b') [] := ⟨by simp, by simp⟩
    rw [List.length_cons] at hl
    cases d with
    | zero =>
      obtain rfl : P = [] := List.length_eq_zero_iff.1 (by omega)
      exact ⟨by simp [mul3], fun r hr => by
        simp only [mul3, List.mem_singleton] at hr
        exact hr ▸ h0⟩
    | succ d =>
      have h2 := ih (d := d) ⟨by omega, fun r hr => hP.2 r (by simp [hr])⟩
      refine ⟨by have := h2.1; rw [List.length_cons]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h0
      · exact h2.2 r hr

/-- Integer polynomial expressions in three variables. -/
inductive PolyExpr3 where
  | w : PolyExpr3
  | x : PolyExpr3
  | y : PolyExpr3
  | c : ℤ → PolyExpr3
  | add : PolyExpr3 → PolyExpr3 → PolyExpr3
  | mul : PolyExpr3 → PolyExpr3 → PolyExpr3

namespace PolyExpr3

def sum : List PolyExpr3 → PolyExpr3
  | [] => c 0
  | e :: l => add e (sum l)

def pow (e : PolyExpr3) : ℕ → PolyExpr3
  | 0 => c 1
  | n + 1 => mul e (pow e n)

/-- Real value. -/
def val (W X Y : ℝ) : PolyExpr3 → ℝ
  | w => W
  | x => X
  | y => Y
  | c k => k
  | add a b => val W X Y a + val W X Y b
  | mul a b => val W X Y a * val W X Y b

/-- Integer value. -/
def valZ (W X Y : ℤ) : PolyExpr3 → ℤ
  | w => W
  | x => X
  | y => Y
  | c k => k
  | add a b => valZ W X Y a + valZ W X Y b
  | mul a b => valZ W X Y a * valZ W X Y b

/-- Bound for the sum of the absolute values of the coefficients. -/
def norm : PolyExpr3 → ℕ
  | w => 1
  | x => 1
  | y => 1
  | c k => k.natAbs
  | add a b => norm a + norm b
  | mul a b => norm a * norm b

/-- Bounds for the degrees in `w`, `x`, `y`. -/
def degW : PolyExpr3 → ℕ
  | w => 1
  | add a b => max (degW a) (degW b)
  | mul a b => degW a + degW b
  | _ => 0

def degX : PolyExpr3 → ℕ
  | x => 1
  | add a b => max (degX a) (degX b)
  | mul a b => degX a + degX b
  | _ => 0

def degY : PolyExpr3 → ℕ
  | y => 1
  | add a b => max (degY a) (degY b)
  | mul a b => degY a + degY b
  | _ => 0

def coeffs : PolyExpr3 → List (List (List ℤ))
  | w => [[], [[1]]]
  | x => [[[], [1]]]
  | y => [[[0, 1]]]
  | c k => [[[k]]]
  | add a b => add3 (coeffs a) (coeffs b)
  | mul a b => mul3 (coeffs a) (coeffs b)

theorem eval3_coeffs (e : PolyExpr3) (W X Y : ℝ) : eval3 e.coeffs W X Y = e.val W X Y := by
  induction e with
  | w => simp [coeffs, eval3, eval2, eval1, val]
  | x => simp [coeffs, eval3, eval2, eval1, val]
  | y => simp [coeffs, eval3, eval2, eval1, val]
  | c k => simp [coeffs, eval3, eval2, eval1, val]
  | add a b ha hb => rw [coeffs, eval3_add, ha, hb, val]
  | mul a b ha hb => rw [coeffs, eval3_mul, ha, hb, val]

theorem val_pow (e : PolyExpr3) (n : ℕ) (W X Y : ℝ) :
    (e.pow n).val W X Y = e.val W X Y ^ n := by
  induction n with
  | zero => simp [pow, val]
  | succ n ih => rw [pow, val, ih, pow_succ, mul_comm]

theorem val_intCast (e : PolyExpr3) (W X Y : ℤ) :
    e.val (W : ℝ) X Y = ((e.valZ W X Y : ℤ) : ℝ) := by
  induction e <;> simp_all [val, valZ]

theorem l3_coeffs (e : PolyExpr3) : l3 e.coeffs ≤ e.norm := by
  induction e with
  | w => simp [coeffs, l3, l2, l1, norm]
  | x => simp [coeffs, l3, l2, l1, norm]
  | y => simp [coeffs, l3, l2, l1, norm]
  | c k => simp [coeffs, l3, l2, l1, norm]
  | add a b ha hb => exact (l3_add _ _).trans (Nat.add_le_add ha hb)
  | mul a b ha hb => exact (l3_mul _ _).trans (Nat.mul_le_mul ha hb)

theorem size3_coeffs (e : PolyExpr3) : Size3 e.degW e.degX e.degY e.coeffs := by
  induction e with
  | w => simp [coeffs, Size3, Size2, degW, degX, degY]
  | x => simp [coeffs, Size3, Size2, degW, degX, degY]
  | y => simp [coeffs, Size3, Size2, degW, degX, degY]
  | c k => simp [coeffs, Size3, Size2, degW, degX, degY]
  | add a b ha hb =>
    exact (ha.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)).add
      (hb.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
  | mul a b ha hb => exact ha.mul hb

end PolyExpr3

theorem eval1_intCast (p : List ℤ) (y : ℤ) : eval1 p (y : ℝ) = ((evz1 p y : ℤ) : ℝ) := by
  induction p with
  | nil => simp [eval1, evz1]
  | cons c p ih => simp [eval1, evz1, ih]

theorem eval2_intCast (P : List (List ℤ)) (x y : ℤ) :
    eval2 P (x : ℝ) y = ((evz2 P x y : ℤ) : ℝ) := by
  induction P with
  | nil => simp [eval2, evz2]
  | cons p P ih => simp [eval2, evz2, ih, eval1_intCast]

theorem eval3_intCast (P : List (List (List ℤ))) (w x y : ℤ) :
    eval3 P (w : ℝ) x y = ((evz3 P w x y : ℤ) : ℝ) := by
  induction P with
  | nil => simp [eval3, evz3]
  | cons p P ih => simp [eval3, evz3, ih, eval2_intCast]

/-- A natural number is an integer that passes the digit test. -/
def digInt (B m k n : ℕ) : ℤ → Bool
  | Int.ofNat K => dig3 B m k n K
  | Int.negSucc _ => false

/-- All coefficients are nonnegative: degrees below `n`, `k`, `m`, and digits in base `2 ^ b`. -/
def packed (b m k n : ℕ) (e : PolyExpr3) : Bool :=
  Nat.blt (2 * e.norm) (2 ^ b) && Nat.blt e.degY m && Nat.blt e.degX k && Nat.blt e.degW n &&
    digInt (2 ^ b) m k n
      (e.valZ (((2 ^ b) ^ m) ^ k : ℕ) ((2 ^ b) ^ m : ℕ) (2 ^ b : ℕ))

theorem eval1_nonneg {p : List ℤ} (h : ∀ c ∈ p, 0 ≤ c) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ eval1 p y := by
  induction p with
  | nil => exact le_rfl
  | cons c p ih =>
    have h1 : (0 : ℝ) ≤ c := by exact_mod_cast h c (by simp)
    exact add_nonneg h1 (mul_nonneg hy (ih fun d hd => h d (by simp [hd])))

theorem eval2_nonneg {P : List (List ℤ)} (h : ∀ p ∈ P, ∀ c ∈ p, 0 ≤ c) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 0 ≤ eval2 P x y := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    exact add_nonneg (eval1_nonneg (h p (by simp)) hy)
      (mul_nonneg hx (ih fun d hd => h d (by simp [hd])))

theorem eval3_nonneg {P : List (List (List ℤ))} (h : ∀ p ∈ P, ∀ q ∈ p, ∀ c ∈ q, 0 ≤ c)
    {w x y : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ eval3 P w x y := by
  induction P with
  | nil => exact le_rfl
  | cons p P ih =>
    exact add_nonneg (eval2_nonneg (h p (by simp)) hx hy)
      (mul_nonneg hw (ih fun d hd => h d (by simp [hd])))

/-- **Soundness of the packed test.** -/
theorem PolyExpr3.nonneg_of_packed {b m k n : ℕ} {e : PolyExpr3} (h : packed b m k n e = true)
    {W X Y : ℝ} (hW : 0 ≤ W) (hX : 0 ≤ X) (hY : 0 ≤ Y) : 0 ≤ e.val W X Y := by
  simp only [packed, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hs := e.size3_coeffs
  have hl := e.l3_coeffs
  rw [← e.eval3_coeffs]
  have hv : e.valZ (((2 ^ b) ^ m) ^ k : ℕ) ((2 ^ b) ^ m : ℕ) (2 ^ b : ℕ)
      = evz3 e.coeffs (((2 ^ b) ^ m) ^ k : ℕ) ((2 ^ b) ^ m : ℕ) (2 ^ b : ℕ) := by
    have := e.eval3_coeffs ((((2 ^ b) ^ m) ^ k : ℕ) : ℤ) (((2 ^ b) ^ m : ℕ) : ℤ) ((2 ^ b : ℕ) : ℤ)
    rw [eval3_intCast, e.val_intCast] at this
    exact_mod_cast this.symm
  generalize hK : e.valZ (((2 ^ b) ^ m) ^ k : ℕ) ((2 ^ b) ^ m : ℕ) (2 ^ b : ℕ) = K at *
  cases K with
  | negSucc K => simp [digInt] at h5
  | ofNat K =>
    refine eval3_nonneg (dig3_spec (B := 2 ^ b) (m := m) (k := k) (by positivity) n e.coeffs K 0
      (by have := hs.1; omega) (fun p hp => by have := (hs.2 p hp).1; omega)
      (fun p hp q hq => by have := (hs.2 p hp).2 q hq; omega) (by omega) ?_ h5) hW hX hY
    rw [mul_zero, add_zero]
    push_cast at hv ⊢
    exact hv

end Penrose.PolyCheck

end
