/-
Copyright (c) 2027 Monodeep Mukherjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Monodeep Mukherjee
-/
module

public import PenroseInequality.PolyPack
public import PenroseInequality.CloserHoles

/-!
# A kernel test for the mean of a polynomial over the sphere

Let `e` be a polynomial in `w`, `x`, `y`. Put `w = ⟪u, ω⟫` for a fixed unit vector `u` and
integrate over `ω` in the unit sphere: `w ^ k` has mean `1 / (k + 1)` for even `k` and `0` for
odd `k`. What remains is a polynomial in `x` and `y`. `meanPacked` checks that all its
coefficients are nonnegative, and `integral_nonneg_of_meanPacked` draws the conclusion.

The value of `e` at powers of two is a single integer. The coefficient of each power of `w` is a
block of its binary digits, with sign, and is read off by division with remainder.
-/

@[expose] public section

namespace Penrose.PolyCheck

open Real MeasureTheory Set Metric
open scoped RealInnerProductSpace

/-! ### Weighted sums of the blocks -/

/-- Multiply a polynomial in two variables by an integer. -/
def scale2 (k : ℤ) (P : List (List ℤ)) : List (List ℤ) := P.map (smul1 k)

/-- `∑ f (k + j) P_j` -/
def wsum (f : ℕ → ℤ) : ℕ → List (List (List ℤ)) → List (List ℤ)
  | _, [] => []
  | k, p :: P => add2 (scale2 (f k) p) (wsum f (k + 1) P)

theorem eval2_scale (k : ℤ) (P : List (List ℤ)) (x y : ℝ) :
    eval2 (scale2 k P) x y = k * eval2 P x y := by
  induction P with
  | nil => simp [scale2, eval2]
  | cons p P ih =>
    have : scale2 k (p :: P) = smul1 k p :: scale2 k P := rfl
    rw [this, eval2, eval2, ih, eval1_smul]
    ring

theorem l2_scale (k : ℤ) (P : List (List ℤ)) : l2 (scale2 k P) = k.natAbs * l2 P := by
  induction P with
  | nil => simp [scale2, l2]
  | cons p P ih =>
    have : scale2 k (p :: P) = smul1 k p :: scale2 k P := rfl
    rw [this, l2, l2, ih, l1_smul]
    ring

theorem size2_scale {a b : ℕ} (k : ℤ) {P : List (List ℤ)} (h : Size2 a b P) :
    Size2 a b (scale2 k P) := by
  refine ⟨by rw [scale2, List.length_map]; exact h.1, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [length_smul1]
  exact h.2 q hq

theorem l2_wsum {f : ℕ → ℤ} {L : ℕ} (hf : ∀ k, (f k).natAbs ≤ L) (k : ℕ)
    (P : List (List (List ℤ))) : l2 (wsum f k P) ≤ L * l3 P := by
  induction P generalizing k with
  | nil => simp [wsum, l2]
  | cons p P ih =>
    rw [wsum, l3, mul_add]
    refine (l2_add _ _).trans (Nat.add_le_add ?_ (ih _))
    rw [l2_scale]
    exact Nat.mul_le_mul_right _ (hf k)

theorem size2_wsum {a b : ℕ} (f : ℕ → ℤ) (k : ℕ) {P : List (List (List ℤ))}
    (h : ∀ p ∈ P, Size2 a b p) : Size2 a b (wsum f k P) := by
  induction P generalizing k with
  | nil => exact ⟨by simp [wsum], by simp [wsum]⟩
  | cons p P ih =>
    exact (size2_scale _ (h p (by simp))).add (ih _ fun q hq => h q (by simp [hq]))

theorem evz2_add_scale (k : ℤ) (P Q : List (List ℤ)) (x y : ℤ) :
    evz2 (add2 (scale2 k P) Q) x y = k * evz2 P x y + evz2 Q x y := by
  have h := eval2_add (scale2 k P) Q (x : ℝ) y
  rw [eval2_scale, eval2_intCast, eval2_intCast, eval2_intCast] at h
  exact_mod_cast h

/-! ### Size of the blocks -/

theorem natAbs_evz1_le {Y n : ℕ} (hY : 1 ≤ Y) (p : List ℤ) (hp : p.length ≤ n + 1) :
    (evz1 p Y).natAbs ≤ l1 p * Y ^ n := by
  induction p generalizing n with
  | nil => simp [evz1]
  | cons c p ih =>
    have h1 : 1 ≤ Y ^ n := Nat.one_le_pow _ _ hY
    rw [evz1, l1, add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) ?_)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    cases n with
    | zero =>
      obtain rfl : p = [] := List.length_eq_zero_iff.1 (by simpa using hp)
      simp [evz1]
    | succ n =>
      calc Y * (evz1 p Y).natAbs ≤ Y * (l1 p * Y ^ n) :=
            Nat.mul_le_mul_left _ (ih (by simpa using hp))
        _ = _ := by ring

theorem natAbs_evz2_le {X Y a n : ℕ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (P : List (List ℤ))
    (hP : P.length ≤ a + 1) (hp : ∀ p ∈ P, p.length ≤ n + 1) :
    (evz2 P X Y).natAbs ≤ l2 P * (X ^ a * Y ^ n) := by
  induction P generalizing a with
  | nil => simp [evz2]
  | cons p P ih =>
    have h1 : 1 ≤ X ^ a := Nat.one_le_pow _ _ hX
    rw [evz2, l2, add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (natAbs_evz1_le hY p (hp p (by simp))).trans (Nat.mul_le_mul_left _ ?_)
      exact Nat.le_mul_of_pos_left _ h1
    · rw [Int.natAbs_mul, Int.natAbs_natCast]
      cases a with
      | zero =>
        obtain rfl : P = [] := List.length_eq_zero_iff.1 (by simpa using hP)
        simp [evz2]
      | succ a =>
        calc X * (evz2 P X Y).natAbs ≤ X * (l2 P * (X ^ a * Y ^ n)) :=
              Nat.mul_le_mul_left _ (ih (by simpa using hP) fun q hq => hp q (by simp [hq]))
          _ = _ := by ring

theorem two_natAbs_evz2_lt {B m k : ℕ} (hB : 1 ≤ B) {P : List (List ℤ)} (hl : 2 * l2 P < B)
    {a n : ℕ} (hP : Size2 a n P) (ha : a < k) (hn : n < m) :
    2 * (evz2 P ((B ^ m : ℕ) : ℤ) B).natAbs < (B ^ m) ^ k := by
  have hM : 1 ≤ B ^ m := Nat.one_le_pow _ _ hB
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h := natAbs_evz2_le (a := k) (n := m) hM hB P (by have := hP.1; omega)
    fun p hp => by have := hP.2 p hp; omega
  have h1 : 0 < (B ^ (m + 1)) ^ k * B ^ m := by positivity
  calc 2 * (evz2 P ((B ^ (m + 1) : ℕ) : ℤ) B).natAbs
      ≤ 2 * l2 P * ((B ^ (m + 1)) ^ k * B ^ m) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ < B * ((B ^ (m + 1)) ^ k * B ^ m) := Nat.mul_lt_mul_of_pos_right hl h1
    _ = _ := by ring

/-! ### Reading the blocks -/

/-- The weighted sum of the lowest `n` signed blocks of `K`, in base `2 h`. -/
def blockSum (f : ℕ → ℤ) (h : ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, _ => 0
  | n + 1, k, K => f k * ((K + h) % (2 * h) - h) + blockSum f h n (k + 1) ((K + h) / (2 * h))

theorem blockSum_zero (f : ℕ → ℤ) {h : ℤ} (hh : 0 < h) (n k : ℕ) : blockSum f h n k 0 = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [blockSum, zero_add, Int.emod_eq_of_lt hh.le (by omega),
      Int.ediv_eq_zero_of_lt hh.le (by omega), ih, sub_self, mul_zero, add_zero]

theorem blockSum_spec (f : ℕ → ℤ) {h : ℤ} {x y : ℤ} (hh : 0 < h) (n k : ℕ)
    (P : List (List (List ℤ))) (hn : P.length ≤ n)
    (hp : ∀ p ∈ P, ((evz2 p x y).natAbs : ℤ) < h) :
    blockSum f h n k (evz3 P (2 * h) x y) = evz2 (wsum f k P) x y := by
  induction P generalizing n k with
  | nil => rw [evz3, blockSum_zero f hh, wsum, evz2]
  | cons p P ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by simp only [List.length_cons] at hn; omega⟩
    have h1 := hp p (by simp)
    have h2 : evz3 (p :: P) (2 * h) x y + h
        = (evz2 p x y + h) + 2 * h * evz3 P (2 * h) x y := by rw [evz3]; ring
    have h3 : 0 ≤ evz2 p x y + h := by omega
    have h4 : evz2 p x y + h < 2 * h := by omega
    rw [blockSum, h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4,
      Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h3 h4, zero_add,
      ih n (k + 1) (by simpa using hn) (fun q hq => hp q (by simp [hq])), wsum, evz2_add_scale,
      add_sub_cancel_right]

/-! ### The test -/

/-- `L` times the mean of `w ^ k` over the sphere. -/
def moment (L k : ℕ) : ℤ := if k % 2 = 0 then ((L / (k + 1) : ℕ) : ℤ) else 0

theorem natAbs_moment_le (L k : ℕ) : (moment L k).natAbs ≤ L := by
  rw [moment]
  split_ifs
  · rw [Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  · simp

/-- All coefficients of `L` times the mean over the sphere are nonnegative. -/
def meanPacked (b m k n L : ℕ) (e : PolyExpr3) : Bool :=
  Nat.blt 0 L && Nat.blt (2 * (L * e.norm)) (2 ^ b) && Nat.blt e.degY m && Nat.blt e.degX k &&
    Nat.blt e.degW n && Nat.beq (2 * (((2 ^ b) ^ m) ^ k / 2)) (((2 ^ b) ^ m) ^ k) &&
    (List.range n).all (fun j => Nat.beq (j % 2) 1 || Nat.beq (L / (j + 1) * (j + 1)) L) &&
    digInt (2 ^ b) m k 1 (blockSum (moment L) ((((2 ^ b) ^ m) ^ k / 2 : ℕ) : ℤ) n 0
      (e.valZ (((2 ^ b) ^ m) ^ k : ℕ) ((2 ^ b) ^ m : ℕ) (2 ^ b : ℕ)))

theorem continuous_eval3 {T : Type*} [TopologicalSpace T] (P : List (List (List ℤ))) (X Y : ℝ)
    {g : T → ℝ} (hg : Continuous g) : Continuous fun ω => eval3 P (g ω) X Y := by
  induction P with
  | nil => exact continuous_const
  | cons p P ih => exact continuous_const.add (hg.mul ih)

theorem sphere_moment {u : E3} (hu : ‖u‖ = 1) {L k : ℕ}
    (h : k % 2 = 1 ∨ L / (k + 1) * (k + 1) = L) :
    (L : ℝ) * ∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ k ∂(volume : Measure E3).toSphere
      = 4 * π * moment L k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h1 := h.resolve_left (by omega)
    rw [sphere_even_moment hu, moment, ite_eq_left (by omega)]
    have h2 : ((L / (2 * j + 1) : ℕ) : ℝ) * (2 * j + 1) = L := by exact_mod_cast h1
    have h3 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    rw [Int.cast_natCast]
    nth_rw 1 [← h2]
    field_simp
  · rw [sphere_odd_moment hu, moment, ite_eq_right (by omega)]
    simp

theorem integral_eval3 {u : E3} (hu : ‖u‖ = 1) {L : ℕ} (X Y : ℝ) (P : List (List (List ℤ)))
    (k : ℕ) (h : ∀ j < P.length, (k + j) % 2 = 1 ∨ L / (k + j + 1) * (k + j + 1) = L) :
    (L : ℝ) * ∫ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ k * eval3 P ⟪u, (ω : E3)⟫ X Y
      ∂(volume : Measure E3).toSphere = 4 * π * eval2 (wsum (moment L) k P) X Y := by
  induction P generalizing k with
  | nil => simp [eval3, wsum, eval2]
  | cons p P ih =>
    have hi : ∀ g : sphere (0 : E3) 1 → ℝ, Continuous g →
        Integrable g (volume : Measure E3).toSphere := fun g hg =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : ∀ ω : sphere (0 : E3) 1, ⟪u, (ω : E3)⟫ ^ k * eval3 (p :: P) ⟪u, (ω : E3)⟫ X Y
        = eval2 p X Y * ⟪u, (ω : E3)⟫ ^ k
          + ⟪u, (ω : E3)⟫ ^ (k + 1) * eval3 P ⟪u, (ω : E3)⟫ X Y := fun ω => by
      rw [eval3]
      ring
    have hc : Continuous fun ω : sphere (0 : E3) 1 =>
        ⟪u, (ω : E3)⟫ ^ (k + 1) * eval3 P ⟪u, (ω : E3)⟫ X Y :=
      Continuous.mul (by fun_prop) (continuous_eval3 P X Y (by fun_prop))
    have h1 := ih (k + 1) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rwa [show k + 1 + j = k + (j + 1) by ring]
    have h0 := sphere_moment hu (h 0 (by simp))
    rw [add_zero] at h0
    simp_rw [hsplit]
    rw [integral_add (hi _ (by fun_prop)) (hi _ hc), integral_const_mul, mul_add, h1, wsum,
      eval2_add, eval2_scale, mul_left_comm, h0]
    ring

/-- **Soundness.** -/
theorem integral_nonneg_of_meanPacked {b m k n L : ℕ} {e : PolyExpr3}
    (h : meanPacked b m k n L e = true) {u : E3} (hu : ‖u‖ = 1) {X Y : ℝ} (hX : 0 ≤ X)
    (hY : 0 ≤ Y) :
    0 ≤ ∫ ω : sphere (0 : E3) 1, e.val ⟪u, (ω : E3)⟫ X Y ∂(volume : Measure E3).toSphere := by
  simp only [meanPacked, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hL, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  set B := 2 ^ b with hB
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hs := e.size3_coeffs
  have hl := e.l3_coeffs
  have hlen : e.coeffs.length ≤ n := by have := hs.1; omega
  have hpos : 0 < (B ^ m) ^ k / 2 := by
    have : 0 < (B ^ m) ^ k := by positivity
    omega
  have hl3 : ∀ P : List (List (List ℤ)), ∀ p ∈ P, l2 p ≤ l3 P := by
    intro P
    induction P with
    | nil => simp
    | cons q P ih =>
      intro p hp
      rw [l3]
      rcases List.mem_cons.1 hp with rfl | hp
      · omega
      · have := ih p hp
        omega
  have hLn : 2 * e.norm < B := by
    have : e.norm ≤ L * e.norm := Nat.le_mul_of_pos_left _ hL
    omega
  have hb : ∀ p ∈ e.coeffs, ((evz2 p ((B ^ m : ℕ) : ℤ) (B : ℤ)).natAbs : ℤ)
      < (((B ^ m) ^ k / 2 : ℕ) : ℤ) := fun p hp => by
    have := two_natAbs_evz2_lt hB1 (m := m) (k := k)
      (by have := hl3 _ p hp; omega) (hs.2 p hp) h3 h2
    omega
  have hv : e.valZ (((B ^ m) ^ k : ℕ) : ℤ) ((B ^ m : ℕ) : ℤ) (B : ℤ)
      = evz3 e.coeffs (2 * (((B ^ m) ^ k / 2 : ℕ) : ℤ)) ((B ^ m : ℕ) : ℤ) (B : ℤ) := by
    have h8 := e.eval3_coeffs ((((B ^ m) ^ k : ℕ) : ℤ) : ℝ) (((B ^ m : ℕ) : ℤ) : ℝ) ((B : ℤ) : ℝ)
    rw [eval3_intCast, e.val_intCast] at h8
    have h9 : (2 * (((B ^ m) ^ k / 2 : ℕ) : ℤ)) = (((B ^ m) ^ k : ℕ) : ℤ) := by exact_mod_cast h5
    rw [h9]
    exact_mod_cast h8.symm
  rw [hv, blockSum_spec _ (by exact_mod_cast hpos) n 0 _ hlen hb] at h7
  set G := wsum (moment L) 0 e.coeffs with hG
  have hGs : Size2 e.degX e.degY G := size2_wsum _ _ hs.2
  have hGl : 2 * l2 G < B := by
    have h8 : l2 G ≤ L * l3 e.coeffs := l2_wsum (natAbs_moment_le L) 0 e.coeffs
    have h9 : L * l3 e.coeffs ≤ L * e.norm := Nat.mul_le_mul_left _ hl
    omega
  have hG0 : ∀ p ∈ G, ∀ c ∈ p, 0 ≤ c := by
    generalize hK : evz2 G ((B ^ m : ℕ) : ℤ) (B : ℤ) = K at h7
    cases K with
    | negSucc K => simp [digInt] at h7
    | ofNat K =>
      refine dig3_spec (B := B) (m := m) (k := k) (by omega) 1 [G] K 0 (by simp) ?_ ?_ ?_ ?_ h7 G
        (by simp)
      · simp only [List.mem_singleton, forall_eq]
        have := hGs.1
        omega
      · simp only [List.mem_singleton, forall_eq]
        intro q hq
        have := hGs.2 q hq
        omega
      · simpa [l3] using hGl
      · simp only [evz3, mul_zero, add_zero]
        push_cast at hK
        exact hK.symm
  have h10 := integral_eval3 hu (L := L) X Y e.coeffs 0 fun j hj => by
    rw [zero_add]
    exact h6 j (by omega)
  have h11 : 0 ≤ 4 * π * eval2 G X Y := mul_nonneg (by positivity) (eval2_nonneg hG0 hX hY)
  rw [← h10] at h11
  have h12 := nonneg_of_mul_nonneg_right h11 (by exact_mod_cast hL)
  simpa only [pow_zero, one_mul, e.eval3_coeffs] using h12

end Penrose.PolyCheck

end
