import OMAReductions.R_oeis_a281146_R1
import Mathlib

-- Step oeis-a281146.R1.H2

namespace OMA.A281146H2
open OMA.S_oeis_a281146

def G (n : ℕ) (x y : ℤ) : Bool := decide ((n : ℤ) < |x| + |y| ∨ ((|x| + |y|) % 2 = 0 ∧ |x| + |y| + 2 ≤ n))

lemma rule (c a b d e : Bool) : Nat.testBit 515 (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat))
   = ((!a && !b && !d && !e) || (c && a && b && d && e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

set_option maxHeartbeats 4000000 in
theorem s1 (x y : ℤ) : state 1 x y = decide (|x| + |y| ≠ 1) := by
  rw [state, rule]
  simp only [state]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> simp only [hx, hy] <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)

set_option maxHeartbeats 4000000 in
theorem s2 (x y : ℤ) : state 2 x y = G 2 x y := by
  rw [state, rule]
  simp only [s1, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

set_option maxHeartbeats 4000000 in
theorem step (n : ℕ) (ih : ∀ x y, state n x y = G n x y) (hn : 2 ≤ n) (x y : ℤ) :
    state (n+1) x y = G (n+1) x y := by
  rw [state, rule]
  simp only [ih, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

theorem stateG (n : ℕ) (hn : 2 ≤ n) : ∀ x y, state n x y = G n x y := by
  induction n, hn using Nat.le_induction with
  | base => exact s2
  | succ n hn ih => exact step n ih hn

def h (k : ℕ) : ℤ := if k % 2 = 1 ∧ 3 ≤ k then 10 ^ k else 0

theorem a_eq (n : ℕ) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    a n = ∑ k ∈ Finset.range (n + 1), h k := by
  unfold a
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [stateG n (by omega), show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  unfold h G
  by_cases hc : k % 2 = 1 ∧ 3 ≤ k
  · rw [if_pos hc]
    have : ((n : ℤ) < |((n - k : ℕ) : ℤ)| + |(0:ℤ)| ∨ ((|((n - k : ℕ) : ℤ)| + |(0:ℤ)|) % 2 = 0 ∧
        |((n - k : ℕ) : ℤ)| + |(0:ℤ)| + 2 ≤ (n : ℤ))) := by
      right; rw [abs_of_nonneg (by positivity), abs_zero]; push_cast [Nat.cast_sub (show k ≤ n by omega)]; omega
    rw [decide_eq_true this]; simp
  · rw [if_neg hc]
    have : ¬ ((n : ℤ) < |((n - k : ℕ) : ℤ)| + |(0:ℤ)| ∨ ((|((n - k : ℕ) : ℤ)| + |(0:ℤ)|) % 2 = 0 ∧
        |((n - k : ℕ) : ℤ)| + |(0:ℤ)| + 2 ≤ (n : ℤ))) := by
      rw [abs_of_nonneg (by positivity), abs_zero]; push_cast [Nat.cast_sub (show k ≤ n by omega)]; omega
    rw [decide_eq_false this]; simp

theorem sumS (m : ℕ) : 99 * ∑ k ∈ Finset.range (2 * m + 4), h k = 100 * (10 ^ (2 * m + 3) - 10) := by
  induction m with
  | zero => simp [Finset.sum_range_succ, h]
  | succ m ih =>
    rw [show 2 * (m + 1) + 4 = 2 * m + 4 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, mul_add, ih]
    have h1 : h (2 * m + 4) = 0 := by unfold h; rw [if_neg]; omega
    have h2 : h (2 * m + 4 + 1) = 10 ^ (2 * m + 5) := by unfold h; rw [if_pos (by omega)]
    rw [h1, h2, show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
    ring

end OMA.A281146H2

open OMA.A281146H2 in
theorem OMA.solution : OMA.R_oeis_a281146_R1.H2 := by
  intro n hn hodd
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by omega⟩
  have key := sumS m
  rw [show 2 * m + 4 = 2 * m + 3 + 1 by ring, ← a_eq _ (by omega) hodd] at key
  rw [eq_div_iff (by norm_num)]
  have : ((99 * OMA.S_oeis_a281146.a (2 * m + 3) : ℤ) : ℚ) = ((100 * (10 ^ (2 * m + 3) - 10) : ℤ) : ℚ) := by
    rw [key]
  push_cast at this
  linarith
