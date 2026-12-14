import OMAStatements.S_oeis_a188819
import Mathlib

open OMA.S_oeis_a188819
lemma al : allowed 0 = {0} ∧ allowed 1 = {0} ∧ allowed 4 = {0} ∧ allowed 2 = {0, 1, 4, 5} ∧ allowed 3 = {0, 1, 4, 5} ∧ allowed 6 = {0, 1, 4, 5} ∧ allowed 5 = {0, 2} ∧ allowed 7 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide


def F2 (n : ℕ) : ℤ := 2 * n + 1 + (n % 2 : ℕ)
def F5 (n : ℕ) : ℤ := 2 * n + 1 - (n % 2 : ℕ)
def F7 (n : ℕ) : ℤ := 4 * n ^ 2 + 4 * n + 1 - (n % 2 : ℕ)

lemma cl (n : ℕ) : continuations n 0 = 1 ∧ continuations n 1 = 1 ∧ continuations n 4 = 1 ∧
    continuations n 2 = F2 n ∧ continuations n 3 = F2 n ∧ continuations n 6 = F2 n ∧
    continuations n 5 = F5 n ∧ continuations n 7 = F7 n := by
  induction n with
  | zero => simp [continuations, F2, F5, F7]
  | succ n ih =>
    obtain ⟨h0, h1, h4, h2, h3, h6, h5, h7⟩ := ih
    obtain ⟨a0, a1, a4, a2, a3, a6, a5, a7⟩ := al
    have hp : (n + 1) % 2 = 1 - n % 2 := by omega
    have hb : n % 2 ≤ 1 := by omega
    simp only [continuations, a0, a1, a4, a2, a3, a6, a5, a7]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
    rw [h0, h1, h4, h2, h3, h6, h5, h7]
    simp only [F2, F5, F7, hp]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> norm_num <;> ring_nf <;> simp

lemma arr (n : ℕ) (hn : 0 < n) : arrays n = 4 * (n : ℤ) ^ 2 + 4 * n + 1 - (n % 2 : ℕ) := by
  rw [arrays, if_neg hn.ne']; exact (cl n).2.2.2.2.2.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a188819.main := by
  refine ⟨fun n hn he => ?_, fun n hn ho => ?_, fun n => ?_⟩
  · rw [arr n hn, Nat.even_iff.mp he]; push_cast; ring
  · rw [arr n hn, Nat.odd_iff.mp ho]; push_cast; ring
  · rcases Nat.lt_or_ge n 5 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      simp only [delayed, numerator, show 1 ≤ k + 5 by omega, show 3 ≤ k + 5 by omega,
        show 4 ≤ k + 5 by omega, if_true, Nat.reduceSubDiff, arr _ (by omega : 0 < k + 5),
        arr _ (by omega : 0 < k + 4), arr _ (by omega : 0 < k + 2), arr _ (by omega : 0 < k + 1)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h] <;> push_cast <;> ring

