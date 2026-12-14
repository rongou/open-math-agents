import OMAStatements.S_oeis_a081124
import Mathlib
open Finset Nat

namespace OMA.Helpers

open OMA.S_oeis_a081124

theorem sum_ext (f : ℕ → ℤ) (K L : ℕ) (h : K ≤ L) (hf : ∀ k, K ≤ k → f k = 0) :
    ∑ k ∈ range L, f k = ∑ k ∈ range K, f k := by
  refine (sum_subset (range_subset_range.2 h) ?_).symm
  intro k hk hk'
  simp only [mem_range, not_lt] at hk hk'
  exact hf k hk'

theorem sum_even_odd (f : ℕ → ℤ) (M : ℕ) :
    ∑ k ∈ range (2 * M), f k = ∑ j ∈ range M, (f (2 * j) + f (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih, sum_range_succ]
    ring

/-- Odd part with bound `M`. -/
def Ob (M n : ℕ) : ℤ := ∑ j ∈ range M, (choose n (2 * j + 1) : ℤ) * (factorial j : ℤ)

/-- Even part with bound `M`. -/
def Eb (M n : ℕ) : ℤ := ∑ j ∈ range M, (choose n (2 * j) : ℤ) * (factorial j : ℤ)

/-- Auxiliary sum. -/
def Tb (M n : ℕ) : ℤ :=
  ∑ j ∈ range M, (choose n (2 * j + 1) : ℤ) * (factorial (j + 1) : ℤ)

theorem a_eq_Ob (n M : ℕ) (hM : n + 1 ≤ M) : a n = Ob M (n + 1) := by
  unfold a Ob
  have h1 : ∑ k ∈ range (n + 1), (choose n k : ℤ) * (factorial (k / 2) : ℤ) =
      ∑ k ∈ range (2 * M), (choose n k : ℤ) * (factorial (k / 2) : ℤ) := by
    refine (sum_ext _ _ _ (by omega) ?_).symm
    intro k hk
    rw [choose_eq_zero_of_lt (by omega)]
    simp
  rw [h1, sum_even_odd]
  refine sum_congr rfl ?_
  intro j _
  have e1 : 2 * j / 2 = j := by omega
  have e2 : (2 * j + 1) / 2 = j := by omega
  rw [e1, e2, choose_succ_succ' n (2 * j)]
  push_cast
  ring

theorem Ob_succ (M n : ℕ) : Ob M (n + 1) = Ob M n + Eb M n := by
  unfold Ob Eb
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [choose_succ_succ' n (2 * j)]
  push_cast
  ring

theorem Eb_succ (M n : ℕ) : Eb (M + 1) (n + 1) = Eb (M + 1) n + Tb M n := by
  unfold Eb Tb
  rw [sum_range_succ', sum_range_succ', add_assoc, add_comm _ (∑ j ∈ _, _),
    ← add_assoc, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro j _
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, choose_succ_succ' n (2 * j + 1)]
    push_cast
    ring
  · simp

theorem Tb_succ (M n : ℕ) : 2 * Tb M (n + 1) = ((n : ℤ) + 1) * Eb M n + Ob M (n + 1) := by
  unfold Tb Eb Ob
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  have h := add_one_mul_choose_eq n (2 * j)
  have h' : ((n : ℤ) + 1) * (choose n (2 * j) : ℤ) =
      (choose (n + 1) (2 * j + 1) : ℤ) * (2 * j + 1) := by exact_mod_cast h
  rw [factorial_succ]
  push_cast
  linear_combination -(factorial j : ℤ) * h'

theorem Eb_ext (M n : ℕ) (h : n < 2 * M) : Eb (M + 1) n = Eb M n := by
  unfold Eb
  rw [sum_range_succ, choose_eq_zero_of_lt h]
  simp

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a081124.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : m + 3 - 1 = m + 2 := by omega
  have e2 : m + 3 - 2 = m + 1 := by omega
  have e3 : m + 3 - 3 = m := by omega
  rw [e1, e2, e3]
  set M := m + 10 with hM
  rw [a_eq_Ob (m + 3) M (by omega), a_eq_Ob (m + 2) M (by omega), a_eq_Ob (m + 1) M (by omega),
    a_eq_Ob m M (by omega)]
  have A1 := Ob_succ M (m + 1)
  have A2 := Ob_succ M (m + 2)
  have A3 := Ob_succ M (m + 3)
  have B := Eb_succ M (m + 2)
  have C := Tb_succ M (m + 1)
  rw [Eb_ext M (m + 3) (by omega), Eb_ext M (m + 2) (by omega)] at B
  push_cast at C ⊢
  linear_combination 2 * A3 - 2 * A2 + 2 * B + C - ((m : ℤ) + 2) * A1
