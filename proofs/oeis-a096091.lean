import OMAStatements.S_oeis_a096091
import Mathlib

open OMA.S_oeis_a096091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096091.main := by
  intro N
  have e : Nat.digits 10 (10 ^ (N + 1) + 1) = 1 :: (List.replicate N 0 ++ [1]) := by
    rw [pow_succ', add_comm, Nat.digits_add 10 (by norm_num) _ _ (by norm_num) (by simp)]
    simpa using Nat.digits_base_pow_mul (b := 10) (k := N) (m := 1) (by norm_num) (by norm_num)
  refine ⟨10 ^ (N + 1) + 1, by have := Nat.lt_pow_self (n := N + 1) (by norm_num : 1 < 10); omega, ?_, ?_⟩
  · simp only [A004185, A004186, sortedDigits, e]
    simp [List.count_replicate, Nat.ofDigits_append, Nat.ofDigits_replicate_zero, Nat.ofDigits]
  · rintro ⟨d, m, k, h1, h2, h⟩
    have := congrArg (· % 10) h
    rcases m with _ | m <;> rcases k with _ | k <;> simp [pow_succ, Nat.mul_mod] at this
    have : 10 ^ k % 9 = 1 := by simp [Nat.pow_mod]
    generalize 10 ^ k = y at *
    interval_cases d <;> simp at this <;> omega
