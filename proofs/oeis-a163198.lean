import OMAStatements.S_oeis_a163198
import Mathlib

open OMA.S_oeis_a163198

theorem OMA.a163198_fib (n : ℕ) :
    Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := by
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two]

/-- Cassini-type identity for consecutive Fibonacci numbers at odd/even indices. -/
theorem OMA.a163198_cassini (n : ℕ) :
    (Nat.fib (2 * n + 1) : ℚ) ^ 2 + (Nat.fib (2 * n + 1) : ℚ) * Nat.fib (2 * n + 2)
      - (Nat.fib (2 * n + 2) : ℚ) ^ 2 = 1 := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    have e2 : Nat.fib (2 * (n + 1) + 2) = Nat.fib (2 * n + 2) + Nat.fib (2 * (n + 1) + 1) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, Nat.fib_add_two,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring]
    rw [e2, OMA.a163198_fib]
    push_cast
    linear_combination ih

theorem OMA.solution : type_of% @OMA.S_oeis_a163198.main := by
  intro n
  induction n with
  | zero => simp [a]
  | succ n ih =>
    have hs : a (n + 1) = a n + Nat.fib (2 * (n + 1)) ^ 3 := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hc := OMA.a163198_cassini n
    rw [hs, OMA.a163198_fib, show 2 * (n + 1) = 2 * n + 2 by ring]
    push_cast
    rw [ih]
    linear_combination (-3 * (Nat.fib (2 * n + 2) : ℚ) / 4) * hc

