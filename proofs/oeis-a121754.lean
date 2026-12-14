import OMAStatements.S_oeis_a121754
open Nat

-- First-solve credit: @caa1982, PR #34268.
-- The first-order relation also appears in @ivillar's first-proof PR #34279.
open OMA.S_oeis_a121754

lemma OMA.step (k : ℕ) : a (k+3) = (k+3) * a (k+2) + (k.factorial : ℚ) / 8 *
    (4*(k:ℚ)^3 + 20*k^2 + 32*k + 17 + (2*k^2 + 8*k + 7)*(-1)^k) := by
  induction k with
  | zero => norm_num [a]
  | succ k ih =>
    rw [a]
    simp only [add_assoc, reduceAdd] at *
    rw [ih]
    simp only [factorial_succ, cast_add, cast_mul, cast_one, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a121754.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n-6, by omega⟩
  cases k with
  | zero => norm_num [a, factorial]
  | succ k =>
    simp only [reduceSubDiff, add_assoc, reduceAdd, OMA.step,
      factorial_succ, cast_add, cast_mul, cast_one, pow_succ]
    ring
