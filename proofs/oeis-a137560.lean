import OMAStatements.S_oeis_a137560

namespace OMA.S_oeis_a137560

open Polynomial Finset

private lemma constant_zero (n : ℕ) : (P n).coeff 0 = 0 := by
  induction n with
  | zero => simp [P]
  | succ n ih => simp [P, pow_two, ih]

private lemma stabilized (n k : ℕ) (hk : k < n) :
    (P n).coeff (k + 1) = (catalan k : ℤ) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [P, coeff_add, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    cases k with
    | zero => simp [constant_zero]
    | succ k =>
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp only [constant_zero, zero_mul, mul_zero, zero_add, coeff_X,
        if_neg (show 1 ≠ k + 1 + 1 by omega), add_zero]
      rw [catalan_succ', Nat.cast_sum]
      apply sum_congr rfl
      intro p hp
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), ih p.2 (by omega), Nat.cast_mul]

theorem result (k : ℕ) (hk : 1 ≤ k) :
    ∃ N, ∀ n ≥ N, (P n).coeff k = (catalan (k - 1) : ℤ) := by
  cases k with
  | zero => omega
  | succ k => exact ⟨k + 1, fun n hn => stabilized n k (by omega)⟩

end OMA.S_oeis_a137560

theorem OMA.solution : type_of% @OMA.S_oeis_a137560.main :=
  OMA.S_oeis_a137560.result
