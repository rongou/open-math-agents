import OMAStatements.S_oeis_a000918

-- Statement by @rabdelaal. First proof by @oh-meh (PR 20112).
-- The valuation argument follows @vavo's version (commit 8a1aaebd5c).
open Nat

private theorem val (m : ℕ) : (catalan m).factorization 2 + 1 = (digits 2 (m+1)).sum := by
  have eq : catalan m * (m+1).factorial * m.factorial = (2*m).factorial := by
    rw [factorial_succ, ← mul_assoc (catalan m), mul_comm (catalan m) (m+1),
      succ_mul_catalan_eq_centralBinom, centralBinom_eq_two_mul_choose]
    simpa [two_mul] using add_choose_mul_factorial_mul_factorial m m
  have nz : catalan m ≠ 0 := by
    intro h
    exact factorial_ne_zero _ (by simpa [h] using eq.symm)
  have v := congrArg (fun z : ℕ => z.factorization 2) eq
  simp [nz, factorial_ne_zero, factorization_factorial_mul prime_two] at v
  have h := sub_one_mul_factorization_factorial (n := m+1) prime_two
  have b := digit_sum_le 2 (m+1)
  simp only [Nat.reduceSub, one_mul] at h
  omega

-- An n-bit word has weight at most n, with equality precisely for all ones.
private lemma maxWeight (n m : ℕ) (h : m < 2^n) :
    (digits 2 m).sum ≤ n ∧ ((digits 2 m).sum = n ↔ m+1 = 2^n) := by
  induction n generalizing m with
  | zero => simp [show m = 0 by simpa using h]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    rcases m with _ | m
    · simp only [digits_zero, List.sum_nil]; omega
    rw [digits_eq_cons_digits_div (by decide) (by omega), List.sum_cons]
    have := ih ((m+1)/2) (by omega)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a000918.main := by
  intro n hn
  have hp : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  symm
  apply IsLeast.csInf_eq
  constructor
  · have := maxWeight n (2^n-2+1) (by omega)
    have := val (2^n-2)
    exact show (catalan (2^n-2)).factorization 2 = n-1 by omega
  · intro m hm
    change (catalan m).factorization 2 = n-1 at hm
    by_contra! h
    have := maxWeight n (m+1) (by omega)
    have := val m
    omega
