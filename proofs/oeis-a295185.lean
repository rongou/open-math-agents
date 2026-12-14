import OMAStatements.S_oeis_a295185
import Mathlib

open OMA.S_oeis_a295185

theorem OMA.solution : type_of% @OMA.S_oeis_a295185.main := by
  intro n hn
  have hp := Nat.prime_nth_prime (n-1)
  have := Nat.add_two_le_nth_prime (n-1)
  have := hp.eq_two_or_odd
  have h : 1 < 2^((prime n-3)/2) := Nat.one_lt_two_pow (by unfold prime; omega)
  have hs := (Nat.perm_primeFactorsList_mul (by positivity : 2^((prime n-3)/2) ≠ 0) (by decide : 3 ≠ 0)).sum_eq
  rw [Nat.prime_two.primeFactorsList_pow, Nat.primeFactorsList_prime Nat.prime_three] at hs
  have := Nat.sInf_mem (⟨2^((prime n-3)/2)*3, by omega, Nat.not_prime_mul (by omega) (by omega), ?_⟩ : {m | 1 < m ∧ ¬ m.Prime ∧ sopfr m = prime n}.Nonempty)
  · exact Nat.sInf_le ⟨this.1, this.2.1, this.2.2 ▸ dvd_refl _⟩
  · unfold sopfr; rw [hs]; simp [prime]; omega
