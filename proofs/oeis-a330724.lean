import OMAStatements.S_oeis_a330724
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a330724.main := by
  intro m hm
  induction' m using Nat.strong_induction_on with m ih
  have : 10 < m := by rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  by_cases h : m < 22
  · interval_cases m <;> [exact absurd hm (by decide); use 35; exact absurd hm (by decide); use 49; exact absurd hm (by decide); use 55; use 175; use 77; use 245; use 625; use 343] <;> simp <;> norm_num
  obtain ⟨k, h1, h2, h3, h4⟩ := ih (m - 5) (by omega) ((Nat.even_or_odd _).imp (⟨·, by omega⟩) (⟨·, by omega⟩))
  refine ⟨5 * k, by omega, by norm_num [Nat.prime_mul_iff]; omega, Nat.Coprime.mul_left (by norm_num) h3, ?_⟩
  rw [(Nat.perm_primeFactorsList_mul (by norm_num) (by omega)).sum_eq]
  simp
  omega
