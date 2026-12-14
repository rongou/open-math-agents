import OMAStatements.S_oeis_a120737
import Mathlib

open ArithmeticFunction Finset

theorem OMA.cfp {ι : Type*} (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≠ 0) :
    cardFactors (∏ i ∈ s, g i) = ∑ i ∈ s, cardFactors (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, cardFactors_mul (hg a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hg i (mem_insert_of_mem hi)),
      ih fun i hi => hg i (mem_insert_of_mem hi)]

theorem OMA.solution : type_of% @OMA.S_oeis_a120737.main := by
  intro k hk ⟨c, hc⟩
  rw [Nat.radical_eq_prod_primeFactors, Nat.card_divisors (by omega)] at hc ⊢
  have hp : ∀ p ∈ k.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hc0 : c ≠ 0 := by
    rintro rfl; exact (prod_ne_zero_iff.2 fun p h => (hp p h).ne_zero) (by simpa using hc)
  have h := congrArg cardFactors hc
  rw [cardFactors_mul (prod_ne_zero_iff.2 fun _ _ => by omega) hc0, OMA.cfp _ _ fun p h => (hp p h).ne_zero,
    OMA.cfp _ _ fun _ _ => by omega, sum_congr rfl fun p h => cardFactors_apply_prime (hp p h)] at h
  have h2 : ∑ p ∈ k.primeFactors, 1 ≤ ∑ p ∈ k.primeFactors, cardFactors (k.factorization p + 1) :=
    sum_le_sum fun p h => cardFactors_pos_iff_one_lt.2 (by
      have := (hp p h).factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h); omega)
  have : c = 1 := by
    by_contra hne
    have := cardFactors_pos_iff_one_lt.2 (by omega : 1 < c); omega
  rw [hc, this, mul_one, Nat.div_self (prod_pos fun _ _ => by omega)]
