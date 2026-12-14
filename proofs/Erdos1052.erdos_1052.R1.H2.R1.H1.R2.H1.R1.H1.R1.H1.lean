import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1
open Finset

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H1.R1
-- The counted set is empty: a simple odd prime of n cannot divide two distinct factors 1 + q ^ e_q,
-- because their product divides the unitary sum 2 * n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn _ S _ _ f d
  apply le_of_eq
  apply card_eq_zero.2
  apply filter_eq_empty_iff.2
  rintro p hp ⟨hp2, _, hp1, hcard⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.1 (by omega : 1 < ((n.primeFactors.erase p).filter (fun q => p ∣ f q)).card)
  rw [mem_filter, mem_erase] at hq1 hq2
  have hprod : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hsub : ({q1, q2} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset_iff.2 ⟨hq1.1.2, singleton_subset_iff.2 hq2.1.2⟩
  have hdvd : (1 + q1 ^ n.factorization q1) * (1 + q2 ^ n.factorization q2) ∣ 2 * n := by
    have h := prod_dvd_prod_of_subset {q1, q2} n.primeFactors
      (fun q => 1 + q ^ n.factorization q) hsub
    rw [prod_pair hne, hprod] at h
    exact h
  have hpp : p * p ∣ 2 * n := (mul_dvd_mul hq1.2 hq2.2).trans hdvd
  have hcop : Nat.Coprime (p * p) 2 :=
    Nat.Coprime.mul ((Nat.coprime_primes hp_prime Nat.prime_two).2 hp2)
      ((Nat.coprime_primes hp_prime Nat.prime_two).2 hp2)
  have hpn : p ^ 2 ∣ n := by
    rw [sq]
    exact hcop.dvd_of_dvd_mul_left hpp
  have hle := (hp_prime.pow_dvd_iff_le_factorization hn.2.ne').1 hpn
  omega
