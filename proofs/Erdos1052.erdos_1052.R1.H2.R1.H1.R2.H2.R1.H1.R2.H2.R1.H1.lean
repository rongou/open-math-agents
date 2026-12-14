import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R2.H2.R1
-- Credit: @benjorgensen02-glitch
-- The product formula prod (1 + p ^ e) = 2 * n is the theorem prod_eq_two_mul from the merged
-- reduction Erdos1052.erdos_1052.R1 by @adammcarter, used here through the imports.
--
-- Idea: compare powers of 2 in the product formula. The factor for p = 2 is odd, each odd prime
-- contributes at least one power of 2, and at least two when p ^ e is 3 modulo 4.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro n hn hv
  have hn0 : n ≠ 0 := by
    have := hn.2
    omega
  have hfd : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha0 : n.factorization 2 ≠ 0 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr ha0
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hw : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hprod]
  rw [Nat.factorization_prod_apply (fun p _ => by omega),
    Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase n.primeFactors
      (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hw
  have hseed : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have h' : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha0
    have : 2 ∣ 1 := (Nat.dvd_add_left h').mp h
    omega
  have hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by omega
  refine ⟨hfd, hsum, ?_⟩
  rw [← hsum, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
  have hpo : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
  have hne : 1 + p ^ n.factorization p ≠ 0 := by omega
  split_ifs with h
  · obtain ⟨h3, k, hk⟩ := h
    have h4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
      have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod, h3]
      have hmod : p ^ n.factorization p % 4 = 3 := by
        rw [hk, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, h3, one_pow]
        all_goals norm_num
      omega
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
    omega
  · have hev : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm]
      exact (hpo.pow.add_one).two_dvd
    have := Nat.prime_two.factorization_pos_of_dvd hne hev
    omega
