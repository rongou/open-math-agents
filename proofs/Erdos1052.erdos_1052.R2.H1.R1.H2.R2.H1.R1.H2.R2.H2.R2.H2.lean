import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R2_H2_R2.H2 := by
  intro n hn hP
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by omega
  refine ⟨?_, ?_⟩
  · have hv := congrArg (fun m => m.factorization 2) hP
    rw [Nat.factorization_prod hne, Nat.factorization_mul (by norm_num) hn.ne'] at hv
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply] at hv
    rw [Nat.Prime.factorization_self Nat.prime_two] at hv
    have hz : ∀ p ∈ n.primeFactors, p = 2 → (1 + p ^ n.factorization p).factorization 2 = 0 := by
      intro p hp hp2
      subst hp2
      have hpos : 0 < n.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      apply Nat.factorization_eq_zero_of_not_dvd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2, hz 2 h2 rfl] at hv
      omega
    · rw [Finset.erase_eq_of_notMem h2]
      omega
  · intro l hl hl2
    set F := n.primeFactors.filter (fun p => p ^ n.factorization p % l = l - 1)
    have hl1 : 2 ≤ l := hl.two_le
    have hdvdF : l ^ F.card ∣ ∏ p ∈ F, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hm]
      rcases Nat.lt_or_ge 1 l with h | h
      · rw [Nat.mod_eq_of_lt h]
        have : 1 + (l - 1) = l := by omega
        rw [this, Nat.mod_self]
      · omega
    have hsub : ∏ p ∈ F, (1 + p ^ n.factorization p) ∣ 2 * n := by
      rw [← hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have h2n : l ^ F.card ∣ 2 * n := hdvdF.trans hsub
    have hcop : Nat.Coprime (l ^ F.card) 2 := by
      apply Nat.Coprime.pow_left
      exact (Nat.coprime_primes hl Nat.prime_two).mpr hl2
    have hdn : l ^ F.card ∣ n := hcop.dvd_of_dvd_mul_left h2n
    exact (hl.pow_dvd_iff_le_factorization hn.ne').mp hdn
