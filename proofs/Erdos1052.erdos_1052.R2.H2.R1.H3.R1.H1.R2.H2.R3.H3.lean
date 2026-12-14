import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R2.H3.R1
-- Credit: @josusanmartin
-- Each odd prime power factor contributes an even term 1 + p ^ v, so 2 to the number of odd primes divides 2 * n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H2_R3.H3 := by
  intro n hn h
  have hne : 2 * n ≠ 0 := by omega
  have hdiv : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun p => 1 + p ^ n.factorization p) ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hp'.2).odd_of_ne_two hp'.1
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hdiv
  have h2 : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self]
    omega
  omega
