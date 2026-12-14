import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R2.H1 := by
  intro n hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hsub : n.primeFactors.erase 2 ⊆
      (n.primeFactors.filter fun p =>
        ((1 + p ^ n.factorization p).primeFactors.erase 2).Nonempty).biUnion
        (fun p => (1 + p ^ n.factorization p).primeFactors.erase 2) := by
    intro q hq
    have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
    have hqn : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqn
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqn
    have hq2n : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right hqd 2
    obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hq2n
    have hne : 1 + p ^ n.factorization p ≠ 0 := by positivity
    have hmem : q ∈ (1 + p ^ n.factorization p).primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hqp', hne⟩⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ⟨q, hmem⟩⟩, hmem⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le
    (s := n.primeFactors.filter fun p =>
      ((1 + p ^ n.factorization p).primeFactors.erase 2).Nonempty)
    (t := fun p => (1 + p ^ n.factorization p).primeFactors.erase 2)
  have h3 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  omega
