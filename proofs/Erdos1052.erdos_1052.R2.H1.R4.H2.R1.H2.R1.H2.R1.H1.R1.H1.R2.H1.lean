import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H1 := by
  intro n hn S R
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hmem : ∀ p ∈ S ∪ R, p ∈ n.primeFactors ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hs | hr
    · exact ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩
    · exact ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  have hd : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro p hs hr
    have h₁ := (Finset.mem_filter.mp hs).2.2
    have h₂ := (Finset.mem_filter.mp hr).2.2.1
    omega
  have hpow : 2 ^ (S ∪ R).card ∣ 2 * n := by
    rw [← hsum]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset (S ∪ R) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) (fun p hp => (hmem p hp).1))
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hm, hne⟩ := hmem p hp
    have ho : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne).pow
    obtain ⟨k, hk⟩ := ho
    exact ⟨k + 1, by omega⟩
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hpos.ne')).mp hpow
  rwa [Finset.card_union_of_disjoint hd, Nat.factorization_mul (by decide) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization_self, add_comm 1] at h
