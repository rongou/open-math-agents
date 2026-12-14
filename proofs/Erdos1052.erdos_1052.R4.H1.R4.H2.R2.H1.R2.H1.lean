import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2.H1 := by
  intro n S T hn
  have hTS : T ⊆ S := filter_subset _ _
  have hS : S ⊆ n.primeFactors := filter_subset _ _
  constructor
  · calc
      (∏ p ∈ T, (p + 1)) = ∏ p ∈ T, (1 + p ^ n.factorization p) := by
        apply prod_congr rfl
        intro p hp
        rw [(mem_filter.mp (hTS hp)).2.2, pow_one, add_comm]
      _ ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
        prod_dvd_prod_of_subset _ _ _ (hTS.trans hS)
      _ = 2 * n := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  · apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hqmem, hodd, hexp⟩ := mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqmem
    apply Nat.Coprime.symm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hfactor := (mem_filter.mp hp).2 q
      (Nat.mem_primeFactors.mpr ⟨hprime, hd, Nat.succ_ne_zero p⟩)
    rcases hfactor with heq | hlarge
    · exact hodd heq
    · omega
