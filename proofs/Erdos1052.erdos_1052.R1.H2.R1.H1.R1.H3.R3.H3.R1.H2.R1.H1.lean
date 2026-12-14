import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1

/-! Every prime whose square divides a positive integer is one of its prime factors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hcard S hS hlarge
  have hsub : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hprime, _, hsq⟩ := (hS p).mp hp
    rw [pow_two] at hsq
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_trans (dvd_mul_right p p) hsq, Nat.ne_of_gt hn.2⟩
  have := Finset.card_le_card hsub
  exfalso
  omega
