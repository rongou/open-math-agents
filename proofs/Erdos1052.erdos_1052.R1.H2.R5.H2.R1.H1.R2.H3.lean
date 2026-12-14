import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R2.H3 := by
  intro n hn
  rw [Nat.factorization_def n Nat.prime_two]
  exact OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
