import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1.H1 := by
  intro n k p hp h
  rw [Nat.descFactorial_eq_prod_range] at h
  simpa using hp.prime.exists_mem_finset_dvd h
