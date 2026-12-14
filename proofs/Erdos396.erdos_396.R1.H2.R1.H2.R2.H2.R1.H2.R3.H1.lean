import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R2.H2.R1.H1 (identical hypothesis statement; proof body unchanged).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro n k p hp h
  rw [Nat.descFactorial_eq_prod_range] at h
  simpa using hp.prime.exists_mem_finset_dvd h
