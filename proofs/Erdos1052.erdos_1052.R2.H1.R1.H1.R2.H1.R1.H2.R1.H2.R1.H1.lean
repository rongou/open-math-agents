import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

/-! An odd exponent has 2-adic valuation zero. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ h _ _
  dsimp only
  intro _ _
  exact (Nat.factorization_eq_zero_of_not_dvd h.1.not_two_dvd_nat).le
