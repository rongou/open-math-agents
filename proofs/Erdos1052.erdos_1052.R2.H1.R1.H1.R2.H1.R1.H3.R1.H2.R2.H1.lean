import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2

/-! An odd exponent of two in the factorization of n has 2-adic valuation zero. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n _ h _ _
  dsimp only
  intro _ _
  have hodd : ¬ 2 ∣ n.factorization 2 := by
    obtain ⟨k, hk⟩ := h.1
    omega
  exact (Nat.factorization_eq_zero_of_not_dvd hodd).le
