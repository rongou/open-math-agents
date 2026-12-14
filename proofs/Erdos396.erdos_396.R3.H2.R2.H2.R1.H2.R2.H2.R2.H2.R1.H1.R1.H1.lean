import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R2.H2.R1.H2.R1.H1 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1_H1_R1.H1 :=
  λ _ _ _ _ _ ⟨_, _⟩ ↦ by grind [Nat.mod_eq_iff]
