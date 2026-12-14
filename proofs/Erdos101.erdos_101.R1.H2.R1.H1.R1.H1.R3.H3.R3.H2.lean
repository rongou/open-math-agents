import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

/-! An irreducible polynomial is nonzero; the degree bound is arithmetic. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H2 := by
  intro F hF h2
  exact ⟨hF.ne_zero, by omega⟩
