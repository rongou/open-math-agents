import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H1 := by
  intro G htri U hU hhom
  rcases hhom with ⟨g, hg⟩
  exact OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.c5_hom_cut_bounds G U g hg
