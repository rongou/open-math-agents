import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1

-- Credit: @sashaMSU
-- Check every subset of the nine columns in the given layout.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3
  decide +kernel
