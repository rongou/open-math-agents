import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2_H2_R1
-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R1
-- Credit: @uchiha-asha
-- Nat.factorization_def.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2_H2_R1.H1 := fun _ m hp => (Nat.factorization_def m hp).symm
