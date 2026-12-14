import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2
-- Credit: @uchiha-asha

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R1_H3_R2.H2 := fun n p j _ _ h => by have := Nat.mod_le n (p ^ j); omega
