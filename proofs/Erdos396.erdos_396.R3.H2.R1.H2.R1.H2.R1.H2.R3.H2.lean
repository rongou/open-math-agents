import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R3
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R3.H2 :=
  fun n p hp _ j h => Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt h)
