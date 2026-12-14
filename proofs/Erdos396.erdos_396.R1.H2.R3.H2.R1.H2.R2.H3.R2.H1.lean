import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H1 := by
  intro n p j hp
  have hq := pow_pos hp j
  have h : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith [Nat.div_add_mod n (p ^ j), Nat.mod_lt n hq]
  omega
