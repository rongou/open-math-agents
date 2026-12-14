import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R1.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R3.H2.R1
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1.H3 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  rw [Nat.le_div_iff_mul_le hq]
  constructor <;> intro h <;> nlinarith [Nat.div_add_mod n (p ^ j), Nat.mod_lt n hq]
