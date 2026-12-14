import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3.H1 := by
  intro m p hp hd hm
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by
    rintro rfl
    exact hm (mul_zero p)
  haveI := Fact.mk hp
  rw [Nat.mul_div_cancel_left q hp.pos, padicValNat.mul hp.ne_zero hq, padicValNat_self, add_comm]
