import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R2.H2.R2.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R2_H3_R1_H2_R3.H1 := by
  intro m p hp hd hm
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by
    rintro rfl
    exact hm (mul_zero p)
  rw [Nat.mul_div_cancel_left q hp.pos, Nat.factorization_mul hp.ne_zero hq, Finsupp.add_apply,
    hp.factorization_self, add_comm]
