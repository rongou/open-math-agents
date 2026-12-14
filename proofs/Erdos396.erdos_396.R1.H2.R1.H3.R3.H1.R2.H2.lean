import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2

/-! Previous proof credited @harrisonsmoove; shortened by @P46V using Codex.
Nat.add_div identifies each carry with the correction to the quotient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  simp [two_mul, Nat.add_div (pow_pos hp.pos j)]
