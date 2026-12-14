import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3

/-! Previous proof credited @harrisonsmoove; shortened by @P46V using Codex.
The carry indicator is exactly the correction term in `Nat.add_div`. -/

-- Shorter proof adapted from upstream merged proofs/Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H2.lean.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  simp [two_mul, Nat.add_div (pow_pos hp.pos j)]
