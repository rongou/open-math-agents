import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R2

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R2.H1 := by
  unfold OMA.R_oeis_a064708_R1_H1_R1_H4_R2.H1
  intro h
  have h0 := h 0 (by norm_num)
  first
  | (norm_num at h0; done)
  | (rw [show (2:ℕ) ^ 1 * 3 ^ 1 - 5 + 0 = 1 by norm_num] at h0; simp at h0)
