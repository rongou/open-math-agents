import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro a _ p _ ha _ hoa _ _ _ hp _ _ _ _ _
  have : 27 ≤ a ^ p := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ p)) (Nat.pow_le_pow_left (by omega : 3 ≤ a) p)
  omega
