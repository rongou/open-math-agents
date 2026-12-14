import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R2

-- Reused by lts-wiki: OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R2.H2 states the same proposition as OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H2,
-- solved in proofs/BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H2.lean (LTS 7cda6cf). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7cda6cfd8035245d6149bb54f9b72fc3f6f2041f/proofs/BealConjecture.beal_conjecture.R2.H3.R1.H2.R1.H1.R1.H2.lean (via LTS Wiki)

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R2.H2 := by
  intro u v hv h
  have := Nat.pow_le_pow_left ((Nat.pow_lt_pow_iff_left (by norm_num)).1 (by omega : v ^ 3 < u ^ 3)) 3
  nlinarith [Nat.pos_of_ne_zero hv]
