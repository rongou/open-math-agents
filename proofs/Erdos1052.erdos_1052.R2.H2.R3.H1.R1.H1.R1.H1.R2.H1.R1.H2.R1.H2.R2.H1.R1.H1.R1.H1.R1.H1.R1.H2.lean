import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean (LTS f7142fd). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of its reduction
-- Credit: @tushargupta-hy
-- Every counted q satisfies q ∣ 2^(2^v)+1 together with v = 28, where v is the 2-adic
-- valuation of a. So all counted q divide the fixed Fermat number 2^(2^28)+1, and the
-- count is at most the number of its divisors, a constant independent of a and S.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c _ _
  refine ⟨0, (2 ^ (2 ^ 28) + 1).divisors.card, ?_⟩
  intro a S _ _ _ _ _ _ _ _
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq
  obtain ⟨_, hdvd, m, hrest⟩ := hq
  have hv : a.factorization 2 = 28 := hrest.2.2.2.2.2.2.2.2.2.2.1
  rw [hv] at hdvd
  exact Nat.mem_divisors.mpr ⟨hdvd, Nat.add_one_ne_zero (2 ^ 2 ^ 28)⟩
