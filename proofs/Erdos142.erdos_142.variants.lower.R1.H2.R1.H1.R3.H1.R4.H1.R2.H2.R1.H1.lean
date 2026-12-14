import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2_H2_R1.H1 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R3_H2_R1.H1,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1.lean (via LTS Wiki)

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R3.H2.R1.H1: exact natural ceiling threshold.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H1_R2_H2_R1.H1 := by
  intro n x
  exact Nat.ceil_le.symm
