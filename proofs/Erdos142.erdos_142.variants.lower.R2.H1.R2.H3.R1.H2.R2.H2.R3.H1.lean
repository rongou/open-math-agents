import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R3

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R3
-- Credit: @MatEE404
-- H1 := ∀ k N m : ℕ, 0 < m → Erdos142.r k N ≤ (N/m+1)*Erdos142.r k m

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R3.H1 := by
  intro k N m hm
  exact OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R3.cover k N m hm
