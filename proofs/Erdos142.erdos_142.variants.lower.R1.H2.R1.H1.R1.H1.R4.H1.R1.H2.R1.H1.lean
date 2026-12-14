import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1

-- Shorter proof of step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R4.H1.R1.H2.R1.H1: linearity of the average.
-- Credit: @oskarasi

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp only [sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect]
  constructor <;> intro <;> linarith
