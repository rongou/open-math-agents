import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R1_H2_R1

/-- Distribute the product and use linearity of the finite average. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R3_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp_rw [sub_mul]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, le_sub_iff_add_le]
