import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro S a q M hq
  rw [← Finset.filter_mem_eq_inter, Finset.filter_image, Finset.card_image_of_injOn]
  intro i hi j hj e
  have h := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel e)
  simp at hi hj
  omega
