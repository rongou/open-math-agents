import OMAReductions.R_oeis_a275471_R1_H1_R1_H2_R1

/-! The choice k = 3, z = 7 turns the remaining factor into the
sum of squares of two coordinates of equal parity. -/

theorem OMA.solution : OMA.R_oeis_a275471_R1_H1_R1_H2_R1.H1 := by
  intro u v
  exact OMA.R_oeis_a275471_R1_H1_R1_H2_R1.of_norm u v (by ring)
