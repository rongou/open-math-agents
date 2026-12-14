import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H1_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'
    have h2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hpos.ne'
    omega
