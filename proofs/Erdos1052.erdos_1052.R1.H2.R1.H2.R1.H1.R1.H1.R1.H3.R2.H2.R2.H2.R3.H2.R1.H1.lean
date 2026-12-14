import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H2_R1
import Mathlib

/-! The unitary perfect balance equation follows from the divisor-sum formula in
Erdos1052.erdos_1052.R1 by adding the divisor `n` to the proper divisor sum. -/

open OMA.R_Erdos1052_erdos_1052_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H2_R1.H1 := by
  intro n
  constructor
  · intro h
    exact ⟨h.2, prod_eq_two_mul h⟩
  · rintro ⟨hn, hprod⟩
    rw [← sum_udiv_eq_prod hn.ne', sum_udiv_eq_sum_proper_add hn.ne'] at hprod
    exact ⟨by omega, hn⟩
