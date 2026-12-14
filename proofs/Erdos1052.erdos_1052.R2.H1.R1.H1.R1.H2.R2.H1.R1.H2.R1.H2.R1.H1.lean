import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! The unitary-divisor product criterion for unitary perfect numbers. -/

open OMA.R_Erdos1052_erdos_1052_R2
  (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n
  constructor
  · intro hn
    obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    exact ⟨hpos, (sum_udiv_eq_prod hpos.ne').symm.trans hsum⟩
  · rintro ⟨hpos, hprod⟩
    rw [← sum_udiv_eq_prod hpos.ne', sum_udiv_eq_sum_proper_add hpos.ne', two_mul] at hprod
    exact ⟨Nat.add_right_cancel hprod, hpos⟩
