import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H1_R2.H3 := by
  intro a ha
  obtain ⟨k, hk⟩ := (dvd_pow_self 2 (by omega : a ≠ 0))
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), k, by omega⟩
