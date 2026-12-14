import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2.H3 := by
  intro a ha
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have hn : ¬ 2 ∣ 1 + 2 ^ a := by omega
  refine ⟨Nat.factorization_eq_zero_of_not_dvd hn, ?_⟩
  obtain ⟨c, hc⟩ := h2
  exact ⟨c, by omega⟩
