import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1
import Mathlib

/-! The lower bound for unitary perfect numbers follows by checking the five positive
naturals below six. -/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R1.H3 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  by_contra! hlt
  interval_cases n <;> (revert hsum; decide)
