import OMAReductions.R_oeis_a064708_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H2_R1.H1 := by
  intro a y l ha hy pr bound adj
  exact OMA.R_oeis_a064708_R1_H1_R1_H2_R1.adjacent_power ha hy pr bound adj
