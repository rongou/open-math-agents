import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1.H2 := by
  intro n hn
  exact OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.odd_harmonic_gt_four n hn
