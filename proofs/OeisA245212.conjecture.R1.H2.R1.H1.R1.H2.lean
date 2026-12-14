import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1.H2
  intro m hm
  exact OMA.R_OeisA245212_conjecture_R1_H2_R1.odd_moment_order m hm
