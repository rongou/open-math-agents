import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R3.H3 := by
  intro T C E hE h
  rw [Finset.card_sdiff_of_subset hE, Finset.card_range]
  have h1 : E.card ≤ T := by simpa using Finset.card_le_card hE
  omega
