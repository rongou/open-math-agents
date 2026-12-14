import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H1 := by
  unfold OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1.H1
  intro V G _ _ r _ _ _ _ _ hno a x b h1 h2 h3 h4 hab hrx _
  exact (hno ⟨a, x, b, h1, h2, h3, h4, hab, hrx⟩).elim
