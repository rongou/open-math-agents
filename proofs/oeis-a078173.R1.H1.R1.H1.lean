import OMAReductions.R_oeis_a078173_R1_H1_R1

-- Step oeis-a078173.R1.H1.R1.H1: attainment part of the first-coordinate maximum

open OMA.S_oeis_a078173

theorem OMA.solution : OMA.R_oeis_a078173_R1_H1_R1.H1 := by
  intro n hn
  exact ⟨1, n + 1, by omega, by omega, by nlinarith, by ring⟩
