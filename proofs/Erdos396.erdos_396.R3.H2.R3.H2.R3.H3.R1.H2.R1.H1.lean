import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1
-- Credit: @weed1231
-- A sub-sum of non-negative terms is at most the full sum.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro k k' n hkk h p hp
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans (h p hp)
