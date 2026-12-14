import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H1_R1.H1 := by
  refine ⟨1, le_rfl, ?_⟩
  have hp1 : Nat.partitionNumber 1 = 1 := by
    rw [Nat.partitionNumber]
    decide
  norm_num [hp1]
