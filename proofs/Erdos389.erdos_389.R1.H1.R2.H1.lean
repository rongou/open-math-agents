import OMAReductions.R_Erdos389_erdos_389_R1_H1_R2
theorem OMA.solution : OMA.R_Erdos389_erdos_389_R1_H1_R2.H1 := fun n _ _ => by
  interval_cases n
  exacts [⟨1, by norm_num, by decide +kernel⟩, ⟨5, by norm_num, by decide +kernel⟩,
    ⟨4, by norm_num, by decide +kernel⟩, ⟨207, by norm_num, by decide +kernel⟩,
    ⟨206, by norm_num, by decide +kernel⟩, ⟨2475, by norm_num, by decide +kernel⟩,
    ⟨984, by norm_num, by decide +kernel⟩, ⟨8171, by norm_num, by decide +kernel⟩,
    ⟨8170, by norm_num, by decide +kernel⟩]
