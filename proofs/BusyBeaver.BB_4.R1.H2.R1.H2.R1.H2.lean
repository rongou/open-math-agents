import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1

-- Credit: @ishaanzee
theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1.H2 :=
  fun M _ ⟨_, hk, h⟩ => M.multiStep_eq_none_mono h (Nat.succ_le_succ hk)
