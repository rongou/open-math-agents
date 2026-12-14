import OMAStatements.S_mo_81073

-- Round each coordinate; bound the sum termwise via norm_sum_le, gcongr and abs_sub_round.
theorem OMA.solution : type_of% @OMA.S_mo_81073.main := fun n b t =>
  ⟨(round <| t ·), (norm_sum_le _ _).trans <| by
    simp [Finset.sum_div, norm_smul]; gcongr; nlinarith [abs_sub_round (t ‹_›), norm_nonneg (b ‹_›)]⟩
