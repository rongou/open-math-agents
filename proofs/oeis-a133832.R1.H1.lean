import OMAReductions.R_oeis_a133832_R1

theorem OMA.solution : OMA.R_oeis_a133832_R1.H1 := by
  intro n h0 h8
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num⟩
