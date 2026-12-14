import OMAReductions.R_Erdos91_erdos_91_R2

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R2.H2 := by
  rintro ⟨P, hP, N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨A, B, hA, hB, hPA, hPB⟩ := hN n hn
  exact ⟨A, B, hA, hB, fun hAB => hPB ((hP A B hAB).mp hPA)⟩
