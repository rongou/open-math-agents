import OMAReductions.R_oeis_a309129_R3

theorem OMA.solution : OMA.R_oeis_a309129_R3.H1 := by
  refine ⟨by norm_num, ?_⟩
  intro p hp hp2 hpk hnd
  have hp42 : p ≤ 42 := by nlinarith
  interval_cases p <;> first
    | (exfalso; norm_num at hp; done)
    | (exact absurd rfl hp2)
    | (exfalso; omega)
    | (unfold IsSquare; decide +kernel)
