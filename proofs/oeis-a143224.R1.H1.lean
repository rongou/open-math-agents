import OMAReductions.R_oeis_a143224_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a143224_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ c ∈ [1, 4, 6, 7, 8, 22, 25, 28, 37, 58, 60, 85, 91, 92, 211, 232, 253], _).elim fun c h => ⟨n ^ 2 + c, h.2⟩
  interval_cases n <;> norm_num
