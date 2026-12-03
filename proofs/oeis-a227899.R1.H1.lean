import OMAReductions.R_oeis_a227899_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a227899_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 17, 19, 29, 31, 37, 59, 61, 79, 89, 131, 191, 229, 241, 421, 499], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
