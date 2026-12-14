import OMAReductions.R_oeis_a261625_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a261625_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [2, 3, 5, 7, 11, 13, 19, 31, 37, 43, 53, 67, 151], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
