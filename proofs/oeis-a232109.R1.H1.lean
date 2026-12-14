import OMAReductions.R_oeis_a232109_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a232109_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 89, 97, 109, 137, 139, 179, 227, 239, 457, 727], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
