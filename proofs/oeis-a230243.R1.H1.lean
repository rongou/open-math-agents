import OMAReductions.R_oeis_a230243_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230243_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [3, 5, 7, 11, 13, 31, 43, 61, 73, 103, 127, 151, 211, 571], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num

-- recheck
