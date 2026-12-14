import OMAReductions.R_oeis_a230252_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230252_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ x ∈ [1, 2, 3, 5, 6, 8, 14, 20, 33, 69, 75, 78, 89, 90, 105, 138, 155, 168, 278, 288, 293, 453, 554], _).elim fun x h => ⟨x, n - x, h.2⟩
  interval_cases n <;> norm_num

-- recheck
