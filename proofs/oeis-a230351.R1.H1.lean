import OMAReductions.R_oeis_a230351_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230351_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [2, 3, 7, 11, 17, 41, 43, 127, 137, 353, 659], _).elim fun p h => ⟨p, n - p, h.2⟩
  interval_cases n <;> norm_num

-- recheck
