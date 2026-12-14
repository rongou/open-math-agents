import OMAReductions.R_oeis_a220554_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a220554_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ p ∈ [2, 3, 5, 11, 23, 29, 41, 53, 89, 131, 173, 191, 281, 641, 743], _).elim fun p h => ⟨p, 2 * n - p, h.2⟩
  interval_cases n <;> norm_num
