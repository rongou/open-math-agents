import OMAReductions.R_oeis_a218825_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a218825_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ q ∈ [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 73, 97, 107, 113, 163, 193, 199, 263], _).elim fun q h => ⟨2 * n - 2 * q - 1, q, h.2⟩
  interval_cases n <;> norm_num
