import OMAReductions.R_oeis_a035050_R1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a035050_R1.H1 := λ n _ _ => (by interval_cases n <;> norm_num : ∃ k ∈ [33, 6, 45, 1, 5, 7, 26, 49], _).imp λ _ h => h.2
