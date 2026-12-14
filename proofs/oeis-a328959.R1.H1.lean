import OMAReductions.R_oeis_a328959_R1

-- Step oeis-a328959.R1.H1: hypothesis H1 of reduction oeis-a328959.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := a 1 = -1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a328959_R1.H1 := by
  (try unfold OMA.R_oeis_a328959_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a328959_R1.H1, OMA.S_oeis_a328959.a]); decide +kernel; done)
    | (delta OMA.R_oeis_a328959_R1.H1 OMA.S_oeis_a328959.a; decide +kernel; done)
