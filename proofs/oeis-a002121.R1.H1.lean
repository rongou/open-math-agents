import OMAReductions.R_oeis_a002121_R1

-- Step oeis-a002121.R1.H1: hypothesis H1 of reduction oeis-a002121.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := OMA.S_oeis_a002121.a 303 < 0

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a002121_R1.H1 := by
  (try unfold OMA.R_oeis_a002121_R1.H1)
  first
    | (decide +kernel; done)
    | ((try simp only [OMA.R_oeis_a002121_R1.H1, OMA.S_oeis_a002121.tab, OMA.S_oeis_a002121.a]); decide +kernel; done)
    | (delta OMA.R_oeis_a002121_R1.H1 OMA.S_oeis_a002121.tab OMA.S_oeis_a002121.a; decide +kernel; done)
