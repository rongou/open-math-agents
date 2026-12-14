import OMAReductions.R_oeis_a243977_R1_H2_R1

-- Step oeis-a243977.R1.H2.R1.H2: runs of digit 1 in 71^k, odd lengths

theorem OMA.solution : OMA.R_oeis_a243977_R1_H2_R1.H2 := by
  intro m hm _
  exact OMA.R_oeis_a243977_R1_H2_R1.a243977_71_hasRun m hm
