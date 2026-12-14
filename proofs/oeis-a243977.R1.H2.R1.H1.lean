import OMAReductions.R_oeis_a243977_R1_H2_R1

-- Step oeis-a243977.R1.H2.R1.H1: runs of digit 1 in 71^k, even lengths

theorem OMA.solution : OMA.R_oeis_a243977_R1_H2_R1.H1 := by
  intro m hm _
  exact OMA.R_oeis_a243977_R1_H2_R1.a243977_71_hasRun m hm
