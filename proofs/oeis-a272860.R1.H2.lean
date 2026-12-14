import OMAReductions.R_oeis_a272860_R1

theorem OMA.solution : OMA.R_oeis_a272860_R1.H2 :=
  fun _ _ _ _ _ _ h1 h2 => (OMA.R_oeis_a272860_R1.unique_decomposition h1 h2).1
