import OMAReductions.R_oeis_a127441_R1_H2_R1

-- Shorter proof: the reduction module proves H1 itself (H1_holds, via exists_of_range),
-- so cite it instead of restating the explicit witness table.
theorem OMA.solution : OMA.R_oeis_a127441_R1_H2_R1.H1 :=
  OMA.R_oeis_a127441_R1_H2_R1.H1_holds
