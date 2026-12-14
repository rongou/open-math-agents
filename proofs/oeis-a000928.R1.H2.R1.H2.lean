import OMAReductions.R_oeis_a000928_R1_H2_R1

-- Step oeis-a000928.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a000928.R1.H2.R1
-- Credit: @shenxicao

/-! The bridge is the parent reduction's proved `primeCounting_eq_card`. -/

theorem OMA.solution : OMA.R_oeis_a000928_R1_H2_R1.H2 :=
  OMA.R_oeis_a000928_R1.primeCounting_eq_card
