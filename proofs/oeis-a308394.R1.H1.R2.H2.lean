import OMAReductions.R_oeis_a308394_R1_H1_R2

-- Step oeis-a308394.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a308394.R1.H1.R1
-- Credit: @derek1403

/-!
The square family `q = c^2 + 2` is impossible: the reduction file already proves this as
`square_case` (via `square_gap`), so the step follows directly from it.
-/

theorem OMA.solution : OMA.R_oeis_a308394_R1_H1_R2.H2 :=
  OMA.R_oeis_a308394_R1_H1_R2.square_case
