import OMAReductions.R_oeis_a279144_R1_H2_R2_H2_R1
import Mathlib

-- Step oeis-a279144.R1.H2.R2.H2.R1.H1: direct kernel evaluation of the automaton (the kernel caches the repeated sub-evaluations of cell).


open OMA.S_oeis_a279144 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a279144_R1_H2_R2_H2_R1.H1
  decide +kernel
