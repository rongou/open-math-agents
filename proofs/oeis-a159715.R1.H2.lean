import OMAReductions.R_oeis_a159715_R1
import Mathlib

-- Step oeis-a159715.R1.H2: hypothesis H2 of reduction oeis-a159715.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a159715


theorem OMA.solution : OMA.R_oeis_a159715_R1.H2 := by
  unfold OMA.R_oeis_a159715_R1.H2
  intro n hn
  unfold OMA.S_oeis_a159715.a
  have : ¬ n < 2 := by omega
  rw [if_neg this]
  ring
