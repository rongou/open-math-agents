import OMAReductions.R_oeis_a279732_R1_H1_R1
import Mathlib

-- Step oeis-a279732.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a279732.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a279732


theorem OMA.solution : OMA.R_oeis_a279732_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a279732_R1_H1_R1.H2
  intro j T c r r' s h1 h2
  rw [Nat.factorial_succ] at h2
  rw [show j + 2 = (j + 1) + 1 from rfl, Nat.factorial_succ (j + 1), Nat.factorial_succ]
  zify at h1 h2 ⊢
  linear_combination h2 - ((j:ℤ) + 1) * (j.factorial : ℤ) * h1
