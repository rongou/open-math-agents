import OMAStatements.S_oeis_a227281
import Mathlib

-- Problem: oeis-a227281
-- Upstream: https://oeis.org/A227281
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227281.main) := by
  intro h
  have hconstant : OMA.S_oeis_a227281.HasAPDifference 8 0 := by
    refine ⟨2, ?_⟩
    intro i hi
    simpa using Nat.prime_two
  have hpos : 0 < OMA.S_oeis_a227281.primorial 8 := by
    unfold OMA.S_oeis_a227281.primorial
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  exact (not_le_of_gt hpos) ((h 8 (by decide)).2 0 hconstant)
