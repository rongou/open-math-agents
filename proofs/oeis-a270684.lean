import OMAStatements.S_oeis_a270684

-- The two sides of the claimed recurrence at index 5 have different parity.
-- This builds on the counterexample in #28274 and its revision in #38617.
open OMA.S_oeis_a270684

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270684.main) := fun ⟨_, _, o, r, _⟩ => by
  have h := r 5 (by decide)
  rw [o 5 (by decide) (by decide), show a 1 = 7 by decide] at h
  omega
