import OMAStatements.S_oeis_a036492
import Mathlib

-- Problem: oeis-a036492
-- Upstream: https://oeis.org/A036492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a036492.main) := by
  intro h
  have h4 := h 1 0 0 4 (by norm_num) (by norm_num)
  have hle : Fintype.card (Nat.Partition 4) ≤ 8 := by
    have := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := 4))
    rw [composition_card] at this
    simpa using this
  have hpos : 0 < Fintype.card (Nat.Partition 4) := Fintype.card_pos
  norm_num at h4
  have := Nat.le_of_dvd hpos h4
  omega
