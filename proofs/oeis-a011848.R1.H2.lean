import OMAReductions.R_oeis_a011848_R1

-- Step oeis-a011848.R1.H2: hypothesis H2 of reduction oeis-a011848.R1
-- Credit: @azmiozgen
-- Proof: `candidates 2` is empty, because `triangular (2 - 2) = 0` and nothing is below 0.

theorem OMA.solution : OMA.R_oeis_a011848_R1.H2 := by
  intro k hk
  obtain ⟨-, h⟩ := hk
  have h0 : OMA.S_oeis_a011848.triangular (2 - 2) = 0 := by decide
  rw [h0] at h
  exact absurd h (Nat.not_lt_zero _)
