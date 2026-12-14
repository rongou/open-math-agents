import OMAReductions.R_oeis_a294652_R1

-- Step oeis-a294652.R1.H1: hypothesis H1 of reduction oeis-a294652.R1
-- Credit: @mkahugu
-- H1 := ∀ k : ℕ, 446 < k → k ≤ 460 → digsum (4 ^ k - 1) < 3 * k

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  -- Method: the 14 cases k = 447..460 are checked by kernel evaluation of the digit sum of 4^k - 1.
  intro k h1 h2
  interval_cases k <;> decide +kernel

