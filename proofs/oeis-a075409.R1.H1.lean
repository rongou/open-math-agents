import OMAReductions.R_oeis_a075409_R1

-- Step oeis-a075409.R1.H1: hypothesis H1 of reduction oeis-a075409.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 8 → ∃ m : ℕ, m < n.factorial ∧ Nat.Prime (n.factorial - m) ∧ Nat.Prime (n.factorial + m)

theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  -- Method: case split on n in 2..8; for each n an explicit witness m (found by search) is given,
  -- and both primality claims are decided by norm_num after unfolding the factorial.
  intro n h2 h8
  interval_cases n
  · exact ⟨0, by norm_num [Nat.factorial]⟩
  · exact ⟨1, by norm_num [Nat.factorial]⟩
  · exact ⟨5, by norm_num [Nat.factorial]⟩
  · exact ⟨7, by norm_num [Nat.factorial]⟩
  · exact ⟨19, by norm_num [Nat.factorial]⟩
  · exact ⟨19, by norm_num [Nat.factorial]⟩
  · exact ⟨31, by norm_num [Nat.factorial]⟩

