import OMAReductions.R_oeis_a075469_R1

-- Step oeis-a075469.R1.H1: hypothesis H1 of reduction oeis-a075469.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 6 → ∃ m : ℕ, m < n ^ n ∧ Nat.Prime (n ^ n - m) ∧ Nat.Prime (n ^ n + m)

theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  -- Method: split into the five cases n = 2..6 and give an explicit m for each (found by a
  -- small search); norm_num checks m < n^n and that n^n - m and n^n + m are prime.
  intro n h2 h6
  interval_cases n
  · exact ⟨1, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨7, by norm_num⟩

