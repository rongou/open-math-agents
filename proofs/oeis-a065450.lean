import OMAStatements.S_oeis_a065450

open OMA.S_oeis_a065450 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065450.main := by
  -- two steps at a time: the new squares at n + 6 are the two residues added to the partial sum
  have (n : ℕ) : reachable (n + 4) = partialSum (n + 4) ∧ reachable (n + 5) = partialSum (n + 5) := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 5 = n + 4 + 2 from rfl, reachable, ih.1, newSquares, partialSum, partialSum,
        Finset.sum_range_succ _ (n + 4 + 2), Finset.sum_range_succ _ (n + 4 + 1), residue, residue]
      split_ifs <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact (this k).1
