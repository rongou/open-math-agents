import OMAStatements.S_oeis_a316679

open OMA.S_oeis_a316679

-- The five-cycle from @sobrien032's original proof has no fixed point and stays below 8017.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a316679.main) := by
  intro h
  let S : Finset ℕ := {1376, 8016, 5346, 2970, 1650}
  have closed : ∀ n ∈ S, step n ∈ S ∧ step n ≠ n ∧ n ≤ 8016 := by decide
  have mem (k : ℕ) : orbit 1376 k ∈ S := by
    induction k with
    | zero => decide
    | succ k ih => exact (closed _ ih).1
  rcases h 1376 (by decide) with ⟨k, hk⟩ | inf
  · exact (closed _ (mem k)).2.1 hk
  · obtain ⟨k, hk⟩ := inf 8016
    exact (not_lt_of_ge (closed _ (mem k)).2.2) (hk k le_rfl)
