import OMAReductions.R_oeis_a304331_R1

-- The previous finite verification is credited to @josusanmartin.
-- Search five Fibonacci indices and calculate the squarefree remainder directly.

theorem OMA.solution : OMA.R_oeis_a304331_R1.H1 := by
  have checked : ∀ n ∈ List.range' 2 299,
      ∃ k ∈ List.range' 2 5, Nat.fib k < n ∧ Squarefree (n - Nat.fib k) := by
    decide +kernel
  intro n hn h
  obtain ⟨k, hk, hlt, hsf⟩ := checked n (List.mem_range'_1.2 (by omega))
  have hk' := List.mem_range'_1.1 hk
  exact ⟨k, n - Nat.fib k, by omega, by omega, hsf, by omega⟩
