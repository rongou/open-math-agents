import OMAStatements.S_oeis_a233656

open OMA.S_oeis_a233656

-- Verify the cyclic transition table, then induct directly on the index.
theorem OMA.solution : type_of% @OMA.S_oeis_a233656.main := by
  let d (n : ℕ) := pattern.getD (n % 20) 0
  have next : ∀ i : Fin 20, d (i.val + 1) = (3 * d i.val - 2 * (i.val : ℤ)) % 10 := by decide
  refine ⟨?_, by decide⟩
  intro n
  change a n % 10 = d n
  induction n with
  | zero => decide
  | succ n ih =>
    have h := next ⟨n % 20, Nat.mod_lt _ (by decide)⟩
    simp only [d, Nat.mod_add_mod, Nat.mod_mod, Fin.val_mk] at h ih ⊢
    rw [a, h]
    omega
