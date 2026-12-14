import OMAStatements.S_oeis_a349179

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349179.main) := by
  intro h
  have hzero : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a349179.rec_ k ∧ k < 36} :=
    ⟨fun m _ hm => (Nat.not_lt_zero m hm).elim, by decide⟩
  rw [h.1] at hzero
  simp at hzero
