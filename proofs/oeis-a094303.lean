import OMAStatements.S_oeis_a094303

open OMA.S_oeis_a094303 in
theorem OMA.solution : type_of% @OMA.S_oeis_a094303.main := by
  have hs k : companion (k + 2) = (state (k + 1)).swap := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [companion, ih]
      nth_rw 2 [state]
      cases state (k + 1)
      simp [Nat.mul_comm]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, u, companion.eq_2 (k + 2), hs]
