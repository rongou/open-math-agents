import OMAReductions.R_oeis_a082607_R1

open OMA.S_oeis_a082607

-- a (n+1) differs from every earlier term by definition; a n * a (n-1) = s² + 1 makes s a square
-- root of -1 modulo a n.
theorem OMA.solution : OMA.R_oeis_a082607_R1.H1 := fun a ha => ⟨fun i j hij => by
    by_contra h
    rcases Nat.lt_or_gt_of_ne h with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exacts [(ha.2 _).1.1 i (by omega) hij, (ha.2 _).1.1 j (by omega) hij.symm], fun n => by
  rcases n with _ | m
  · rw [ha.1]
    exact ⟨one_pos, 0, Subsingleton.elim _ _⟩
  obtain ⟨s, hs⟩ := (ha.2 m).1.2
  exact ⟨by nlinarith, s, eq_neg_of_add_eq_zero_left
    (by simpa using congrArg (Nat.cast : ℕ → ZMod (a (m + 1))) hs.symm)⟩⟩
