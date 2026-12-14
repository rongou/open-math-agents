import OMAStatements.S_oeis_a267445

open OMA.S_oeis_a267445

/-! The local rules have complementary outputs whether or not all three
input bits are flipped. -/
private lemma step_flip (s : ℤ → Bool) (x : ℤ) (flip : Bool) :
    step 129 (fun y => s y ^^ flip) x = !step 126 s x := by
  unfold step
  dsimp only
  generalize s (x - 1) = l, s x = c, s (x + 1) = r
  decide +revert

theorem OMA.solution : type_of% @OMA.S_oeis_a267445.main := by
  have rows (k : ℕ) : state 129 (k + 1) = fun x => !state 126 (k + 1) x := by
    induction k with
    | zero => funext x; simpa [state] using step_flip (state 126 0) x false
    | succ k ih =>
      funext x
      rw [state.eq_2, state.eq_2 126 (k + 1), ih]
      simpa using step_flip (state 126 (k + 1)) x true
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, b, rows, ← Bool.cond_eq_ite, Bool.cond_not]
