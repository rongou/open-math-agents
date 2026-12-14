import OMAStatements.S_mo_282904

theorem OMA.solution : type_of% @OMA.S_mo_282904.main := by
  intro a b c d _ _ _ h
  have k (n : ℕ) : 3 ∣ n ↔ ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) n = 0 := by
    simp [ZMod.natCast_eq_zero_iff]
  have := congrArg ((↑) : ℕ → ZMod 9) h
  push_cast at this
  simp only [k]
  generalize (a : ZMod 9) = x, (b : ZMod 9) = y, (c : ZMod 9) = z, (d : ZMod 9) = w at *
  revert x y z w; decide
