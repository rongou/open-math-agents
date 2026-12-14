import OMAStatements.S_oeis_a367121

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a367121.main := by
  intro n
  unfold OMA.S_oeis_a367121.a
  rw [Nat.cast_div (Nat.dvd_of_mod_eq_zero ?_) (by decide)]
  · push_cast
    ring
  · rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
      simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
