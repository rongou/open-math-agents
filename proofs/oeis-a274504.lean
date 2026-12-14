import OMAStatements.S_oeis_a274504

theorem OMA.solution : type_of% @OMA.S_oeis_a274504.main := by
  intro p _
  rw [OMA.S_oeis_a274504.kronecker, Nat.factorization_def _ Nat.prime_two,
    show padicValNat 2 14 = 1 by decide +kernel, pow_one]
  change ZMod.χ₈ (p : ZMod 8) * jacobiSym (p : ℤ) 7 ≠ 1 ↔ _
  rw [show (p : ZMod 8) = (p % 56 : ℕ) by rw [ZMod.natCast_eq_natCast_iff']; omega,
    jacobiSym.mod_left' (a₂ := ↑(p % 56)) (by omega)]
  have := Nat.mod_lt p (by decide : 0 < 56)
  interval_cases p % 56 <;> norm_num
