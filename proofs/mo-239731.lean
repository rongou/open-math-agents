import OMAStatements.S_mo_239731

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  have heq : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, hbc.gcd_mul_right_cancel 2]
  refine ⟨heq, ?_⟩
  intro h2c
  rw [heq, h2c.gcd_eq_one, Nat.gcd_one_right]
