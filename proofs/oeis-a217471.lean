import OMAStatements.S_oeis_a217471

theorem OMA.solution : type_of% @OMA.S_oeis_a217471.main := by
  have c (n : ℕ) : (Nat.fib (n + 1) : ℚ) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℚ) ^ 2 = (-1) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
      linear_combination -ih
  intro n
  induction n with
  | zero => simp [OMA.S_oeis_a217471.a]
  | succ m ih =>
    have hc := c (2 * m + 1)
    rw [Odd.neg_one_pow ⟨m, rfl⟩] at hc
    unfold OMA.S_oeis_a217471.a at *
    rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.mul_succ, Nat.fib_add_two (n := 2 * m + 1)]
    push_cast
    set u := (Nat.fib (2 * m + 1) : ℚ)
    set w := (Nat.fib (2 * m + 2) : ℚ)
    linear_combination (w * (20 * u ^ 2 + 20 * u * w + 40 * w ^ 2 - 25) / 44) * hc
