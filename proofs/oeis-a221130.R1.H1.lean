import OMAReductions.R_oeis_a221130_R1

theorem OMA.solution : OMA.R_oeis_a221130_R1.H1 := by
  intro n hn
  simp only [Set.mem_setOf_eq]
  intro i hi
  refine ⟨n + i, 2 ^ (n - 1 - i), by omega, Nat.one_le_two_pow,
    Nat.pow_lt_pow_right (by norm_num) (by omega), ?_⟩
  simp only [OMA.S_oeis_a221130.a]
  rw [← pow_add, show n - 1 - i + (n + i) = 2 * n - 1 by omega]
  ring
