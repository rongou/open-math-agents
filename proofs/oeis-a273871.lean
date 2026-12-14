import OMAStatements.S_oeis_a273871

theorem OMA.solution : type_of% @OMA.S_oeis_a273871.main := by
  refine ⟨fun p => ⟨?_, fun ⟨hp, h⟩ => ⟨hp, by simpa using h 1⟩⟩, ?_⟩
  · rintro ⟨hp, hd⟩
    refine ⟨hp, fun k => ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    exact hd.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  · intro m hm
    refine ⟨hm, ?_⟩
    simp only [Nat.fermatNumber, Nat.add_sub_cancel]
    rw [← pow_mul 2, ← pow_succ, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have h : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    refine (dvd_mul_right (2 ^ 2 ^ (m + 1) + 1) (2 ^ 2 ^ (m + 1) - 1)).trans ?_
    rw [← Nat.sq_sub_sq, one_pow, ← pow_mul, mul_comm _ 2]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 h))
