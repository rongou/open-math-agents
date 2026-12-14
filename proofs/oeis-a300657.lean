import OMAStatements.S_oeis_a300657

open ArithmeticFunction OMA.S_oeis_a300657 in
theorem OMA.solution : type_of% @OMA.S_oeis_a300657.main := by
  intro n hn
  rw [a, b, ← Nat.cons_self_properDivisors (by omega), Finset.sum_cons, add_eq_left,
    Finset.sum_eq_zero_iff]
  constructor
  · intro h
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right
      by_contra hp
      have hmin := (Nat.not_prime_iff_minFac_lt (by omega)).mp hp
      have hq := Nat.minFac_prime hn1
      have hz := h _ (Nat.mem_properDivisors.mpr ⟨Nat.minFac_dvd n, hmin⟩)
      rw [sigma_one_apply, Nat.Prime.sum_divisors hq, Nat.add_mod_left,
        Nat.mod_eq_of_lt hq.one_lt] at hz
      omega
  · rintro (rfl | hp)
    · simp
    · simp [hp.properDivisors]
