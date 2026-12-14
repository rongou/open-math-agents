import OMAStatements.S_oeis_a147639

open OMA.S_oeis_a147639 UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a147639.main := by
  intro h
  have hr : radical (5 * 27 * 32 : ℕ) = 30 := by
    rw [Nat.radical_eq_prod_primeFactors, show (5 * 27 * 32 : ℕ) = 5 * 3 ^ 3 * 2 ^ 5 by rfl,
      Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.prime_five.primeFactors, Nat.prime_three.primeFactors, Nat.prime_two.primeFactors]
    decide
  have hm : 1 < merit 5 27 32 := by
    rw [merit, hr, lt_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 + ε < merit 5 27 32 := ⟨(merit 5 27 32 - 1) / 2, by linarith, by linarith⟩
  refine ((Set.finite_Iic 32).union ((h ε hε).image fun t => t.2.2)).subset fun c ⟨a, b, ⟨⟨ha, hb, hs, hco⟩, _⟩, _, hl⟩ => ?_
  by_cases hc : c ≤ 32
  · exact .inl hc
  have k := he.trans (hl 5 27 32 (by omega) ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, 5, rfl⟩)
  have r : (1 : ℝ) < (radical (a * b * c) : ℕ) :=
    mod_cast Nat.one_lt_radical_iff.mpr (Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)))
  rw [merit, lt_div_iff₀ (Real.log_pos r), ← Real.log_rpow (by linarith)] at k
  exact .inr ⟨(a, b, c), ⟨⟨ha, hb, hs, hco⟩, (Real.log_lt_log_iff (by positivity) (Nat.cast_pos.2 (by omega : 0 < c))).mp k⟩, rfl⟩
