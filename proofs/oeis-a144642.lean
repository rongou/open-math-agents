import OMAStatements.S_oeis_a144642

-- The witness is from OEIS. The previous proofs by @agchua and @SystemSculpt
-- use the same odd-prime obstruction for the quadratic form.
theorem OMA.solution : type_of% @OMA.S_oeis_a144642.main := fun H => by
  obtain ⟨x, y, m, h⟩ := H 3970902 (by decide)
  have hm : m < 34 := by
    by_contra! k
    have := Nat.fib_mono k
    have : Nat.fib 34 = 5702887 := by decide
    omega
  let ps := [5, 7, 13, 23, 29, 31, 37, 53, 61, 151, 461, 701, 733, 2543, 2879, 30869]
  obtain ⟨p, hp, h8, hd, hn⟩ := (by
    dsimp only [ps]
    decide : ∀ m < 34, let N := 8 * (3970902 - Nat.fib m) + 1
      ∃ p ∈ ps, (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N) m hm
  have := Fact.mk ((by norm_num [ps] : ∀ p ∈ ps, p.Prime) p hp)
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have e : 2 * (2 * x) ^ 2 + (2 * y + 1) ^ 2 = 8 * (3970902 - Nat.fib m) + 1 := by
    ring_nf at h ht ⊢
    omega
  rw [← e] at hd hn
  obtain ⟨a, b⟩ := legendreSym.prime_dvd_of_eq_neg_one (p := p) (a := -2)
    ((legendreSym.eq_neg_one_iff p).2 (by
      push_cast
      rw [ZMod.exists_sq_eq_neg_two_iff (by rintro rfl; omega)]
      omega))
    (x := (2 * y + 1 : ℕ)) (y := (2 * x : ℕ)) (by
      obtain ⟨c, hc⟩ := hd
      exact ⟨c, by push_cast; zify at hc; linear_combination hc⟩)
  exact hn (((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 b) 2).mul_left 2).add
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 a) 2))
