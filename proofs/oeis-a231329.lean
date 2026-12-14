import OMAStatements.S_oeis_a231329

-- n even gives 19^n + 4^n ≡ 2^(2n+1) mod 23, impossible; n = a b with 1 < a < n gives a factorization.
theorem OMA.solution : type_of% @OMA.S_oeis_a231329.main := by
  rintro n ⟨hdvd, hprime⟩
  have hodd : Odd n := by
    by_contra hn
    have hz : ((19 ^ n + 4 ^ n : ℕ) : ZMod 23) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    rw [show (19 : ZMod 23) = -4 by decide, (Nat.not_odd_iff_even.mp hn).neg_pow, ← two_mul] at hz
    have h : (2 : ZMod 23) ≠ 0 ∧ (4 : ZMod 23) ≠ 0 := by decide
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact mul_ne_zero h.1 (pow_ne_zero _ h.2) hz
  by_contra hnp
  have hn1 : n ≠ 1 := by rintro rfl; norm_num at hprime
  have := hodd.pos
  obtain ⟨a, ⟨b, rfl⟩, ha1, han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  obtain ⟨c, hc⟩ := Odd.nat_add_dvd_pow_add_pow 19 4 (Nat.odd_mul.1 hodd).1
  obtain ⟨d, hd⟩ : 19 ^ a + 4 ^ a ∣ 19 ^ (a * b) + 4 ^ (a * b) := by
    rw [pow_mul, pow_mul]; exact Odd.nat_add_dvd_pow_add_pow _ _ (Nat.odd_mul.1 hodd).2
  rw [hd, hc, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)] at hprime
  have := Nat.pow_le_pow_right (by decide : 0 < 19) ha1
  have := Nat.pow_lt_pow_right (by decide : 1 < 19) han
  have := Nat.pow_le_pow_right (by decide : 0 < 4) han.le
  have : 0 < 4 ^ a := by positivity
  rcases Nat.prime_mul_iff.1 hprime with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h, mul_one] at hd; omega
  · subst h; omega
