import OMAStatements.S_oeis_a374105

theorem OMA.solution : type_of% @OMA.S_oeis_a374105.main := by
  intro k p hp h
  have L : ∀ x r : ℕ, r % 3 ≠ 0 → x^2+x+1 ∣ (x^r)^2+x^r+1 := by
    intro x r hr
    rw [← ZMod.natCast_eq_zero_iff, ← pow_mul]
    have h := ZMod.natCast_self (x^2+x+1)
    push_cast at h ⊢
    have E n : (x : ZMod (x^2+x+1))^(3*n) = 1 := by
      rw [pow_mul, show (x : ZMod (x^2+x+1))^3 = 1 by linear_combination (↑x - 1) * h, one_pow]
    obtain ⟨t, rfl | rfl⟩ : ∃ t, r = 3*t+1 ∨ r = 3*t+2 := ⟨r/3, by omega⟩
    · simp only [show (3*t+1)*2 = 3*(2*t)+2 by ring, pow_add, E]; linear_combination h
    · simp only [show (3*t+2)*2 = 3*(2*t+1)+1 by ring, pow_add, E]; linear_combination h
  rw [show 9^k = (3^k)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h
  have K : k % 3 ≠ 0 := by
    intro h0
    have A : 3^k % 13 = 1 := by rw [← Nat.div_add_mod k 3, h0, add_zero, pow_mul, Nat.pow_mod]; norm_num
    obtain ⟨m, e⟩ : ∃ m, 3^k = 13*m+1 := ⟨3^k/13, by omega⟩
    rw [e] at h
    ring_nf at h
    omega
  have := hp.two_le
  have hk : 2 ≤ k := by
    by_contra! c
    interval_cases k <;> simp_all
  by_contra hn
  obtain ⟨r, hr⟩ := Nat.minFac_dvd k
  have M : ∀ a b, a * b = k → b % 3 ≠ 0 := fun a b e h3 => K (by rw [← e, Nat.mul_mod, h3]; simp)
  obtain ⟨u, hu⟩ : 13 ∣ _ := L 3 _ (M r _ ((mul_comm r _).trans hr.symm))
  have B := L (3^k.minFac) r (M _ r hr.symm)
  rw [← pow_mul 3 k.minFac r, ← hr, h, hu, mul_dvd_mul_iff_left (by norm_num)] at B
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 3) ((Nat.not_prime_iff_minFac_lt hk).1 hn)
  have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
  rcases (Nat.dvd_prime hp).1 B with rfl | rfl <;> nlinarith
