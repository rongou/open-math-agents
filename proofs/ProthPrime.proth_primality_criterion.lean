import FormalConjectures.Wikipedia.ProthPrime

/-! Proth's criterion. Any odd prime divisor of the candidate divides a number
of the form `b ^ (2 ^ m) + 1`, so it is one modulo `2 ^ (m + 1)`. -/

theorem OMA.solution : type_of% @ProthPrime.proth_primality_criterion := by
  rintro N ⟨k, _ | m, hk, _, hkn, rfl⟩
  · omega
  have hpow : k * 2 ^ (m + 1) = 2 * (k * 2 ^ m) := by ring
  have hpos : 0 < k * 2 ^ m := Nat.mul_pos hk.pos (by positivity)
  generalize hN : k * 2 ^ (m + 1) + 1 = N
  have oddN : Odd N := ⟨k * 2^m, by omega⟩
  refine ⟨fun hp => ?_, fun ⟨a, ha⟩ => ?_⟩
  · have := Fact.mk hp
    have hc : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
    exact ⟨a, by simpa [ha, ZMod.card, show (N-1)/2 = N/2 by omega] using
      (quadraticChar_eq_pow_of_char_ne_two' hc a).symm⟩
  · by_contra hnp
    have hq := Nat.minFac_prime (by omega : N ≠ 1)
    have hqd := Nat.minFac_dvd N
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have : NeZero N := ⟨by omega⟩
    have hd : N ∣ (a.val ^ k) ^ (2 ^ m) + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val, ← pow_mul, show k * 2^m = (N-1)/2 by omega, ha]
      simp
    obtain ⟨c | c, hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hq
      (oddN.ne_two_of_dvd_nat hqd) (hqd.trans hd)
    · exact hq.ne_one (by simpa using hc)
    · rw [Nat.succ_mul] at hc
      have bound : 2 ^ (m+1) + 1 ≤ N.minFac := by omega
      nlinarith [Nat.mul_self_le_mul_self bound, Nat.mul_le_mul_right (2 ^ (m+1)) hkn.le]
