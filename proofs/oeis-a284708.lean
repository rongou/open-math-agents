import OMAStatements.S_oeis_a284708


open OMA.S_oeis_a284708 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284708.main := by
  rintro n hn p d ⟨hp, hd, hdp, h⟩
  have D : ∀ m ≤ n, m < p → primorial m ∣ d := fun m hm hmp =>
    Finset.prod_primes_dvd _ (by simp +contextual [Nat.prime_iff]) fun q hq => by_contra fun hqd => by
      simp at hq
      have := Fact.mk hq.2
      have := (Nat.prime_dvd_prime_iff_eq hq.2 (h _ ((ZMod.val_lt (-p / d : ZMod q)).trans_le (by omega)))).1
        (by rw [← ZMod.natCast_eq_zero_iff]; simp [*, ZMod.natCast_eq_zero_iff])
      omega
  refine (Nat.le_of_dvd hd (D n le_rfl (not_le.1 fun _ => ?_))).trans_lt hdp
  rcases lt_or_ge p n with hpn | _
  · nlinarith [(Nat.prime_dvd_prime_iff_eq hp (h p hpn)).1 ⟨1 + d, by ring⟩]
  have := (lt_primorial_self (by omega)).trans_le (Nat.le_of_dvd hd (D (n - 1) (by omega) (by omega)))
  omega
