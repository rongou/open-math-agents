import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n p hn hc hodd hp hp5 hcop hbound hndvd
  have hmin : 3 ≤ n.minFac := by
    have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    by_contra hlt
    have he : n.minFac = 2 := by omega
    obtain ⟨c, hc2⟩ := he ▸ Nat.minFac_dvd n
    have := Nat.odd_iff.mp hodd
    omega
  have h21 : 21 ≤ n := by
    have := Nat.mul_le_mul (show 7 ≤ p + 2 by omega) hmin
    omega
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : p % 2 ≠ 0 := fun h0 => by
      have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have h3 : p % 3 ≠ 0 := fun h0 => by
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega
  have key : ∀ r : ℕ, n % p = r → r ^ 2 % p = 1 % p → p ∣ n ^ 2 - 1 := by
    intro r hr hr2
    apply (Nat.modEq_iff_dvd' (show 1 ≤ n ^ 2 by nlinarith)).mp
    change 1 % p = n ^ 2 % p
    rw [Nat.pow_mod, hr, hr2]
  have hne0 : n % p ≠ 0 := fun h0 =>
    hp.coprime_iff_not_dvd.mp hcop.symm (Nat.dvd_of_mod_eq_zero h0)
  have hne1 : n % p ≠ 1 := fun h1 => hndvd (key 1 h1 (by rw [one_pow]))
  have hnem : n % p ≠ p - 1 := by
    intro h1
    apply hndvd (key (p - 1) h1 _)
    obtain ⟨s, rfl⟩ : ∃ s, p = s + 2 := ⟨p - 2, by omega⟩
    have hs : (s + 2 - 1) ^ 2 = (s + 2) * s + 1 := by
      rw [show s + 2 - 1 = s + 1 by omega]
      ring
    rw [hs, Nat.mul_add_mod]
  have hlt := Nat.mod_lt n hp.pos
  obtain ⟨q, k, hq, hk, hqk, hfail⟩ :=
    h n p h21 hc hodd hmin hp hp6 (by omega) (by omega) hbound
  exact ⟨q ^ k, ⟨q, k, hq.prime, hk, rfl⟩, hqk, hfail⟩
