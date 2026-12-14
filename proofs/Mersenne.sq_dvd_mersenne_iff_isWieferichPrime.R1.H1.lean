import OMAReductions.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1

-- Step Mersenne.sq_dvd_mersenne_iff_isWieferichPrime.R1.H1
-- Credit: @scipher888

theorem OMA.solution : OMA.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1.H1 := by
  intro q p hq hp hdvd hsq
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have hq1 : 1 ≤ q := hq.one_lt.le
    have heven : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    have hsub : 2 ∣ 2 ^ q - (2 ^ q - 1) := Nat.dvd_sub heven hdvd
    have h1 : 2 ^ q - (2 ^ q - 1) = 1 := by omega
    rw [h1] at hsub
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod_p : 2 ^ q ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' h1q).mpr hdvd).symm
  have hpow_zmod : (2 : ZMod p) ^ q = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2 ^ q) 1 p).mpr hmod_p
    simpa using h
  have hord_dvd : orderOf (2 : ZMod p) ∣ q := orderOf_dvd_of_pow_eq_one hpow_zmod
  have hord_ne1 : orderOf (2 : ZMod p) ≠ 1 := by
    intro h1
    have h2eq1 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp h1
    have hmod1 : 2 ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff 2 1 p).mp (by simpa using h2eq1)
    have hd1 : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod1.symm
    have hp1 : p ≤ 1 := Nat.le_of_dvd (by omega) hd1
    have := hp.two_le
    omega
  have hord_eq : orderOf (2 : ZMod p) = q :=
    (hq.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hd2
    have := hp.two_le
    omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hq_dvd : q ∣ p - 1 := by
    rw [← hord_eq]
    exact orderOf_dvd_of_pow_eq_one hflt
  obtain ⟨k, hk⟩ := hq_dvd
  have hmod_sq : 2 ^ q ≡ 1 [MOD p ^ 2] := ((Nat.modEq_iff_dvd' h1q).mpr hsq).symm
  have hpow_sq : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    rw [hk, pow_mul]
    simpa using hmod_sq.pow k
  exact IsWieferichPrimeBase.of_pow_modEq hp hpow_sq
