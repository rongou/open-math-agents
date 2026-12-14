import OMAReductions.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1

-- Step Mersenne.sq_dvd_mersenne_iff_isWieferichPrime.R1.H2
-- Credit: @scipher888

private lemma one_add_mul_pow_modEq (p t : ℕ) :
    ∀ k : ℕ, (1 + p * t) ^ k ≡ 1 + k * p * t [MOD p ^ 2]
  | 0 => by simp [Nat.ModEq]
  | k + 1 => by
    have ih := one_add_mul_pow_modEq p t k
    have hmul : (1 + p * t) ^ (k + 1) ≡ (1 + k * p * t) * (1 + p * t) [MOD p ^ 2] := by
      rw [pow_succ]
      exact ih.mul_right (1 + p * t)
    have hexp : (1 + k * p * t) * (1 + p * t) = (1 + (k + 1) * p * t) + p ^ 2 * (k * t ^ 2) := by
      ring
    have hdrop : (1 + (k + 1) * p * t) + p ^ 2 * (k * t ^ 2) ≡ 1 + (k + 1) * p * t [MOD p ^ 2] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    exact hmul.trans (hexp ▸ hdrop)

theorem OMA.solution : OMA.R_Mersenne_sq_dvd_mersenne_iff_isWieferichPrime_R1.H2 := by
  intro q p hq hp hdvd hw
  have h1q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have hq1 : 1 ≤ q := hq.one_lt.le
    have heven : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    have hsub : 2 ∣ 2 ^ q - (2 ^ q - 1) := Nat.dvd_sub heven hdvd
    have h1 : 2 ^ q - (2 ^ q - 1) = 1 := by omega
    rw [h1] at hsub
    omega
  have : Fact p.Prime := ⟨hp⟩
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
  obtain ⟨t, ht⟩ := hdvd
  have h2q : 2 ^ q = 1 + p * t := by
    have : mersenne q = 2 ^ q - 1 := rfl
    omega
  have hpow_mod : 2 ^ (p - 1) ≡ 1 + k * p * t [MOD p ^ 2] := by
    rw [hk, pow_mul, h2q]
    exact one_add_mul_pow_modEq p t k
  have hw_mod : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := hw.pow_modEq (by norm_num)
  have h1_mod : 1 + k * p * t ≡ 1 [MOD p ^ 2] := hpow_mod.symm.trans hw_mod
  have hdvd_sq : p ^ 2 ∣ k * p * t := by
    have h := (Nat.modEq_iff_dvd' (Nat.le_add_right 1 (k * p * t))).mp h1_mod.symm
    simpa using h
  have hdvd_kt : p ∣ k * t := by
    have h : p * p ∣ p * (k * t) := by
      have e1 : p * p = p ^ 2 := (sq p).symm
      have e2 : p * (k * t) = k * p * t := by ring
      rw [e1, e2]; exact hdvd_sq
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
  have hk_pos : 0 < k := by
    have := hp.two_le
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hk_lt : k < p := by
    have hq2 := hq.two_le
    have hp1 : p - 1 < p := by have := hp.two_le; omega
    nlinarith
  have hnot_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
  have hp_dvd_t : p ∣ t := (hp.dvd_mul.mp hdvd_kt).resolve_left hnot_k
  obtain ⟨u, rfl⟩ := hp_dvd_t
  refine ⟨u, ?_⟩
  rw [ht]; ring
