import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1

-- Step Erdos324.erdos_324.variants.quintic.R1.H1.R1.H1
-- Credit: @shingokmg
-- Method: d = gcd(h, k), h = d h', k = d k' with gcd(h', k') = 1; d ∣ m gives h' k' = t², so h' and
-- k' are squares (Int.sq_of_gcd_eq_one), and k < h gives b < a.

theorem OMA.solution : OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1.H1 := by
  intro h k m hk hkh hm
  have hh : 0 < h := hk.trans hkh
  set d : ℕ := Int.gcd h k with hd
  have hd0 : 0 < d := Int.gcd_pos_of_ne_zero_left _ hh.ne'
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd0
  obtain ⟨h', hh'⟩ : (d : ℤ) ∣ h := Int.gcd_dvd_left h k
  obtain ⟨k', hk'⟩ : (d : ℤ) ∣ k := Int.gcd_dvd_right h k
  have hcop : Int.gcd h' k' = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := h) (j := k) (Int.gcd_pos_of_ne_zero_left _ hh.ne')
    rw [← hd] at this
    have e1 : h / (d : ℤ) = h' := by rw [hh']; exact Int.mul_ediv_cancel_left _ hdZ.ne'
    have e2 : k / (d : ℤ) = k' := by rw [hk']; exact Int.mul_ediv_cancel_left _ hdZ.ne'
    rwa [e1, e2] at this
  have hpos1 : 0 < h' := by
    rw [hh'] at hh; exact pos_of_mul_pos_right hh hdZ.le
  have hpos2 : 0 < k' := by
    rw [hk'] at hk; exact pos_of_mul_pos_right hk hdZ.le
  have hdm : (d : ℤ) ∣ m := by
    have : (d : ℤ) ^ 2 ∣ m ^ 2 := ⟨h' * k', by rw [hm, hh', hk']; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨t, ht⟩ := hdm
  have hprod : h' * k' = t ^ 2 := by
    have : (d : ℤ) ^ 2 * (h' * k') = (d : ℤ) ^ 2 * t ^ 2 := by
      have := hm; rw [ht, hh', hk'] at this; linear_combination -this
    exact mul_left_cancel₀ (pow_ne_zero 2 hdZ.ne') this
  obtain ⟨a0, ha0⟩ := Int.sq_of_gcd_eq_one hcop hprod
  have hcop' : Int.gcd k' h' = 1 := by rw [Int.gcd_comm]; exact hcop
  obtain ⟨b0, hb0⟩ := Int.sq_of_gcd_eq_one hcop' (by rw [mul_comm]; exact hprod)
  have ha : h' = a0 ^ 2 := by
    rcases ha0 with h1 | h1
    · exact h1
    · nlinarith [sq_nonneg a0]
  have hb : k' = b0 ^ 2 := by
    rcases hb0 with h1 | h1
    · exact h1
    · nlinarith [sq_nonneg b0]
  refine ⟨d, a0.natAbs, b0.natAbs, hd0, ?_, ?_, ?_, ?_, ?_⟩
  · have : b0 ≠ 0 := by rintro rfl; rw [hb] at hpos2; simp at hpos2
    exact Int.natAbs_pos.mpr this
  · have h1 : (d : ℤ) * b0 ^ 2 < (d : ℤ) * a0 ^ 2 := by rw [← ha, ← hb, ← hh', ← hk']; exact hkh
    have h2 : b0 ^ 2 < a0 ^ 2 := lt_of_mul_lt_mul_left h1 hdZ.le
    have h3 : (b0.natAbs : ℤ) ^ 2 < (a0.natAbs : ℤ) ^ 2 := by simpa [Int.natAbs_sq] using h2
    have h4 : b0.natAbs ^ 2 < a0.natAbs ^ 2 := by exact_mod_cast h3
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h4
  · have : Int.gcd (a0 ^ 2) (b0 ^ 2) = 1 := by rw [← ha, ← hb]; exact hcop
    rw [Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_pow] at this
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ two_ne_zero)
      (Nat.Coprime.coprime_dvd_right (dvd_pow_self _ two_ne_zero) this)
  · rw [hh', ha, Int.natAbs_sq]
  · rw [hk', hb, Int.natAbs_sq]
