import OMAReductions.R_mo_511049_R1

theorem OMA.solution : OMA.R_mo_511049_R1.H1 := by
  intro m hm ⟨r, hr⟩ hq hd
  obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 2 := ⟨r - 1, by omega⟩
  set k := 2 * s + 2 with hk
  set q := 32 * s ^ 2 + 48 * s + 17 with hqd
  have hqe : 8 * k ^ 2 - 8 * k + 1 = q := by
    have : 8 * k ^ 2 = 32 * s ^ 2 + 64 * s + 32 := by rw [hk]; ring
    omega
  rw [hqe] at hq hd
  have := Fact.mk hq
  set x := 4 * s + 3 with hxd
  have h2m : (2 : ZMod q) ^ k = 1 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0; push_cast at h0; exact sub_eq_zero.1 h0
  have h2x : (2 : ZMod q) * (x : ZMod q) ^ 2 = 1 := by
    have hn := congrArg (Nat.cast : ℕ → ZMod q) (show 2 * x ^ 2 = q + 1 by rw [hqd, hxd]; ring)
    simpa [ZMod.natCast_self] using hn
  have hx2m : (x : ZMod q) ^ (2 * k) = 1 := by
    simpa [mul_pow, ← pow_mul, h2m] using congrArg (· ^ k) h2x
  have hpow : (x : ZMod q) ^ (q / 2) = 1 := by
    have hdiv : q / 2 = 2 * k * (4 * s + 2) := by
      rw [hk, show 2 * (2 * s + 2) * (4 * s + 2) = 16 * s ^ 2 + 24 * s + 8 by ring, hqd]; omega
    rw [hdiv, pow_mul, hx2m, one_pow]
  have hleg : ((legendreSym q (x : ℤ) : ℤ) : ZMod q) = 1 := by
    simpa [legendreSym.eq_pow] using hpow
  have hxo : Odd x := ⟨2 * s + 1, by omega⟩
  have hmod : (q : ℤ) % (x : ℤ) = (-1) % (x : ℤ) := by
    rw [show (q : ℤ) = -1 + (x : ℤ) * (2 * x) by push_cast [hqd, hxd]; ring, Int.add_mul_emod_self_left]
  rw [jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hxo,
    jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hxo, ZMod.χ₄_nat_three_mod_four (by omega)] at hleg
  have h20 : (2 : ZMod q) = 0 := by push_cast at hleg; linear_combination -hleg
  rw [h20, zero_mul] at h2x; exact zero_ne_one h2x
