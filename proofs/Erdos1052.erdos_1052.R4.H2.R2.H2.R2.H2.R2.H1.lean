import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2.H1 := by
  intro p q e hp hp3 hq he hpe hd
  have : Fact p.Prime := ⟨hp⟩
  let x := q ^ (e / p)
  have hpow : x ^ p = q ^ e := by
    rw [show x = q ^ (e / p) from rfl, ← pow_mul, Nat.div_mul_cancel hpe]
  rw [← hpow] at hd ⊢
  have hx : 1 < x := one_lt_pow₀ hq (by
    intro h
    have := Nat.div_mul_cancel hpe
    rw [h, zero_mul] at this
    omega)
  have hxdiv : p ∣ x + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa [Nat.cast_add, Nat.cast_pow, ZMod.pow_card] using h
  refine ⟨hxdiv, ?_⟩
  have hodd := hp.odd_of_ne_two (by omega)
  let S := ∑ i ∈ Finset.range p, (-(x : ℤ)) ^ i
  have hprod : S * (x + 1 : ℤ) = (x : ℤ) ^ p + 1 := by
    have h := geom_sum_mul (-(x : ℤ)) p
    rw [hodd.neg_pow] at h
    dsimp [S]
    linear_combination -h
  have hpx := Nat.le_of_dvd (by omega : 0 < x + 1) hxdiv
  have hbound : (p : ℤ) < S := by
    have h := pow_le_pow_right₀ (by exact_mod_cast hx.le : (1 : ℤ) ≤ x) (by omega : 3 ≤ p)
    have ha : (2 : ℤ) ≤ x := by exact_mod_cast hx
    have hb : (p : ℤ) ≤ x + 1 := by exact_mod_cast hpx
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_right (hh.trans hb) (by positivity : 0 ≤ (x : ℤ) + 1)
    have hc : (3 : ℤ) ≤ x := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (x : ℤ))]
  have hshift : (p : ℤ) ∣ -(x : ℤ) - 1 := by
    rw [show -(x : ℤ) - 1 = -(↑x + 1 : ℤ) by ring, dvd_neg]
    exact_mod_cast hxdiv
  obtain ⟨b, hb⟩ := hshift
  have hs : (p : ℤ) ^ 2 ∣ S - p := by
    have h := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b hodd
    rw [show 1 + (p : ℤ) * b = -x by linarith] at h
    simpa [S] using h
  obtain ⟨t, ht⟩ := hs
  let k := 1 + (p : ℤ) * t
  have hk : S = p * k := by dsimp [k]; nlinarith [ht]
  have hkpos : 1 < k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (p : ℤ))
    linarith
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd (n := k.toNat) (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hrki : (r : ℤ) ∣ k := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ k by omega)]
    exact_mod_cast hrk
  have hrp : r ≠ p := by
    intro heq
    subst r
    have h := dvd_sub hrki (dvd_mul_right (p : ℤ) t)
    have : (p : ℤ) ∣ 1 := by simpa [k] using h
    have : p ∣ 1 := by exact_mod_cast this
    exact hp.not_dvd_one this
  have hrs : (r : ℤ) ∣ S := hk ▸ dvd_mul_of_dvd_right hrki _
  have hrd : r ∣ x ^ p + 1 := by
    exact_mod_cast (hprod ▸ dvd_mul_of_dvd_left hrs (x + 1 : ℤ))
  let a := -(x : ZMod r)
  have ha : a ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    push_cast at h
    dsimp [a]
    rw [hodd.neg_pow]
    linear_combination -h
  have hne : a ≠ 1 := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd S r).mpr hrs
    have hh : -(x : ZMod r) = 1 := h
    simp [S, hh] at hz
    exact hrp ((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz) |>.resolve_left hr.ne_one)
  have ha0 : a ≠ 0 := by
    intro h
    simp [h, zero_pow hp.ne_zero] at ha
  have horder := ZMod.orderOf_dvd_card_sub_one ha0
  rw [orderOf_eq_prime ha hne] at horder
  have hr2 : r ≠ 2 := by
    rintro rfl
    norm_num at horder
    omega
  exact ⟨r, hr, (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨j, hj⟩ := hr.odd_of_ne_two hr2; exact ⟨j, by omega⟩) horder, hrd⟩
