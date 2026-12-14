import OMAReductions.R_oeis_a352627_R1_H1_R1_H2_R1

-- Credit: @Aranduil

theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1_H2_R1.H1 := by
  intro p hp hr
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).2 hr
  let f (z : Fin (p.sqrt + 1) × Fin (p.sqrt + 1)) : ZMod p :=
    (z.1.val : ZMod p) + r * z.2.val
  have hc : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt + 1) × Fin (p.sqrt + 1)) := by
    simpa [Fintype.card_prod] using Nat.lt_succ_sqrt p
  obtain ⟨u, v, huv, hfv⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (u.1.val : ℤ) - v.1.val
  let y : ℤ := (u.2.val : ℤ) - v.2.val
  have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
    change (u.1.val : ZMod p) + r * u.2.val = v.1.val + r * v.2.val at hfv
    push_cast [x, y]
    linear_combination hfv
  have hzero : ((x ^ 2 + 2 * y ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hxy]
    linear_combination -(y : ZMod p) ^ 2 * hr
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 hzero
  have hxyp : 0 < x ^ 2 + 2 * y ^ 2 := by
    by_contra! h
    have hx : x = 0 := by nlinarith [sq_nonneg y, sq_nonneg x]
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg x]
    apply huv
    dsimp [x, y] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hs : p.sqrt ^ 2 < p := by
    apply lt_of_le_of_ne (Nat.sqrt_le' p)
    intro he
    exact (Nat.prime_iff_prime_int.mp hp).not_isSquare (by
      refine ⟨p.sqrt, ?_⟩
      exact_mod_cast (by simpa [pow_two] using he.symm))
  have hbound (a b : Fin (p.sqrt + 1)) :
      ((a.val : ℤ) - b.val) ^ 2 ≤ (p.sqrt : ℤ) ^ 2 := by
    have h₁ := a.isLt
    have h₂ := b.isLt
    have h₃ : 0 ≤ (p.sqrt : ℤ) - ((a.val : ℤ) - b.val) := by omega
    have h₄ : 0 ≤ (p.sqrt : ℤ) + ((a.val : ℤ) - b.val) := by omega
    nlinarith [mul_nonneg h₃ h₄]
  have hxs : x ^ 2 ≤ (p.sqrt : ℤ) ^ 2 := hbound u.1 v.1
  have hys : y ^ 2 ≤ (p.sqrt : ℤ) ^ 2 := hbound u.2 v.2
  have hs' : (p.sqrt : ℤ) ^ 2 < p := by exact_mod_cast hs
  have hlt : x ^ 2 + 2 * y ^ 2 < 3 * (p : ℤ) := by linarith
  obtain ⟨k, hk⟩ := hdvd
  have hpp : 0 ≤ (p : ℤ) := by positivity
  have hkpos : 0 < k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hpp h
    linarith
  have hkle : k < 3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hpp
    linarith
  rcases (show k = 1 ∨ k = 2 by omega) with hk1 | hk2
  · refine ⟨x.natAbs, y.natAbs, ?_⟩
    zify
    simpa only [Int.natCast_natAbs, sq_abs, hk1, mul_one] using hk
  · have hxd : (2 : ℤ) ∣ x ^ 2 := ⟨p - y ^ 2, by rw [hk2] at hk; linarith⟩
    obtain ⟨z, hz⟩ := Int.prime_two.dvd_of_dvd_pow hxd
    refine ⟨y.natAbs, z.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    rw [hk2, hz] at hk
    nlinarith
