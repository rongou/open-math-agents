import OMAReductions.R_mo_483085_R1


-- Step mo-483085.R1.H2: hypothesis H2 of reduction mo-483085.R1.
-- The body below is the merged root proof proofs/mo-483085.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> OMA.root); its import of the statement module is dropped
-- because OMAReductions.R_mo_483085_R1 already imports it. All credit for the mathematics goes to the
-- author of that proof. H2 is a top-level conjunct of the root statement, so it is the
-- projection OMA.root.2.
-- Credit: @Dugongue

open OMA.S_mo_483085

private lemma pow_lin {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 = 0) :
    ∀ k : ℕ, (1 - z) ^ k = 1 - k * z
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_lin z hz k, Nat.cast_succ]; linear_combination (k : R) * hz

private lemma q_odd (n : ℕ) (hn : Odd n) (hn1 : 1 < n) : a (W n) % 2 = 1 := by
  rcases eq_or_ne n 3 with rfl | hn3
  · norm_num [a, W, Nat.totient_prime (by decide : Nat.Prime 3)]
  have hn5 : 5 ≤ n := by have := Nat.odd_iff.mp hn; omega
  have h3 : 3 ∣ 2 ^ n + 1 := (ZMod.natCast_eq_zero_iff _ _).mp
    (by push_cast; rw [show (2 : ZMod 3) = -1 by decide, hn.neg_one_pow, neg_add_cancel])
  let m := W n
  have hm : 3 * m = 2 ^ n + 1 := Nat.mul_div_cancel' h3
  have hm2 : 2 < m := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn5; omega
  have hmodd : Odd m := by have : 2 ∣ (2 : ℕ) ^ n := dvd_pow_self 2 (by omega); rw [Nat.odd_iff]; omega
  have h4 : (4 : ZMod m) ^ n = 1 := by
    have hz := congrArg (Nat.cast (R := ZMod m)) hm
    push_cast at hz; rw [ZMod.natCast_self, mul_zero] at hz
    have h2 : (2 : ZMod m) ^ n = -1 := eq_neg_of_add_eq_zero_left hz.symm
    calc (4 : ZMod m) ^ n = ((2 : ZMod m) ^ n) ^ 2 := by rw [← pow_right_comm]; norm_num
      _ = 1 := by rw [h2]; ring
  have hord : orderOf (4 : ZMod m) = n := by
    set d := orderOf (4 : ZMod m)
    have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, h4⟩)
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one h4
    by_contra hne
    have hk3 : 3 ≤ k := by
      have hko := Nat.odd_iff.mp ((Nat.odd_mul.mp (hk ▸ hn)).2)
      by_contra! hlt; have hk1 : k = 1 := by omega
      exact hne (by rw [hk, hk1, mul_one])
    have hpb := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 * d + 2 ≤ n by nlinarith)
    rw [pow_add, pow_mul] at hpb
    have hsm : 4 ^ d < m := by norm_num at hpb; omega
    have hp1 : 1 < 4 ^ d := one_lt_pow₀ (by decide) (by omega)
    have hdv : m ∣ 4 ^ d - 1 := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_sub hp1.le]; push_cast; exact sub_eq_zero.mpr (pow_orderOf_eq_one _))
    have := Nat.le_of_dvd (by omega) hdv; omega
  obtain ⟨p, hp⟩ := Nat.totient_even hm2
  have heu := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hmodd.coprime_two_left)
  have hp4 : (4 : ZMod m) ^ p = 1 := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at heu
    rwa [hp, ← two_mul, pow_mul, show (2 : ZMod m) ^ 2 = 4 by norm_num] at heu
  obtain ⟨q, hq⟩ : n ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hp4
  have hphi : m.totient = n * (2 * q) := by rw [hp, hq]; ring
  have hq0 : 0 < q := by
    have ht := Nat.totient_pos.mpr (by omega : 0 < m)
    exact Nat.pos_of_ne_zero fun h0 => by simp [hphi, h0] at ht
  have h6 : 6 * q < m := by have := Nat.totient_lt m (by omega); nlinarith
  have hmsq : (m : ZMod (m ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hb : (2 : ZMod (m ^ 2)) ^ n = 3 * m - 1 := by
    have hz := congrArg (Nat.cast (R := ZMod (m ^ 2))) hm; push_cast at hz; linear_combination -hz
  have hbs : ((2 : ZMod (m ^ 2)) ^ n) ^ 2 = 1 - 6 * m := by rw [hb]; linear_combination 9 * hmsq
  have hex : (2 : ZMod (m ^ 2)) ^ m.totient = 1 - 6 * q * m := by
    rw [hphi, pow_mul, pow_mul, hbs, pow_lin _ (by linear_combination 36 * hmsq)]; ring
  have hh : ((2 ^ m.totient - 1 : ℕ) : ZMod (m ^ 2)) = (((m - 6 * q) * m : ℕ) : ZMod (m ^ 2)) := by
    rw [Nat.cast_sub (one_le_pow₀ (by decide)), Nat.cast_mul, Nat.cast_sub h6.le]
    push_cast; linear_combination hex - hmsq
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
  rw [Nat.mod_eq_of_lt (show (m - 6 * q) * m < m ^ 2 by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))] at hmod
  unfold a; rw [hmod, Nat.mul_div_cancel _ (by omega)]
  have := Nat.odd_iff.mp hmodd; omega

theorem OMA.root : type_of% @OMA.S_mo_483085.main :=
  ⟨q_odd, fun n hn h1 h0 => by have := q_odd n hn h1; simp [h0] at this⟩

/-- Step H2: the corresponding conjunct of the proved root statement. -/
theorem OMA.solution : OMA.R_mo_483085_R1.H2 := OMA.root.2
