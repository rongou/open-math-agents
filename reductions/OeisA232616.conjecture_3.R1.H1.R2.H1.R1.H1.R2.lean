import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1

-- Reduction OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2
-- Credit: @Ho2ru
--
-- For an odd square exponent n = t², factor z² - t². This excludes power-of-two
-- bases and gives a size restriction for bases coprime to t. The residue test
-- modulo 27 applies in both cases. The valuation obstruction on the nonsquare
-- branch also appears for the related conjecture in OeisA232616.conjecture_2.R2.

namespace A232616

/-- The power term is divisible by a strictly higher power of `p` than `n`. -/
theorem padicValNat_pow_add_of_dvd {p x n : ℕ} (hp : p.Prime) (hpx : p ∣ x) (hn : n ≠ 0) :
    padicValNat p (x ^ n + n) = padicValNat p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval : padicValNat p n < n :=
    (padicValNat_le_nat_log (p := p) n).trans_lt (Nat.log_lt_self p hn)
  have hnext : p ^ (padicValNat p n + 1) ∣ x ^ n :=
    pow_dvd_pow_of_dvd_of_le hpx (Nat.succ_le_of_lt hval)
  have hsum : x ^ n + n ≠ 0 := by omega
  apply le_antisymm
  · by_contra! hlt
    have hsum_dvd : p ^ (padicValNat p n + 1) ∣ x ^ n + n :=
      (padicValNat_dvd_iff_le hsum).mpr (Nat.succ_le_of_lt hlt)
    exact (pow_succ_padicValNat_not_dvd (p := p) hn)
      ((Nat.dvd_add_iff_right hnext).mpr hsum_dvd)
  · exact (padicValNat_dvd_iff_le hsum).mp
      (dvd_add (pow_dvd_pow_of_dvd_of_le hpx hval.le) pow_padicValNat_dvd)

/-- A prime divisor of `x` can occur in `n` only with even valuation if the sum is a square. -/
theorem even_padicValNat_of_pow_add_eq_sq {p x n z : ℕ} (hp : p.Prime)
    (hpx : p ∣ x) (hn : 1 < n) (h : x ^ n + n = z ^ 2) : Even (padicValNat p n) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn₀ : n ≠ 0 := by omega
  rw [← padicValNat_pow_add_of_dvd hp hpx hn₀, h, padicValNat.pow]
  exact even_two_mul _

end A232616

namespace A232616

private theorem odd_power_mod_three (x : ZMod 3) {n : ℕ} (hn : Odd n) : x ^ n = x := by
  by_cases h : x = 0
  · rw [h, zero_pow]
    obtain ⟨k, hk⟩ := hn
    omega
  have hs : x ^ 2 = 1 := (by decide +kernel : ∀ a : ZMod 3, a ≠ 0 → a ^ 2 = 1) x h
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, pow_mul, hs, one_pow, one_mul, pow_one]

theorem necessary_mod_twenty_seven {x z n : ℕ} (hn : Odd n) (hxn : (x + n) % 3 = 0)
    (hx : ¬ 3 ∣ x) (heq : x ^ n + n = z ^ 2) :
    (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9 := by
  have hzero : (x : ZMod 3) + (n : ZMod 3) = 0 := by
    rw [← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff (x + n) 3).mpr (Nat.dvd_iff_mod_eq_zero.mpr hxn)
  have h3 := congrArg (fun t : ℕ => (t : ZMod 3)) heq
  push_cast at h3
  rw [odd_power_mod_three _ hn, hzero] at h3
  have hz0 : (z : ZMod 3) = 0 :=
    (by decide +kernel : ∀ a : ZMod 3, a ^ 2 = 0 → a = 0) _ h3.symm
  have hz : z % 3 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff z 3).mp hz0)
  have hperiod : (x : ZMod 27) ^ 18 = 1 := by
    apply (by decide +kernel : ∀ a : ZMod 27, a.val % 3 ≠ 0 → a ^ 18 = 1)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd x (by decide : 3 ∣ 27)]
    exact fun h => hx (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hpow : (x : ZMod 27) ^ n = (x : ZMod 27) ^ (n % 18) := by
    conv_lhs => rw [← Nat.mod_add_div n 18, pow_add, pow_mul, hperiod, one_pow, mul_one]
  have h27 := congrArg (fun t : ℕ => (t : ZMod 27)) heq
  push_cast at h27
  rw [hpow] at h27
  have hz27 : (z : ZMod 27).val % 3 = 0 := by
    rwa [ZMod.val_natCast, Nat.mod_mod_of_dvd z (by decide : 3 ∣ 27)]
  have hres := (by decide +kernel : ∀ a : ZMod 27, a.val % 3 = 0 →
      (a ^ 2).val = 0 ∨ (a ^ 2).val = 9) _ hz27
  simpa only [← h27, ← Nat.cast_pow, ← Nat.cast_add, ZMod.val_natCast] using hres

end A232616

namespace A232616

theorem no_square_with_power_two {a t n z : ℕ} (ha : 0 < a) (hn : 9 ≤ n)
    (hodd : Odd n) (hnt : n = t ^ 2) : (2 ^ a) ^ n + n ≠ z ^ 2 := by
  intro heq
  have ht₂ : 2 ≤ t := by
    by_contra! ht
    have hs : t ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← hnt] at hs
    norm_num at hs
    omega
  have hnodd := Nat.odd_iff.mp hodd
  have htodd : t % 2 = 1 := by
    by_contra ht
    have hzero : t % 2 = 0 := by omega
    have hnzero : n % 2 = 0 := by
      rw [hnt, Nat.pow_mod, hzero]
    omega
  have hpos : 0 < (2 ^ a : ℕ) ^ n := by positivity
  have hzt : t < z := by
    by_contra! h
    have hs : z ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h 2
    omega
  let d := z - t
  have hdpos : 0 < d := by dsimp [d]; omega
  have hzd : z = t + d := by dsimp [d]; omega
  have hprod : d * (2 * t + d) = 2 ^ (a * n) := by
    have hs : (2 : ℕ) ^ (a * n) + t ^ 2 = (t + d) ^ 2 := by
      rw [pow_mul, ← hnt, ← hzd]
      exact heq
    nlinarith only [hs]
  have hdl : d ∣ (2 : ℕ) ^ (a * n) := ⟨2 * t + d, hprod.symm⟩
  have hdr : 2 * t + d ∣ (2 : ℕ) ^ (a * n) :=
    ⟨d, by simpa only [Nat.mul_comm] using hprod.symm⟩
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdl
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdr
  have hv₂ : 2 ≤ v := by
    by_contra! h
    have hs : (2 : ℕ) ^ v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hs
    omega
  have h4 : 4 ∣ 2 * t + d := by
    rw [hv, show (4 : ℕ) = 2 ^ 2 by decide]
    exact pow_dvd_pow 2 hv₂
  obtain ⟨w, hw⟩ := h4
  have hu₁ : 1 ≤ u := by
    by_contra! h
    have hu₀ : u = 0 := by omega
    simp only [hu₀, pow_zero] at hu
    omega
  have hu₂ : u < 2 := by
    by_contra! h
    have h4d : 4 ∣ d := by
      rw [hu, show (4 : ℕ) = 2 ^ 2 by decide]
      exact pow_dvd_pow 2 h
    obtain ⟨v, hv⟩ := h4d
    omega
  have hd₂ : d = 2 := by
    have hu_eq : u = 1 := by omega
    simpa only [hu_eq, pow_one] using hu
  have htn : t + 1 ≤ n := by
    have hmul : 2 * t ≤ t * t := Nat.mul_le_mul_right _ ht₂
    rw [← pow_two, ← hnt] at hmul
    omega
  have hgrow : 4 * n < (2 : ℕ) ^ n := by
    calc
      4 * n ≤ 16 * (n - 4) := by omega
      _ < 16 * 2 ^ (n - 4) :=
        Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
      _ = 2 ^ n := by
        rw [← show (2 : ℕ) ^ 4 = 16 by decide, ← pow_add,
          show 4 + (n - 4) = n by omega]
  have hpower : (2 : ℕ) ^ n ≤ 2 ^ (a * n) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n ha)
  rw [hd₂] at hprod
  omega

end A232616

namespace A232616

/-- In the coprime square-exponent case an even base is greater than `n^2 / 16`. -/
theorem square_exponent_size {x n z t : ℕ} (hx : 1 < x) (hn : 9 ≤ n)
    (hodd : Odd n) (hxe : Even x) (hnt : n = t ^ 2) (hc : x.Coprime t)
    (heq : x ^ n + n = z ^ 2) : n ^ 2 < 16 * x := by
  have hn0 : n ≠ 0 := by omega
  have ht3 : 3 ≤ t := by
    by_contra! h
    have he := Nat.pow_le_pow_left (show t ≤ 2 by omega) 2
    rw [← hnt] at he
    norm_num at he
    omega
  have htOdd : Odd t := by
    apply (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
    rwa [← hnt]
  have hzOdd : Odd z := by
    apply (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← heq]
    exact (hxe.pow_of_ne_zero hn0).add_odd hodd
  have htz : t < z := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    rw [← hnt, ← heq] at hp
    have hxpos : 0 < x ^ n := pow_pos (by omega) n
    omega

  let u := (z - t) / 2
  let v := u + t
  have hzu : z = 2 * u + t := by
    have htmod := Nat.odd_iff.mp htOdd
    have hzmod := Nat.odd_iff.mp hzOdd
    dsimp [u]
    omega
  have hu0 : 0 < u := by omega
  have hv0 : 0 < v := by dsimp [v]; omega
  have hprod : x ^ n = 4 * (u * v) := by
    have hp : x ^ n + t ^ 2 = (2 * u + t) ^ 2 := by
      rw [← hnt, ← hzu]
      exact heq
    dsimp [v]
    nlinarith only [hp]
  have hudvd : u ∣ x ^ n := ⟨4 * v, by rw [hprod]; ring⟩
  have hut : u.Coprime t := (hc.pow_left n).coprime_dvd_left hudvd
  have huv : u.Coprime v := Nat.coprime_self_add_right.mpr hut

  have factors : ∃ O E : ℕ, Odd O ∧ 0 < E ∧ O.Coprime E ∧
      O * (4 * E) = x ^ n ∧ (O = E + t ∨ E = O + t) := by
    rcases Nat.even_or_odd u with hu | hu
    · refine ⟨v, u, hu.add_odd htOdd, hu0, huv.symm, ?_, Or.inl rfl⟩
      rw [hprod]
      ring
    · refine ⟨u, v, hu, hv0, huv, ?_, Or.inr rfl⟩
      rw [hprod]
      ring
  obtain ⟨O, E, hO, hE, hOE, hOEprod, hdiff⟩ := factors
  have hO4 : O.Coprime 4 := by simpa using hO.coprime_two_right.pow_right 2
  have hcop : O.Coprime (4 * E) := hO4.mul_right hOE
  have huGcd : IsUnit (gcd O (4 * E)) := by
    rw [gcd_eq_nat_gcd, hcop.gcd_eq_one]
    exact isUnit_one
  have hvGcd : IsUnit (gcd (4 * E) O) := by
    rw [gcd_eq_nat_gcd, hcop.symm.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow huGcd hOEprod
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hvGcd
    (show (4 * E) * O = x ^ n by rw [mul_comm, hOEprod])
  have hab : a * b = x := by
    apply Nat.pow_left_injective hn0
    change (a * b) ^ n = x ^ n
    rw [mul_pow, ← ha, ← hb, hOEprod]
  have hgap : 4 * a ^ n = b ^ n + 4 * t ∨ b ^ n = 4 * a ^ n + 4 * t := by
    rw [← ha, ← hb]
    rcases hdiff with he | he
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hb2 : 2 ≤ b := by
    by_contra! h
    have hp := Nat.pow_le_pow_left (show b ≤ 1 by omega) n
    rw [one_pow, ← hb] at hp
    omega
  have htwice : 2 * n ≤ 2 ^ n := by
    have hp : n - 1 < (2 : ℕ) ^ (n - 1) := Nat.lt_two_pow_self
    calc
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left 2 (by omega)
      _ = 2 ^ ((n - 1) + 1) := (pow_succ' _ _).symm
      _ = _ := congrArg (fun k : ℕ => 2 ^ k) (by omega)
  have hsmall : 4 * t + 4 < 2 ^ n := by
    have hmul : 3 * t ≤ n := by
      rw [hnt, pow_two]
      exact Nat.mul_le_mul_right t ht3
    omega

  by_contra! hbound
  by_cases hone : a = 1
  · have hbp := Nat.pow_le_pow_left hb2 n
    simp only [hone, one_pow, mul_one] at hgap
    omega
  have ha2 : 2 ≤ a := by
    by_contra! h
    have hza : a = 0 := by omega
    simp [hza] at hab
    omega
  have halarge := hsmall.trans_le (Nat.pow_le_pow_left ha2 n)
  by_cases horder : b ≤ a
  · have hbp := Nat.pow_le_pow_left horder n
    omega
  have hsquare : (4 * a) ^ 2 ≤ n ^ 2 := by
    calc
      _ = 16 * (a * a) := by ring
      _ ≤ 16 * (a * b) := Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left a (by omega))
      _ ≤ _ := hab.symm ▸ hbound
  have haSize : 4 * a ≤ n := by
    by_contra! h
    exact (not_lt_of_ge hsquare) (Nat.pow_lt_pow_left h (by decide : (2 : ℕ) ≠ 0))
  have hbern : a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
    have hinteger : (a : ℤ) ^ n + (n : ℤ) * (a : ℤ) ^ (n - 1) ≤
        ((a : ℤ) + 1) ^ n := by
      simpa only [mul_one] using
        (pow_add_mul_le_add_pow (a := (a : ℤ)) (b := (1 : ℤ)) (by positivity) (by positivity) n)
    exact_mod_cast hinteger
  have hstep : 4 * a ^ n ≤ n * a ^ (n - 1) := by
    have hp : a ^ n = a * a ^ (n - 1) := by
      calc
        _ = a ^ ((n - 1) + 1) := congrArg (fun k : ℕ => a ^ k) (by omega)
        _ = _ := pow_succ' _ _
    rw [hp, ← mul_assoc]
    exact Nat.mul_le_mul_right _ haSize
  have hbp : (a + 1) ^ n ≤ b ^ n := Nat.pow_le_pow_left (by omega) n
  omega

end A232616

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2

/-- Square exponents with an even base having an odd prime factor. -/
def H1 : Prop :=
  ∀ x z n t : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    n = t ^ 2 → (¬ ∃ a : ℕ, x = 2 ^ a) → (x.Coprime t → n ^ 2 < 16 * x) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    x ^ n + n ≠ z ^ 2

/-- Nonsquare exponents having even valuation at every prime dividing the base. -/
def H2 : Prop :=
  ∀ x z n : ℕ, 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    ¬ IsSquare n → (∀ p : ℕ, p.Prime → p ∣ x → Even (padicValNat p n)) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    x ^ n + n ≠ z ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1.H1 := by
  intro hSquare hNonsquare x z n hx hz hn hn2 hxe h8 hxs h3 h5 heq
  have hOdd : Odd n := Nat.not_even_iff_odd.mp (fun he => hn2 (even_iff_two_dvd.mp he))
  have hn9 : 9 ≤ n := by omega
  have h27 (hx3 : ¬ 3 ∣ x) :
      (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9 :=
    A232616.necessary_mod_twenty_seven hOdd h3 hx3 heq
  by_cases hsq : IsSquare n
  · obtain ⟨t, ht⟩ := hsq
    have hnt : n = t ^ 2 := by simpa [pow_two] using ht
    have hBase : ¬ ∃ a : ℕ, x = 2 ^ a := by
      rintro ⟨a, ha⟩
      have haPos : 0 < a := by
        by_contra! h
        have haZero : a = 0 := by omega
        simp [haZero] at ha
        omega
      exact A232616.no_square_with_power_two haPos hn9 hOdd hnt (by simpa [ha] using heq)
    have hSize (hc : x.Coprime t) : n ^ 2 < 16 * x :=
      A232616.square_exponent_size hx hn9 hOdd hxe hnt hc heq
    exact hSquare x z n t hx hz hn hn2 hxe h8 hxs h3 h5 hnt hBase hSize h27 heq
  · have hVal (p : ℕ) (hp : p.Prime) (hpx : p ∣ x) : Even (padicValNat p n) :=
      A232616.even_padicValNat_of_pow_add_eq_sq hp hpx hn heq
    exact hNonsquare x z n hx hz hn hn2 hxe h8 hxs h3 h5 hsq hVal h27 heq

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2
