import OMAReductions.R_mo_134257_R1_H2_R1

/-!
# Proof of Step `mo-134257.R1.H2.R1.H1`

Proves `OMA.R_mo_134257_R1_H2_R1.H1` unconditionally:
1. Bidirectional upgraded `2`-adic Euler-reciprocity valuation locks
   `2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1` and
   `2 ^ (padicValNat 2 a + 4) ∣ (r ^ b) ^ 2 - 1` combining Euler's criterion and quadratic
   reciprocity at index `8`.
2. Complete unconditional exclusion of mutual `p, r ≡ ±3 (mod 8)` prime pairs across all `(a, b)`.
3. Bidirectional even-exponent mod-`24` congruence locks at index `6`.
4. Bidirectional `{3, 5, 7}`-adic valuation locks across indices `3, 5, 6, 7, 10` (including the
   `≡ 1 (mod 7)` Taylor valuation lift).
5. Bidirectional multiplicative order bounds and small-exponent exclusions:
   `a = 2 → r < p ∧ 3 ≤ ord_p(r) ∧ 5 ≤ b ∧ b ≠ 6` (eliminating `a = 2, b = 6` via the exact
   Bezout resultant `Res(r^4 + 1, (r^2 ± r + 1)^4 + 1) = 8`) and
   `b = 2 → p < r ∧ Odd a ∧ 5 ≤ a ∧ 5 ≤ ord_r(p)`.
6. Sharp proper-prime-power threshold `2209 ≤ p ^ a`, eliminating all `23` proper odd prime powers
   below `47 ^ 2 = 2209` for all exponents `b`.
-/

namespace OMA.P_mo_134257_R1_H2_R1_H1

private lemma mod_eq_one_of_primeFactors_mod_eq_one {M : ℕ} (hM : 1 < M) :
    ∀ N : ℕ, 0 < N → (∀ s ∈ N.primeFactors, s % M = 1) → N % M = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNp hall
    by_cases h1 : N = 1
    · subst h1
      exact Nat.mod_eq_of_lt hM
    · let s := N.minFac
      have hsp := Nat.minFac_prime h1
      have hsd := Nat.minFac_dvd N
      have hmul := Nat.mul_div_cancel' hsd
      have hsm := hsp.mem_primeFactors hsd hNp.ne'
      have hkp : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hNp hsd) hsp.pos
      have hlt : N / s < N := Nat.div_lt_self hNp hsp.one_lt
      have hkall : ∀ t ∈ (N / s).primeFactors, t % M = 1 := fun t ht =>
        hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hmul]⟩) hNp.ne')
      rw [← hmul, Nat.mul_mod, hall s hsm, ih (N / s) hlt hkp hkall, mul_one,
        Nat.mod_eq_of_lt hM]

private lemma prime_mod_pow_of_order_tower {p k s : ℕ} (hp : p.Prime) (hs : s.Prime)
    {x0 : ZMod s} (hfull : x0 ^ (p ^ (k + 1)) = 1) (hshort : x0 ^ (p ^ k) ≠ 1) :
    s % p ^ (k + 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact s.Prime := ⟨hs⟩
  have ho : orderOf x0 = p ^ (k + 1) := orderOf_eq_prime_pow hshort hfull
  have hx0 : x0 ≠ 0 := fun hz => by
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hfull
    exact zero_ne_one hfull
  have hdvd : p ^ (k + 1) ∣ s - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hx0
  obtain ⟨t, ht⟩ := hdvd
  have hs_eq : s = p ^ (k + 1) * t + 1 := by have := hs.two_le; omega
  have hp_gt1 : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
  rw [hs_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp_gt1]

private lemma gcd_strip_primeFactors {N p s : ℕ} (hp : p.Prime) (hN : 0 < N)
    (hnot_sq : ¬ p ^ 2 ∣ N) :
    s ∈ (N / Nat.gcd N p).primeFactors ↔ s.Prime ∧ s ∣ N ∧ s ≠ p := by
  have hg_dvd : Nat.gcd N p ∣ N := Nat.gcd_dvd_left N p
  have hg_dvd_p : Nat.gcd N p ∣ p := Nat.gcd_dvd_right N p
  have hg_pos : 0 < Nat.gcd N p := Nat.gcd_pos_of_pos_left p hN
  have hq_pos : 0 < N / Nat.gcd N p := Nat.div_pos (Nat.le_of_dvd hN hg_dvd) hg_pos
  rw [Nat.mem_primeFactors_of_ne_zero hq_pos.ne']
  refine and_congr_right fun hs => ?_
  rcases (Nat.dvd_prime hp).mp hg_dvd_p with hg1 | hgp
  · rw [hg1, Nat.div_one]
    have hnp : ¬ p ∣ N := fun h => hp.not_dvd_one (hg1 ▸ Nat.dvd_gcd h dvd_rfl)
    exact ⟨fun hd => ⟨hd, fun e => hnp (e ▸ hd)⟩, fun ⟨hd, _⟩ => hd⟩
  · rw [hgp]
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' (hgp ▸ hg_dvd)
    have hnp_q : ¬ p ∣ N / p := fun ⟨k, hk⟩ => hnot_sq ⟨k, by
      calc N = p * (N / p) := hmul.symm
        _ = p * (p * k) := by rw [hk]
        _ = p ^ 2 * k := by ring⟩
    constructor
    · intro hd
      exact ⟨hd.trans ⟨p, by rw [mul_comm, hmul]⟩, fun e => hnp_q (e ▸ hd)⟩
    · rintro ⟨hd, hne⟩
      have hcop : Nat.Coprime s p :=
        hs.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h))
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hd)

private lemma half_spec {x : ℕ} (hx : Odd x) :
    2 * ((x ^ 2 + 1) / 2) = x ^ 2 + 1 ∧ Odd ((x ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hx
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma half_four_spec {x : ℕ} (hx : Odd x) :
    2 * ((x ^ 4 + 1) / 2) = x ^ 4 + 1 ∧ Odd ((x ^ 4 + 1) / 2) := by
  obtain ⟨k, hk⟩ := hx.pow (n := 2)
  have hp : x ^ 4 + 1 = (x ^ 2) ^ 2 + 1 := by ring
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  rw [hp, hk]
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma two_adic_split {b : ℕ} (hb : 0 < b) :
    ∃ u : ℕ, b = 2 ^ padicValNat 2 b * u ∧ Odd u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ : 2 ^ padicValNat 2 b ∣ b := pow_padicValNat_dvd
  refine ⟨u, hu, ?_⟩
  by_contra hno
  obtain ⟨v, hv⟩ := Nat.not_odd_iff_even.mp hno
  have hdvd : 2 ^ (padicValNat 2 b + 1) ∣ b := ⟨v, by
    calc b = 2 ^ padicValNat 2 b * u := hu
      _ = 2 ^ padicValNat 2 b * (v + v) := by rw [hv]
      _ = 2 ^ (padicValNat 2 b + 1) * v := by ring⟩
  have hle := (padicValNat_dvd_iff_le hb.ne').mp hdvd
  omega

private lemma jacobiSym_and_mod_of_primeFactors {r M : ℕ} (hMe : Even M) (hM : 1 < M) :
    ∀ N : ℕ, 0 < N →
      (∀ s ∈ N.primeFactors, s % M = 1 ∧ jacobiSym (s : ℤ) r = (-1 : ℤ) ^ ((s - 1) / M)) →
      N % M = 1 ∧ jacobiSym (N : ℤ) r = (-1 : ℤ) ^ ((N - 1) / M) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNp hall
    by_cases h1 : N = 1
    · subst h1
      exact ⟨Nat.mod_eq_of_lt hM, by simp⟩
    · let s := N.minFac
      have hsp := Nat.minFac_prime h1
      have hsd := Nat.minFac_dvd N
      have hmul := Nat.mul_div_cancel' hsd
      have hsm := hsp.mem_primeFactors hsd hNp.ne'
      let K := N / s
      have hKp : 0 < K := Nat.div_pos (Nat.le_of_dvd hNp hsd) hsp.pos
      have hlt : K < N := Nat.div_lt_self hNp hsp.one_lt
      have hKall : ∀ t ∈ K.primeFactors,
          t % M = 1 ∧ jacobiSym (t : ℤ) r = (-1 : ℤ) ^ ((t - 1) / M) := fun t ht =>
        hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hmul]⟩) hNp.ne')
      obtain ⟨hs_mod, hs_j⟩ := hall s hsm
      obtain ⟨hK_mod, hK_j⟩ := ih K hlt hKp hKall
      let a := (s - 1) / M
      let c := (K - 1) / M
      have hs_eq : s = M * a + 1 := by
        have hdiv := Nat.mod_add_div s M
        rw [hs_mod] at hdiv
        have hq : a = s / M := by
          have hsub : s - 1 = M * (s / M) := by omega
          dsimp [a]
          rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
        rw [hq]; omega
      have hK_eq : K = M * c + 1 := by
        have hdiv := Nat.mod_add_div K M
        rw [hK_mod] at hdiv
        have hq : c = K / M := by
          have hsub : K - 1 = M * (K / M) := by omega
          dsimp [c]
          rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
        rw [hq]; omega
      have hN_eq : N = M * (M * a * c + a + c) + 1 := by
        calc N = s * K := hmul.symm
          _ = (M * a + 1) * (M * c + 1) := by rw [hs_eq, hK_eq]
          _ = M * (M * a * c + a + c) + 1 := by ring
      have hN_mod : N % M = 1 := by
        rw [hN_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM]
      have hN_div : (N - 1) / M = M * a * c + a + c := by
        have hsub : N - 1 = M * (M * a * c + a + c) := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨hN_mod, ?_⟩
      conv_lhs => rw [← hmul, Nat.cast_mul, jacobiSym.mul_left, hs_j, hK_j]
      rw [hN_div]
      obtain ⟨m0, hm0⟩ := hMe
      have hexp : M * a * c + a + c = 2 * (m0 * a * c) + (a + c) := by rw [hm0]; ring
      rw [hexp, pow_add, pow_mul, pow_add]
      norm_num
      rfl

private lemma upgraded_two_adic_lock {X r b : ℕ} (hXo : Odd X) (hro : Odd r) (hb : 0 < b)
    (hr_dvd : r ∣ X - 1)
    (hc8_sub : ∀ s ∈ ((X ^ 4 + 1) / 2).primeFactors,
      s ∈ (((r ^ b) ^ 4 + 1) / 2).primeFactors) :
    2 ^ (padicValNat 2 b + 4) ∣ X ^ 2 - 1 := by
  obtain ⟨u, hu_eq, hu_odd⟩ := two_adic_split hb
  set k := padicValNat 2 b
  have ⟨hhX8, hoX8⟩ := half_four_spec hXo
  have ⟨hhr8, hor8⟩ := half_four_spec (hro.pow (n := b))
  let M := 2 ^ (k + 3)
  have hM_gt1 : 1 < M := one_lt_pow₀ (by decide) (by omega)
  have hM_even : Even M := ⟨2 ^ (k + 2), by dsimp [M]; ring⟩
  have hs_all : ∀ s ∈ ((X ^ 4 + 1) / 2).primeFactors,
      s % M = 1 ∧ jacobiSym (s : ℤ) r = (-1 : ℤ) ^ ((s - 1) / M) := by
    intro s hs
    have hs' := hc8_sub s hs
    have hsp := Nat.prime_of_mem_primeFactors hs'
    have hsd_half := Nat.dvd_of_mem_primeFactors hs'
    have : Fact s.Prime := ⟨hsp⟩
    have hso : Odd s := hsp.odd_of_ne_two
      (fun e => hor8.not_two_dvd_nat (by rw [e] at hsd_half; exact hsd_half))
    have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
    have : Fact (2 < s) := ⟨lt_of_le_of_ne hsp.two_le (Ne.symm hne2)⟩
    have hdvd4 : s ∣ (r ^ u) ^ (2 ^ (k + 2)) + 1 := by
      have hp : (r ^ b) ^ 4 + 1 = (r ^ u) ^ (2 ^ (k + 2)) + 1 := by
        rw [hu_eq]
        have : 2 ^ k * u * 4 = u * 2 ^ (k + 2) := by ring
        simp only [← pow_mul, this]
      exact hp ▸ hsd_half.trans ⟨2, by rw [mul_comm, hhr8]⟩
    let w : ZMod s := (r : ZMod s) ^ u
    have hz : w ^ (2 ^ (k + 2)) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      have h0 : (((r ^ u) ^ (2 ^ (k + 2)) + 1 : ℕ) : ZMod s) = 0 :=
        (ZMod.natCast_eq_zero_iff _ s).mpr hdvd4
      dsimp [w]
      push_cast at h0
      exact h0
    have hfull : w ^ M = 1 := by
      have hp : M = 2 ^ (k + 2) * 2 := by dsimp [M]; ring
      rw [hp, pow_mul, hz]
      norm_num
    have hs_mod : s % M = 1 :=
      prime_mod_pow_of_order_tower Nat.prime_two hsp hfull (hz ▸ ZMod.neg_one_ne_one)
    refine ⟨hs_mod, ?_⟩
    let t := (s - 1) / M
    have hs_eq : s = M * t + 1 := by
      have hdiv := Nat.mod_add_div s M
      rw [hs_mod] at hdiv
      have hq : t = s / M := by
        have hsub : s - 1 = M * (s / M) := by omega
        dsimp [t]
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      rw [hq]; omega
    have hs_div2 : s / 2 = 2 ^ (k + 2) * t := by
      have h2s : s = 2 * (2 ^ (k + 2) * t) + 1 := by
        calc s = M * t + 1 := hs_eq
          _ = 2 * (2 ^ (k + 2) * t) + 1 := by dsimp [M]; ring
      omega
    have hs4 : s % 4 = 1 := by
      have h4s : s = 4 * (2 ^ (k + 1) * t) + 1 := by
        calc s = M * t + 1 := hs_eq
          _ = 4 * (2 ^ (k + 1) * t) + 1 := by dsimp [M]; ring
      omega
    have heuler : ((jacobiSym (r : ℤ) s : ℤ) : ZMod s) = (r : ZMod s) ^ (s / 2) := by
      rw [← jacobiSym.legendreSym.to_jacobiSym s (r : ℤ)]
      simpa using (legendreSym.eq_pow s (r : ℤ))
    have hpow_u : (((jacobiSym (r : ℤ) s : ℤ) : ZMod s)) ^ u = (-1 : ZMod s) ^ t := by
      rw [heuler, ← pow_mul, mul_comm (s / 2) u, pow_mul, hs_div2, pow_mul, hz]
    have hcop_rs : Int.gcd (r : ℤ) s = 1 := by
      have hnd : ¬ s ∣ r := fun hd => by
        have hr0 : (r : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff r s).mpr hd
        have hw0 : w = 0 := by dsimp [w]; rw [hr0, zero_pow hu_odd.pos.ne']
        rw [hw0, zero_pow (by positivity)] at hz
        exact one_ne_zero (neg_eq_zero.mp hz.symm)
      rw [Int.gcd_natCast_natCast]
      exact (hsp.coprime_iff_not_dvd.mpr hnd).symm
    have hj_pow : (jacobiSym (r : ℤ) s) ^ u = jacobiSym (r : ℤ) s := by
      rcases jacobiSym.eq_one_or_neg_one (b := s) hcop_rs with h1 | hn1
      · rw [h1, one_pow]
      · rw [hn1, hu_odd.neg_one_pow]
    have hz_eq : ((jacobiSym (r : ℤ) s : ℤ) : ZMod s) = (((-1 : ℤ) ^ t : ℤ) : ZMod s) := by
      have hcast_l : (((jacobiSym (r : ℤ) s) ^ u : ℤ) : ZMod s) =
          (((jacobiSym (r : ℤ) s : ℤ) : ZMod s)) ^ u := by push_cast; rfl
      have hcast_r : (((-1 : ℤ) ^ t : ℤ) : ZMod s) = (-1 : ZMod s) ^ t := by push_cast; rfl
      rw [← hj_pow, hcast_l, hcast_r, hpow_u]
    have ht_pm : (-1 : ℤ) ^ t = 1 ∨ (-1 : ℤ) ^ t = -1 := by
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [hm, show m + m = 2 * m by ring, pow_mul]; norm_num
      · right; rw [hm]; exact Odd.neg_one_pow ⟨m, rfl⟩
    have hj_eq : jacobiSym (r : ℤ) s = (-1 : ℤ) ^ t := by
      rcases jacobiSym.eq_one_or_neg_one (b := s) hcop_rs with hj1 | hjn1 <;>
        rcases ht_pm with ht1 | htn1
      · rw [hj1, ht1]
      · exfalso
        rw [hj1, htn1] at hz_eq; push_cast at hz_eq
        exact ZMod.neg_one_ne_one hz_eq.symm
      · exfalso
        rw [hjn1, ht1] at hz_eq; push_cast at hz_eq
        exact ZMod.neg_one_ne_one hz_eq
      · rw [hjn1, htn1]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hs4 hro, hj_eq]
  obtain ⟨hN_mod, hN_j⟩ := jacobiSym_and_mod_of_primeFactors hM_even hM_gt1 _ hoX8.pos hs_all
  have hN_mod_r : ((((X ^ 4 + 1) / 2 : ℕ) : ℤ) % r) = 1 % r := by
    obtain ⟨m, hm⟩ := hr_dvd
    have hXk : X = r * m + 1 := by have := hXo.pos; omega
    have hme : Even m := by
      by_contra hmo
      have hmodd := Nat.not_even_iff_odd.mp hmo
      have : Even (r * m + 1) := (hro.mul hmodd).add_odd odd_one
      exact hXo.not_two_dvd_nat (even_iff_two_dvd.mp (hXk ▸ this))
    obtain ⟨c, rfl⟩ := hme
    have hcalc : (X ^ 4 + 1) / 2 =
        r * (8 * r ^ 3 * c ^ 4 + 16 * r ^ 2 * c ^ 3 + 12 * r * c ^ 2 + 4 * c) + 1 := by
      have h2 : 2 * ((X ^ 4 + 1) / 2) =
          2 * (r * (8 * r ^ 3 * c ^ 4 + 16 * r ^ 2 * c ^ 3 + 12 * r * c ^ 2 + 4 * c) + 1) := by
        rw [hhX8, hXk]; ring
      omega
    rw [hcalc]; push_cast; rw [add_comm, Int.add_mul_emod_self_left]
  have hN_j1 : jacobiSym (((X ^ 4 + 1) / 2 : ℕ) : ℤ) r = 1 := by
    rw [jacobiSym.mod_left' hN_mod_r, jacobiSym.one_left]
  rw [hN_j1] at hN_j
  let Q := ((X ^ 4 + 1) / 2 - 1) / M
  have hQe : Even Q := by
    by_contra hQo
    have hQodd := Nat.not_even_iff_odd.mp hQo
    have hneg : (-1 : ℤ) ^ Q = -1 := hQodd.neg_one_pow
    dsimp [Q] at hneg
    omega
  obtain ⟨q0, hq0⟩ := hQe
  have hN_sub : (X ^ 4 + 1) / 2 - 1 = 2 ^ (k + 4) * q0 := by
    have hdiv := Nat.mod_add_div ((X ^ 4 + 1) / 2) M
    rw [hN_mod] at hdiv
    have hpos := hoX8.pos
    have hsubM : (X ^ 4 + 1) / 2 - 1 = M * (((X ^ 4 + 1) / 2) / M) := by omega
    have hQ_eq : Q = ((X ^ 4 + 1) / 2) / M := by
      dsimp [Q]; rw [hsubM, Nat.mul_div_cancel_left _ (by omega)]
    calc (X ^ 4 + 1) / 2 - 1 = M * Q := by rw [hQ_eq]; exact hsubM
      _ = M * (q0 + q0) := by rw [hq0]
      _ = 2 ^ (k + 4) * q0 := by dsimp [M]; ring
  have hdvd_sub : 2 ^ (k + 4) ∣ (X ^ 4 + 1) / 2 - 1 := ⟨q0, hN_sub⟩
  have ⟨hhX4, hoX4⟩ := half_spec hXo
  have hfac : (X ^ 4 + 1) / 2 - 1 = (X ^ 2 - 1) * ((X ^ 2 + 1) / 2) := by
    have hX2_ge1 : 1 ≤ X ^ 2 := hXo.pow.pos
    have hsub : (X ^ 2 - 1) * (X ^ 2 + 1) + 2 = X ^ 4 + 1 := by zify [hX2_ge1]; ring
    have h2mul : 2 * ((X ^ 4 + 1) / 2) = 2 * ((X ^ 2 - 1) * ((X ^ 2 + 1) / 2)) + 2 := by
      calc 2 * ((X ^ 4 + 1) / 2) = X ^ 4 + 1 := hhX8
        _ = (X ^ 2 - 1) * (X ^ 2 + 1) + 2 := hsub.symm
        _ = (X ^ 2 - 1) * (2 * ((X ^ 2 + 1) / 2)) + 2 := by rw [hhX4]
        _ = 2 * ((X ^ 2 - 1) * ((X ^ 2 + 1) / 2)) + 2 := by ring
    omega
  rw [hfac] at hdvd_sub
  have hcop : Nat.Coprime (2 ^ (k + 4)) ((X ^ 2 + 1) / 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hoX4.not_two_dvd_nat).pow_left (k + 4)
  exact hcop.dvd_of_dvd_mul_right hdvd_sub

private lemma odd_geom_factor {z : ℕ} (hzo : Odd z) :
    ∀ m : ℕ, ∃ S : ℕ, Odd S ∧ z ^ (2 * m + 1) - 1 = (z - 1) * S := by
  intro m
  induction m with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ m ih =>
    obtain ⟨S, hSo, hS_eq⟩ := ih
    refine ⟨z ^ 2 * S + (z + 1), ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hzo.pow (n := 2) |>.mul hSo
      obtain ⟨c, hc⟩ := hzo
      refine ⟨a + c + 1, ?_⟩
      omega
    · have hz1 : 1 ≤ z := hzo.pos
      have hz_pow1 : 1 ≤ z ^ (2 * m + 1) := Nat.one_le_pow _ z hz1
      have hz_pow3 : 1 ≤ z ^ (2 * (m + 1) + 1) := Nat.one_le_pow _ z hz1
      zify [hz1, hz_pow1, hz_pow3] at hS_eq ⊢
      have hexp : (z : ℤ) ^ (2 * (m + 1) + 1) = (z : ℤ) ^ 2 * (z : ℤ) ^ (2 * m + 1) := by ring
      rw [hexp]
      linear_combination (z : ℤ) ^ 2 * hS_eq

private lemma not_two_pow_dvd_pow_sq_sub_one {p a v : ℕ} (hpo : Odd p) (ha : 0 < a)
    (hnot : ¬ 2 ^ (v + 1) ∣ p ^ 2 - 1) :
    ¬ 2 ^ (padicValNat 2 a + v + 1) ∣ (p ^ a) ^ 2 - 1 := by
  obtain ⟨u, hu_eq, hu_odd⟩ := two_adic_split ha
  have hnot_u : ¬ 2 ^ (v + 1) ∣ (p ^ u) ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ := hu_odd
    obtain ⟨S, hSo, hS_eq⟩ := odd_geom_factor (hpo.pow (n := 2)) m
    intro hdvd
    have hpow_eq : (p ^ (2 * m + 1)) ^ 2 = (p ^ 2) ^ (2 * m + 1) := by ring
    rw [hpow_eq, hS_eq] at hdvd
    have hcop : Nat.Coprime (2 ^ (v + 1)) S :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hSo.not_two_dvd_nat).pow_left (v + 1)
    exact hnot (hcop.dvd_of_dvd_mul_right hdvd)
  have hstep : ∀ k z : ℕ, Odd z → ¬ 2 ^ (v + 1) ∣ z ^ 2 - 1 →
      ¬ 2 ^ (k + v + 1) ∣ (z ^ (2 ^ k)) ^ 2 - 1 := by
    intro k
    induction k with
    | zero =>
      intro z _ hz_not
      simpa using hz_not
    | succ k ih =>
      intro z hzo hz_not hdvd
      let w := z ^ (2 ^ k)
      have hwo : Odd w := hzo.pow (n := 2 ^ k)
      have ⟨hhw, how⟩ := half_spec hwo
      have hfac : (z ^ (2 ^ (k + 1))) ^ 2 - 1 = 2 * ((w ^ 2 - 1) * ((w ^ 2 + 1) / 2)) := by
        have hw_sq : z ^ (2 ^ (k + 1)) = w ^ 2 := by
          dsimp [w]; rw [pow_succ, pow_mul]
        rw [hw_sq]
        have hw1 : 1 ≤ w ^ 2 := hwo.pow.pos
        have hw4 : 1 ≤ (w ^ 2) ^ 2 := Nat.one_le_pow 2 (w ^ 2) hw1
        have hdiff : (w ^ 2) ^ 2 - 1 = (w ^ 2 - 1) * (w ^ 2 + 1) := by
          zify [hw1, hw4]; ring
        calc (w ^ 2) ^ 2 - 1 = (w ^ 2 - 1) * (w ^ 2 + 1) := hdiff
          _ = (w ^ 2 - 1) * (2 * ((w ^ 2 + 1) / 2)) := congrArg ((w ^ 2 - 1) * ·) hhw.symm
          _ = 2 * ((w ^ 2 - 1) * ((w ^ 2 + 1) / 2)) := by ring
      rw [hfac] at hdvd
      have hdvd' : 2 ^ (k + v + 1) ∣ (w ^ 2 - 1) * ((w ^ 2 + 1) / 2) := by
        have h2 : 2 * 2 ^ (k + v + 1) ∣ 2 * ((w ^ 2 - 1) * ((w ^ 2 + 1) / 2)) := by
          have hexp : k + 1 + v + 1 = (k + v + 1) + 1 := by omega
          simpa [hexp, pow_succ, mul_comm] using hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2
      have hcop : Nat.Coprime (2 ^ (k + v + 1)) ((w ^ 2 + 1) / 2) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr how.not_two_dvd_nat).pow_left _
      exact ih z hzo hz_not (hcop.dvd_of_dvd_mul_right hdvd')
  have hpow_a : p ^ a = (p ^ u) ^ (2 ^ padicValNat 2 a) := by
    conv_lhs => rw [hu_eq, mul_comm, pow_mul]
  rw [hpow_a]
  exact hstep (padicValNat 2 a) (p ^ u) (hpo.pow (n := u)) hnot_u

private lemma v2_le_of_not_dvd {p a b v : ℕ} (hpo : Odd p) (ha : 0 < a)
    (hnot : ¬ 2 ^ (v + 1) ∣ p ^ 2 - 1)
    (hdvd : 2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1) :
    padicValNat 2 b + 4 ≤ padicValNat 2 a + v := by
  by_contra! hlt
  exact not_two_pow_dvd_pow_sq_sub_one hpo ha hnot
    ((Nat.pow_dvd_pow 2 hlt).trans hdvd)

private lemma not_sixteen_dvd_sq_sub_one_of_mod_eight {x : ℕ}
    (hx : x % 8 = 3 ∨ x % 8 = 5) : ¬ 2 ^ (3 + 1) ∣ x ^ 2 - 1 := by
  intro hd
  have h16 : x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 11 ∨ x % 16 = 13 := by omega
  have hrem : (x ^ 2 - 1) % 16 = 8 := by
    obtain ⟨q0, hq0⟩ : ∃ q0, x = 16 * q0 + x % 16 := ⟨x / 16, by
      have := Nat.mod_add_div x 16; omega⟩
    rcases h16 with h | h | h | h
    · rw [h] at hq0; rw [hq0]
      have : (16 * q0 + 3) ^ 2 = 16 * (16 * q0 ^ 2 + 6 * q0) + 9 := by ring
      omega
    · rw [h] at hq0; rw [hq0]
      have : (16 * q0 + 5) ^ 2 = 16 * (16 * q0 ^ 2 + 10 * q0 + 1) + 9 := by ring
      omega
    · rw [h] at hq0; rw [hq0]
      have : (16 * q0 + 11) ^ 2 = 16 * (16 * q0 ^ 2 + 22 * q0 + 7) + 9 := by ring
      omega
    · rw [h] at hq0; rw [hq0]
      have : (16 * q0 + 13) ^ 2 = 16 * (16 * q0 ^ 2 + 26 * q0 + 10) + 9 := by ring
      omega
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private lemma mod_24_of_even_partner {X r b : ℕ} (hro : Odd r)
    (hbe : Even b) (hX8 : X % 8 = 1 ∨ X % 8 = 7)
    (hc6_eq : ((X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors) :
    X % 24 = 1 ∨ X % 24 = 9 ∨ X % 24 = 23 := by
  obtain ⟨m, rfl⟩ := hbe
  let u := r ^ m
  have huo : Odd u := hro.pow (n := m)
  set Y := r ^ (m + m)
  have hY_sq : Y = u ^ 2 := by dsimp [Y, u]; rw [← pow_mul, mul_comm m 2, pow_mul]; ring
  have hc6Y_mod3 : (Y ^ 2 - Y + 1) % 3 = 1 := by
    rw [hY_sq]
    have hu24 : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right huo.pos (by decide)
    have hcast : (((u ^ 2) ^ 2 - u ^ 2 + 1 : ℕ) : ℤ) = (u : ℤ) ^ 4 - (u : ℤ) ^ 2 + 1 := by
      have : (u ^ 2) ^ 2 = u ^ 4 := by ring
      rw [this]; zify [hu24]
    have hfin : ∀ v : Fin 3, ((v.1 : ℤ) ^ 4 - (v.1 : ℤ) ^ 2 + 1) % 3 = 1 := by decide
    have hm3 : (u : ℤ) ≡ ((u % 3 : ℕ) : ℤ) [ZMOD 3] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-(u / 3 : ℕ), ?_⟩
      have := Nat.mod_add_div u 3; omega
    have heq : ((u : ℤ) ^ 4 - (u : ℤ) ^ 2 + 1) % 3 =
        (((u % 3 : ℕ) : ℤ) ^ 4 - ((u % 3 : ℕ) : ℤ) ^ 2 + 1) % 3 :=
      ((hm3.pow 4).sub (hm3.pow 2)).add rfl
    have hz1 := heq.trans (hfin ⟨u % 3, Nat.mod_lt u (by decide)⟩)
    rw [← hcast] at hz1
    omega
  have hc6Y_gcd : Nat.gcd (Y ^ 2 - Y + 1) 3 = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right _ 3) with h | h
    · exact h
    · exfalso
      have hd3 := h ▸ Nat.gcd_dvd_left (Y ^ 2 - Y + 1) 3
      have := Nat.mod_eq_zero_of_dvd hd3
      omega
  have hc6Y_odd : Odd (Y ^ 2 - Y + 1) := by
    obtain ⟨t, ht⟩ := huo.pow (n := 2)
    rw [hY_sq, ht]
    refine ⟨2 * t ^ 2 + t, ?_⟩
    zify [show 2 * t + 1 ≤ (2 * t + 1) ^ 2 by nlinarith]; ring
  have hs12 : ∀ s ∈ ((X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3).primeFactors, s % 12 = 1 := by
    intro s hs
    rw [hc6_eq, hc6Y_gcd, Nat.div_one] at hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have hsd := Nat.dvd_of_mem_primeFactors hs
    have : Fact s.Prime := ⟨hsp⟩
    have hso : Odd s := hsp.odd_of_ne_two
      (fun e => hc6Y_odd.not_two_dvd_nat (by rw [e] at hsd; exact hsd))
    have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
    have : Fact (2 < s) := ⟨lt_of_le_of_ne hsp.two_le (Ne.symm hne2)⟩
    have hne3 : s ≠ 3 := fun e => by
      rw [e] at hsd
      have := Nat.mod_eq_zero_of_dvd hsd
      omega
    have hu0 : (u : ZMod s) ^ 4 - (u : ZMod s) ^ 2 + 1 = 0 := by
      have hu24 : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right huo.pos (by decide)
      have hsd' : s ∣ u ^ 4 - u ^ 2 + 1 := by
        have hp : (u ^ 2) ^ 2 = u ^ 4 := by ring
        rwa [hY_sq, hp] at hsd
      have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsd'
      have hzc : (((u ^ 4 - u ^ 2 + 1 : ℕ) : ℤ) : ZMod s) = 0 := by exact_mod_cast hc
      have hz : ((u ^ 4 - u ^ 2 + 1 : ℕ) : ℤ) = (u : ℤ) ^ 4 - (u : ℤ) ^ 2 + 1 := by zify [hu24]
      rw [hz] at hzc; push_cast at hzc; exact hzc
    have hu6 : (u : ZMod s) ^ 6 = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      linear_combination ((u : ZMod s) ^ 2 + 1) * hu0
    have hs4 : s % 4 = 1 := by
      have hf : ((u : ZMod s) ^ 3) ^ 4 = 1 := by
        have : ((u : ZMod s) ^ 3) ^ 4 = ((u : ZMod s) ^ 6) ^ 2 := by ring
        rw [this, hu6]; norm_num
      have hsh : ((u : ZMod s) ^ 3) ^ 2 ≠ 1 := by
        have : ((u : ZMod s) ^ 3) ^ 2 = (u : ZMod s) ^ 6 := by ring
        rw [this, hu6]; exact ZMod.neg_one_ne_one
      exact prime_mod_pow_of_order_tower (k := 1) Nat.prime_two hsp hf hsh
    have hs3 : s % 3 = 1 := by
      have hf : ((u : ZMod s) ^ 4) ^ 3 = 1 := by
        have : ((u : ZMod s) ^ 4) ^ 3 = ((u : ZMod s) ^ 6) ^ 2 := by ring
        rw [this, hu6]; norm_num
      have hsh : ((u : ZMod s) ^ 4) ^ 1 ≠ 1 := by
        rw [pow_one]
        intro hu4_1
        have hu2_2 : (u : ZMod s) ^ 2 = 2 := by linear_combination hu4_1 - hu0
        have h3_0 : (3 : ZMod s) = 0 := by
          have : (u : ZMod s) ^ 4 = ((u : ZMod s) ^ 2) ^ 2 := by ring
          rw [this, hu2_2] at hu4_1
          linear_combination hu4_1
        exact hne3 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).mp
          ((ZMod.natCast_eq_zero_iff 3 s).mp h3_0))
      exact prime_mod_pow_of_order_tower (k := 0) Nat.prime_three hsp hf hsh
    omega
  have hc6X_pos : 0 < (X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3 := by
    have hX12 : X ≤ X ^ 2 := by nlinarith
    have hpos : 0 < X ^ 2 - X + 1 := by omega
    exact Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ 3))
      (Nat.gcd_pos_of_pos_right _ (by decide))
  have hc6X_mod12 : ((X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3) % 12 = 1 :=
    mod_eq_one_of_primeFactors_mod_eq_one (by decide) _ hc6X_pos hs12
  by_cases hX3 : X % 3 = 2
  · obtain ⟨q0, hq0⟩ : ∃ q0, X = 3 * q0 + 2 := ⟨X / 3, by omega⟩
    have hexp : X ^ 2 - X + 1 = 3 * (3 * q0 ^ 2 + 3 * q0 + 1) := by
      rw [hq0]
      have hle : 3 * q0 + 2 ≤ (3 * q0 + 2) ^ 2 := by nlinarith
      zify [hle]; ring
    have hgcd3 : Nat.gcd (X ^ 2 - X + 1) 3 = 3 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ 3) (Nat.dvd_gcd ⟨_, hexp⟩ dvd_rfl)
    have hdiv3 : (X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3 = 3 * q0 ^ 2 + 3 * q0 + 1 := by
      rw [hgcd3, hexp, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    rw [hdiv3] at hc6X_mod12
    have hq_mod4 : (3 * q0 ^ 2 + 3 * q0 + 1) % 4 = 1 := by omega
    have hfin : ∀ v : Fin 8,
        ((3 * v.1 + 2) % 8 = 1 ∨ (3 * v.1 + 2) % 8 = 7) →
        (3 * v.1 ^ 2 + 3 * v.1 + 1) % 4 = 1 → v.1 = 7 := by decide
    have hm8 : q0 ≡ q0 % 8 [MOD 8] := (Nat.mod_modEq q0 8).symm
    have hX8' : (3 * (q0 % 8) + 2) % 8 = X % 8 := by
      rw [hq0]; exact ((Nat.ModEq.refl 3).mul hm8.symm).add (Nat.ModEq.refl 2)
    have hm4 : q0 ≡ q0 % 8 [MOD 4] := Nat.ModEq.of_mul_left 2 (by simpa using hm8)
    have hq4' : (3 * (q0 % 8) ^ 2 + 3 * (q0 % 8) + 1) % 4 = 1 := by
      have heq : (3 * q0 ^ 2 + 3 * q0 + 1) % 4 =
          (3 * (q0 % 8) ^ 2 + 3 * (q0 % 8) + 1) % 4 :=
        (((Nat.ModEq.refl 3).mul (hm4.pow 2)).add ((Nat.ModEq.refl 3).mul hm4)).add rfl
      exact heq.symm.trans hq_mod4
    have hq0_7 : q0 % 8 = 7 :=
      hfin ⟨q0 % 8, Nat.mod_lt q0 (by decide)⟩ (by rwa [hX8']) hq4'
    right; right; omega
  · have hc6X_gcd1 : Nat.gcd (X ^ 2 - X + 1) 3 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right _ 3) with h | h
      · exact h
      · exfalso
        have hd3 := h ▸ Nat.gcd_dvd_left (X ^ 2 - X + 1) 3
        have hX12 : X ≤ X ^ 2 := by nlinarith
        have hzdvd : (3 : ℤ) ∣ (X : ℤ) ^ 2 - X + 1 := by
          have : ((X ^ 2 - X + 1 : ℕ) : ℤ) = (X : ℤ) ^ 2 - X + 1 := by zify [hX12]
          exact this ▸ Int.natCast_dvd_natCast.mpr hd3
        have hfin : ∀ v : Fin 3, v.1 ≠ 2 → ((v.1 : ℤ) ^ 2 - v.1 + 1) % 3 ≠ 0 := by decide
        have hm : (X : ℤ) ≡ ((X % 3 : ℕ) : ℤ) [ZMOD 3] := by
          rw [Int.modEq_iff_dvd]; refine ⟨-(X / 3 : ℕ), ?_⟩
          have := Nat.mod_add_div X 3; omega
        have heq : ((X : ℤ) ^ 2 - X + 1) % 3 =
            (((X % 3 : ℕ) : ℤ) ^ 2 - (X % 3 : ℕ) + 1) % 3 := ((hm.pow 2).sub hm).add rfl
        exact hfin ⟨X % 3, Nat.mod_lt X (by decide)⟩ hX3 (heq ▸ Int.emod_eq_zero_of_dvd hzdvd)
    rw [hc6X_gcd1, Nat.div_one] at hc6X_mod12
    have hX12 : X ≤ X ^ 2 := by nlinarith
    have hz12 : ((X : ℤ) ^ 2 - X + 1) % 12 = 1 := by
      have : ((X ^ 2 - X + 1 : ℕ) : ℤ) = (X : ℤ) ^ 2 - X + 1 := by zify [hX12]
      rw [← this]; exact_mod_cast hc6X_mod12
    have hm12 : (X : ℤ) ≡ ((X % 24 : ℕ) : ℤ) [ZMOD 12] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-2 * (X / 24 : ℕ), ?_⟩
      have := Nat.mod_add_div X 24; omega
    have heq12 : ((X : ℤ) ^ 2 - X + 1) % 12 =
        (((X % 24 : ℕ) : ℤ) ^ 2 - (X % 24 : ℕ) + 1) % 12 := ((hm12.pow 2).sub hm12).add rfl
    have hfin : ∀ v : Fin 24,
        (v.1 % 8 = 1 ∨ v.1 % 8 = 7) → v.1 % 3 ≠ 2 →
        ((v.1 : ℤ) ^ 2 - v.1 + 1) % 12 = 1 → v.1 = 1 ∨ v.1 = 9 := by decide
    have hX24_8 : (X % 24) % 8 = X % 8 := Nat.mod_mod_of_dvd X (by decide)
    have hX24_3 : (X % 24) % 3 = X % 3 := Nat.mod_mod_of_dvd X (by decide)
    have hv := hfin ⟨X % 24, Nat.mod_lt X (by decide)⟩
      (by change (X % 24) % 8 = 1 ∨ (X % 24) % 8 = 7; rw [hX24_8]; exact hX8)
      (by change (X % 24) % 3 ≠ 2; rw [hX24_3]; exact hX3)
      (heq12.symm.trans hz12)
    rcases hv with h1 | h9
    · exact Or.inl h1
    · exact Or.inr (Or.inl h9)

private lemma three_adic_lock {X r b : ℕ} (hX9 : 9 ≤ X) (hX3 : X % 3 ≠ 0) (hro : Odd r)
    (hc3_eq : ((X ^ 2 + X + 1) / Nat.gcd (X ^ 2 + X + 1) 3).primeFactors =
      (((r ^ b) ^ 2 + r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 + r ^ b + 1) 3).primeFactors)
    (hc6_eq : ((X ^ 2 - X + 1) / Nat.gcd (X ^ 2 - X + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors) :
    3 ^ (padicValNat 3 b + 1) ∣ X ^ 2 - 1 := by
  set k := padicValNat 3 b
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [zero_add, pow_one]
    have hX_mod : X % 3 = 1 ∨ X % 3 = 2 := by omega
    rcases hX_mod with h1 | h2
    · exact dvd_trans (b := X - 1) ⟨X / 3, by omega⟩
        ⟨X + 1, by zify [show 1 ≤ X by omega, Nat.one_le_pow 2 X (by omega)]; ring⟩
    · exact dvd_trans (b := X + 1) ⟨X / 3 + 1, by omega⟩
        ⟨X - 1, by zify [show 1 ≤ X by omega, Nat.one_le_pow 2 X (by omega)]; ring⟩
  · obtain ⟨u, hu⟩ : 3 ^ k ∣ b := pow_padicValNat_dvd
    set Y := r ^ b with hY_def
    have hYo : Odd Y := hro.pow (n := b)
    have hY_eq : Y = (r ^ u) ^ (3 ^ k) := by rw [hY_def, hu, mul_comm, pow_mul]
    have hgt1 : 1 < 3 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
    have hcop_X : Nat.Coprime (3 ^ (k + 1)) X :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd => hX3 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
    have hX_mod : X % 3 = 1 ∨ X % 3 = 2 := by omega
    rcases hX_mod with hX1 | hX2
    · have hc6_gcd : Nat.gcd (X ^ 2 - X + 1) 3 = 1 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (X ^ 2 - X + 1) 3) with h | h
        · exact h
        · exfalso
          have hd3 : 3 ∣ X ^ 2 - X + 1 := h ▸ Nat.gcd_dvd_left _ 3
          obtain ⟨t, ht⟩ : ∃ t, X = 3 * t + 1 := ⟨X / 3, by omega⟩
          have : (X ^ 2 - X + 1) % 3 = 1 := by
            rw [ht]
            have hle : 3 * t + 1 ≤ (3 * t + 1) ^ 2 := by nlinarith
            have hval : (3 * t + 1) ^ 2 - (3 * t + 1) + 1 = 3 * (3 * t ^ 2 + t) + 1 := by
              zify [hle]; ring
            omega
          omega
      have h9Y : ¬ 3 ^ 2 ∣ Y ^ 2 - Y + 1 := by
        intro hd
        have hY2 : Y ≤ Y ^ 2 := by nlinarith [hYo.pos]
        have hzdvd : (9 : ℤ) ∣ (Y : ℤ) ^ 2 - Y + 1 := by
          have : ((Y ^ 2 - Y + 1 : ℕ) : ℤ) = (Y : ℤ) ^ 2 - Y + 1 := by zify [hY2]
          exact this ▸ Int.natCast_dvd_natCast.mpr hd
        have hfin : ∀ v : Fin 9, ((v.1 : ℤ) ^ 2 - v.1 + 1) % 9 ≠ 0 := by decide
        have hm : (Y : ℤ) ≡ ((Y % 9 : ℕ) : ℤ) [ZMOD 9] := by
          rw [Int.modEq_iff_dvd]; refine ⟨-(Y / 9 : ℕ), ?_⟩
          have := Nat.mod_add_div Y 9; omega
        have heq : ((Y : ℤ) ^ 2 - Y + 1) % 9 =
            (((Y % 9 : ℕ) : ℤ) ^ 2 - (Y % 9 : ℕ) + 1) % 9 := ((hm.pow 2).sub hm).add rfl
        exact hfin ⟨Y % 9, Nat.mod_lt Y (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hzdvd)
      have hNY_pos : 0 < Y ^ 2 - Y + 1 := by
        have : Y ≤ Y ^ 2 := by nlinarith [hYo.pos]
        omega
      have hs_mod : ∀ s ∈ (X ^ 2 - X + 1).primeFactors, s % 3 ^ (k + 1) = 1 := by
        intro s hs
        have hs' : s ∈ ((Y ^ 2 - Y + 1) / Nat.gcd (Y ^ 2 - Y + 1) 3).primeFactors := by
          rwa [← hc6_eq, hc6_gcd, Nat.div_one]
        obtain ⟨hsp, hsdvd, hsne3⟩ := (gcd_strip_primeFactors Nat.prime_three hNY_pos h9Y).mp hs'
        have : Fact s.Prime := ⟨hsp⟩
        have hY0 : (Y : ZMod s) ^ 2 - (Y : ZMod s) + 1 = 0 := by
          have hY2 : Y ≤ Y ^ 2 := by nlinarith [hYo.pos]
          have hc : ((Y ^ 2 - Y + 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ s).mpr hsdvd
          have hz : ((Y ^ 2 - Y + 1 : ℕ) : ℤ) = (Y : ℤ) ^ 2 - Y + 1 := by zify [hY2]
          have hzc : (((Y ^ 2 - Y + 1 : ℕ) : ℤ) : ZMod s) = 0 := by exact_mod_cast hc
          rw [hz] at hzc; push_cast at hzc; exact hzc
        have hY3 : (Y : ZMod s) ^ 3 = -1 := by
          apply eq_neg_iff_add_eq_zero.mpr
          linear_combination ((Y : ZMod s) + 1) * hY0
        let x0 : ZMod s := ((r ^ u : ℕ) : ZMod s) ^ 2
        have hx0_k : x0 ^ (3 ^ k) = (Y : ZMod s) ^ 2 := by
          dsimp [x0]; rw [← pow_mul, mul_comm 2, pow_mul, ← Nat.cast_pow, ← hY_eq]
        have hfull : x0 ^ (3 ^ (k + 1)) = 1 := by
          have : 3 ^ (k + 1) = 3 ^ k * 3 := by ring
          rw [this, pow_mul, hx0_k, show ((Y : ZMod s) ^ 2) ^ 3 = ((Y : ZMod s) ^ 3) ^ 2 by ring,
            hY3]
          norm_num
        have hshort : x0 ^ (3 ^ k) ≠ 1 := by
          rw [hx0_k]
          intro hYsq1
          have hYn1 : (Y : ZMod s) = -1 := by
            calc (Y : ZMod s) = (Y : ZMod s) ^ 2 * (Y : ZMod s) := by rw [hYsq1, one_mul]
              _ = (Y : ZMod s) ^ 3 := by ring
              _ = -1 := hY3
          rw [hYn1] at hY0; norm_num at hY0
          exact hsne3 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).mp
            ((ZMod.natCast_eq_zero_iff 3 s).mp hY0))
        exact prime_mod_pow_of_order_tower Nat.prime_three hsp hfull hshort
      have hNX_pos : 0 < X ^ 2 - X + 1 := by
        have : X ≤ X ^ 2 := by nlinarith
        omega
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ hNX_pos hs_mod
      have hdvd_sub : 3 ^ (k + 1) ∣ X * (X - 1) := by
        have hsub : X ^ 2 - X + 1 - 1 = X * (X - 1) := by
          rw [Nat.add_sub_cancel]
          zify [show X ≤ X ^ 2 by nlinarith, show 1 ≤ X by omega]; ring
        rw [← hsub]
        exact ⟨(X ^ 2 - X + 1) / 3 ^ (k + 1), by
          have := Nat.mod_add_div (X ^ 2 - X + 1) (3 ^ (k + 1)); omega⟩
      exact (hcop_X.dvd_of_dvd_mul_left hdvd_sub).trans
        ⟨X + 1, by zify [show 1 ≤ X by omega, Nat.one_le_pow 2 X (by omega)]; ring⟩
    · have hc3_gcd : Nat.gcd (X ^ 2 + X + 1) 3 = 1 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (X ^ 2 + X + 1) 3) with h | h
        · exact h
        · exfalso
          have hd3 : 3 ∣ X ^ 2 + X + 1 := h ▸ Nat.gcd_dvd_left _ 3
          obtain ⟨t, ht⟩ : ∃ t, X = 3 * t + 2 := ⟨X / 3, by omega⟩
          rw [ht] at hd3
          have hexp : (3 * t + 2) ^ 2 + (3 * t + 2) + 1 = 3 * (3 * t ^ 2 + 5 * t + 2) + 1 := by
            ring
          omega
      have h9Y : ¬ 3 ^ 2 ∣ Y ^ 2 + Y + 1 := by
        have hfin : ∀ v : Fin 9, (v.1 ^ 2 + v.1 + 1) % 9 ≠ 0 := by decide
        intro hd
        have hm : Y ≡ Y % 9 [MOD 9] := (Nat.mod_modEq Y 9).symm
        have heq : (Y ^ 2 + Y + 1) % 9 = ((Y % 9) ^ 2 + (Y % 9) + 1) % 9 :=
          ((hm.pow 2).add hm).add rfl
        exact hfin ⟨Y % 9, Nat.mod_lt Y (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd)
      have hs_mod : ∀ s ∈ (X ^ 2 + X + 1).primeFactors, s % 3 ^ (k + 1) = 1 := by
        intro s hs
        have hs' : s ∈ ((Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 2 + Y + 1) 3).primeFactors := by
          rwa [← hc3_eq, hc3_gcd, Nat.div_one]
        obtain ⟨hsp, hsdvd, hsne3⟩ :=
          (gcd_strip_primeFactors Nat.prime_three (by positivity) h9Y).mp hs'
        have : Fact s.Prime := ⟨hsp⟩
        have hY0 : (Y : ZMod s) ^ 2 + Y + 1 = 0 := by
          have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsdvd
          push_cast at hc; exact hc
        have hY3 : (Y : ZMod s) ^ 3 = 1 := by linear_combination ((Y : ZMod s) - 1) * hY0
        let x0 : ZMod s := ((r ^ u : ℕ) : ZMod s)
        have hx0_k : x0 ^ (3 ^ k) = (Y : ZMod s) := by
          dsimp [x0]; rw [← Nat.cast_pow, ← hY_eq]
        have hfull : x0 ^ (3 ^ (k + 1)) = 1 := by
          have : 3 ^ (k + 1) = 3 ^ k * 3 := by ring
          rw [this, pow_mul, hx0_k, hY3]
        have hshort : x0 ^ (3 ^ k) ≠ 1 := by
          rw [hx0_k]
          intro hY1
          rw [hY1] at hY0; norm_num at hY0
          exact hsne3 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).mp
            ((ZMod.natCast_eq_zero_iff 3 s).mp hY0))
        exact prime_mod_pow_of_order_tower Nat.prime_three hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (by positivity) hs_mod
      have hdvd_sub : 3 ^ (k + 1) ∣ X * (X + 1) := by
        have hsub : X ^ 2 + X + 1 - 1 = X * (X + 1) := by ring_nf; omega
        rw [← hsub]
        exact ⟨(X ^ 2 + X + 1) / 3 ^ (k + 1), by
          have := Nat.mod_add_div (X ^ 2 + X + 1) (3 ^ (k + 1)); omega⟩
      exact (hcop_X.dvd_of_dvd_mul_left hdvd_sub).trans
        ⟨X - 1, by zify [show 1 ≤ X by omega, Nat.one_le_pow 2 X (by omega)]; ring⟩

private lemma five_adic_lock {X r b : ℕ} (hX9 : 9 ≤ X) (hX5 : X % 5 ≠ 0) (hro : Odd r)
    (hc5_eq : ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) /
        Nat.gcd (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 5).primeFactors =
      (((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) 5).primeFactors)
    (hc10_eq : ((X ^ 4 - X ^ 3 + X ^ 2 - X + 1) /
        Nat.gcd (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) 5).primeFactors =
      (((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) 5).primeFactors) :
    5 ^ (padicValNat 5 b + 1) ∣ X ^ 4 - 1 := by
  have hp5 : Nat.Prime 5 := by decide
  set k := padicValNat 5 b
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [zero_add, pow_one]
    have hfin : ∀ v : Fin 5, v.1 ≠ 0 → (v.1 ^ 4 + 4) % 5 = 0 := by decide
    have hm : X ≡ X % 5 [MOD 5] := (Nat.mod_modEq X 5).symm
    have heq : (X ^ 4 + 4) % 5 = ((X % 5) ^ 4 + 4) % 5 := (hm.pow 4).add rfl
    have h0 := hfin ⟨X % 5, Nat.mod_lt X (by decide)⟩ hX5
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero (heq.trans h0)
    have hX4 : 5 ≤ X ^ 4 := by
      have : X ≤ X ^ 4 := le_self_pow (by omega) (by decide)
      omega
    exact ⟨t - 1, by omega⟩
  · obtain ⟨u, hu⟩ : 5 ^ k ∣ b := pow_padicValNat_dvd
    set Y := r ^ b with hY_def
    have hYo : Odd Y := hro.pow (n := b)
    have hY_eq : Y = (r ^ u) ^ (5 ^ k) := by rw [hY_def, hu, mul_comm, pow_mul]
    have hgt1 : 1 < 5 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
    have hcop_X : Nat.Coprime (5 ^ (k + 1)) X :=
      (hp5.coprime_iff_not_dvd.mpr (fun hd => hX5 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
    by_cases hX1 : X % 5 = 1
    · have hcast10 (x : ℕ) (hx : 1 ≤ x) : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ℤ) =
          (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 := by
        have h34 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
        have h12 : x ≤ x ^ 2 := by nlinarith
        have hsub : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by omega
        zify [h34, hsub]
      have hc10_gcd : Nat.gcd (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) 5 = 1 := by
        rcases (Nat.dvd_prime hp5).mp (Nat.gcd_dvd_right _ 5) with h | h
        · exact h
        · exfalso
          have hd5_nat : 5 ∣ X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := h ▸ Nat.gcd_dvd_left _ 5
          have hd5 : (5 : ℤ) ∣ (X : ℤ) ^ 4 - (X : ℤ) ^ 3 + (X : ℤ) ^ 2 - X + 1 :=
            hcast10 X (by omega) ▸ Int.natCast_dvd_natCast.mpr hd5_nat
          have hm : (X : ℤ) ≡ 1 [ZMOD 5] := by
            rw [Int.modEq_iff_dvd]; refine ⟨-(X / 5 : ℕ), ?_⟩
            have := Nat.mod_add_div X 5; omega
          have hmeq : (X : ℤ) ^ 4 - (X : ℤ) ^ 3 + (X : ℤ) ^ 2 - X + 1 ≡
              1 ^ 4 - 1 ^ 3 + 1 ^ 2 - 1 + 1 [ZMOD 5] :=
            ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
          have heq : ((X : ℤ) ^ 4 - (X : ℤ) ^ 3 + (X : ℤ) ^ 2 - X + 1) % 5 = 1 := hmeq
          exact absurd (Int.emod_eq_zero_of_dvd hd5) (by omega)
      have h25Y : ¬ 5 ^ 2 ∣ Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1 := by
        intro hd
        have hd5 : (5 : ℤ) ∣ (Y : ℤ) ^ 4 - (Y : ℤ) ^ 3 + (Y : ℤ) ^ 2 - Y + 1 :=
          dvd_trans ⟨5, by ring⟩ (hcast10 Y hYo.pos ▸ Int.natCast_dvd_natCast.mpr hd)
        have hfin : ∀ v : Fin 5,
            ((v.1 : ℤ) ^ 4 - (v.1 : ℤ) ^ 3 + (v.1 : ℤ) ^ 2 - v.1 + 1) % 5 = 0 → v.1 = 4 := by
          decide
        have hm : (Y : ℤ) ≡ ((Y % 5 : ℕ) : ℤ) [ZMOD 5] := by
          rw [Int.modEq_iff_dvd]; refine ⟨-(Y / 5 : ℕ), ?_⟩
          have := Nat.mod_add_div Y 5; omega
        have heq := ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
        have hY5 : Y % 5 = 4 :=
          hfin ⟨Y % 5, Nat.mod_lt Y (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hd5)
        obtain ⟨c, hc⟩ : ∃ c, Y = 5 * c + 4 := ⟨Y / 5, by omega⟩
        have hexp : (Y : ℤ) ^ 4 - (Y : ℤ) ^ 3 + (Y : ℤ) ^ 2 - Y + 1 =
            25 * (25 * (c : ℤ) ^ 4 + 75 * (c : ℤ) ^ 3 + 85 * (c : ℤ) ^ 2 + 43 * c + 8) + 5 := by
          rw [hc]; push_cast; ring
        have hzdvd : (25 : ℤ) ∣ (Y : ℤ) ^ 4 - (Y : ℤ) ^ 3 + (Y : ℤ) ^ 2 - Y + 1 :=
          hcast10 Y hYo.pos ▸ Int.natCast_dvd_natCast.mpr hd
        rw [hexp] at hzdvd; omega
      have hpos10 (x : ℕ) (hx : 1 ≤ x) : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
        have : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
        have : x ≤ x ^ 2 := by nlinarith
        omega
      have hs_mod : ∀ s ∈ (X ^ 4 - X ^ 3 + X ^ 2 - X + 1).primeFactors,
          s % 5 ^ (k + 1) = 1 := by
        intro s hs
        have hs' : s ∈ ((Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) /
            Nat.gcd (Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) 5).primeFactors := by
          rwa [← hc10_eq, hc10_gcd, Nat.div_one]
        obtain ⟨hsp, hsdvd, hsne5⟩ :=
          (gcd_strip_primeFactors hp5 (hpos10 Y hYo.pos) h25Y).mp hs'
        have : Fact s.Prime := ⟨hsp⟩
        have hY0 : (Y : ZMod s) ^ 4 - (Y : ZMod s) ^ 3 + (Y : ZMod s) ^ 2 - Y + 1 = 0 := by
          have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsdvd
          have hzc : (((Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1 : ℕ) : ℤ) : ZMod s) = 0 := by
            exact_mod_cast hc
          rw [hcast10 Y hYo.pos] at hzc; push_cast at hzc; exact hzc
        have hY5 : (Y : ZMod s) ^ 5 = -1 := by
          apply eq_neg_iff_add_eq_zero.mpr
          linear_combination ((Y : ZMod s) + 1) * hY0
        let x0 : ZMod s := ((r ^ u : ℕ) : ZMod s) ^ 2
        have hx0_k : x0 ^ (5 ^ k) = (Y : ZMod s) ^ 2 := by
          dsimp [x0]; rw [← pow_mul, mul_comm 2, pow_mul, ← Nat.cast_pow, ← hY_eq]
        have hfull : x0 ^ (5 ^ (k + 1)) = 1 := by
          have : 5 ^ (k + 1) = 5 ^ k * 5 := by ring
          rw [this, pow_mul, hx0_k, show ((Y : ZMod s) ^ 2) ^ 5 = ((Y : ZMod s) ^ 5) ^ 2 by ring,
            hY5]
          norm_num
        have hshort : x0 ^ (5 ^ k) ≠ 1 := by
          rw [hx0_k]
          intro hYsq1
          have hYn1 : (Y : ZMod s) = -1 := by
            calc (Y : ZMod s) = ((Y : ZMod s) ^ 2) ^ 2 * (Y : ZMod s) := by rw [hYsq1]; ring
              _ = (Y : ZMod s) ^ 5 := by ring
              _ = -1 := hY5
          rw [hYn1] at hY0; norm_num at hY0
          exact hsne5 ((Nat.prime_dvd_prime_iff_eq hsp hp5).mp
            ((ZMod.natCast_eq_zero_iff 5 s).mp hY0))
        exact prime_mod_pow_of_order_tower hp5 hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (hpos10 X (by omega)) hs_mod
      have hdvd_sub : 5 ^ (k + 1) ∣ X ^ 4 - X ^ 3 + X ^ 2 - X :=
        ⟨(X ^ 4 - X ^ 3 + X ^ 2 - X + 1) / 5 ^ (k + 1), by
          have := Nat.mod_add_div (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) (5 ^ (k + 1)); omega⟩
      have hdvd_mul : 5 ^ (k + 1) ∣ X * (X ^ 4 - 1) := by
        refine hdvd_sub.trans ⟨X + 1, ?_⟩
        have h34 : X ^ 3 ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h12 : X ≤ X ^ 2 := by nlinarith
        have hsub : X ≤ X ^ 4 - X ^ 3 + X ^ 2 := by omega
        have hX41 : 1 ≤ X ^ 4 := Nat.one_le_pow 4 X (by omega)
        zify [h34, hsub, hX41]; ring
      exact hcop_X.dvd_of_dvd_mul_left hdvd_mul
    · have hc5_gcd : Nat.gcd (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 5 = 1 := by
        rcases (Nat.dvd_prime hp5).mp (Nat.gcd_dvd_right _ 5) with h | h
        · exact h
        · exfalso
          have hd5 : 5 ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := h ▸ Nat.gcd_dvd_left _ 5
          have hfin : ∀ v : Fin 5, v.1 ≠ 1 → (v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 5 ≠ 0 := by
            decide
          have hm : X ≡ X % 5 [MOD 5] := (Nat.mod_modEq X 5).symm
          have heq := ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
          exact hfin ⟨X % 5, Nat.mod_lt X (by decide)⟩ hX1 (heq ▸ Nat.mod_eq_zero_of_dvd hd5)
      have h25Y : ¬ 5 ^ 2 ∣ Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 := by
        intro hd
        have hd5 : 5 ∣ Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 := dvd_trans ⟨5, by ring⟩ hd
        have hfin : ∀ v : Fin 5,
            (v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 5 = 0 → v.1 = 1 := by decide
        have hm : Y ≡ Y % 5 [MOD 5] := (Nat.mod_modEq Y 5).symm
        have heq := ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
        have hY5 : Y % 5 = 1 :=
          hfin ⟨Y % 5, Nat.mod_lt Y (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd5)
        obtain ⟨c, hc⟩ : ∃ c, Y = 5 * c + 1 := ⟨Y / 5, by omega⟩
        have hexp : Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 =
            25 * (25 * c ^ 4 + 25 * c ^ 3 + 10 * c ^ 2 + 2 * c) + 5 := by rw [hc]; ring
        omega
      have hs_mod : ∀ s ∈ (X ^ 4 + X ^ 3 + X ^ 2 + X + 1).primeFactors,
          s % 5 ^ (k + 1) = 1 := by
        intro s hs
        have hs' : s ∈ ((Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) /
            Nat.gcd (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 5).primeFactors := by
          rwa [← hc5_eq, hc5_gcd, Nat.div_one]
        obtain ⟨hsp, hsdvd, hsne5⟩ :=
          (gcd_strip_primeFactors hp5 (by positivity) h25Y).mp hs'
        have : Fact s.Prime := ⟨hsp⟩
        have hY0 : (Y : ZMod s) ^ 4 + (Y : ZMod s) ^ 3 + (Y : ZMod s) ^ 2 + Y + 1 = 0 := by
          have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsdvd
          push_cast at hc; exact hc
        have hY5 : (Y : ZMod s) ^ 5 = 1 := by linear_combination ((Y : ZMod s) - 1) * hY0
        let x0 : ZMod s := ((r ^ u : ℕ) : ZMod s)
        have hx0_k : x0 ^ (5 ^ k) = (Y : ZMod s) := by
          dsimp [x0]; rw [← Nat.cast_pow, ← hY_eq]
        have hfull : x0 ^ (5 ^ (k + 1)) = 1 := by
          have : 5 ^ (k + 1) = 5 ^ k * 5 := by ring
          rw [this, pow_mul, hx0_k, hY5]
        have hshort : x0 ^ (5 ^ k) ≠ 1 := by
          rw [hx0_k]
          intro hY1
          rw [hY1] at hY0; norm_num at hY0
          exact hsne5 ((Nat.prime_dvd_prime_iff_eq hsp hp5).mp
            ((ZMod.natCast_eq_zero_iff 5 s).mp hY0))
        exact prime_mod_pow_of_order_tower hp5 hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (by positivity) hs_mod
      have hdvd_sub : 5 ^ (k + 1) ∣ X ^ 4 + X ^ 3 + X ^ 2 + X :=
        ⟨(X ^ 4 + X ^ 3 + X ^ 2 + X + 1) / 5 ^ (k + 1), by
          have := Nat.mod_add_div (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) (5 ^ (k + 1)); omega⟩
      have hdvd_mul : 5 ^ (k + 1) ∣ X * (X ^ 4 - 1) := by
        refine hdvd_sub.trans ⟨X - 1, ?_⟩
        zify [show 1 ≤ X by omega, Nat.one_le_pow 4 X (by omega)]; ring
      exact hcop_X.dvd_of_dvd_mul_left hdvd_mul

private lemma seven_adic_lock {X r b : ℕ} (hX9 : 9 ≤ X) (hX7 : X % 7 ≠ 0) (hro : Odd r)
    (hc7_eq : ((X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) /
        Nat.gcd (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 7).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 +
          (r ^ b) ^ 2 + r ^ b + 1) 7).primeFactors) :
    7 ^ (padicValNat 7 b + 1) ∣ X ^ 6 - 1 := by
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  set k := padicValNat 7 b
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [zero_add, pow_one]
    have hfin : ∀ v : Fin 7, v.1 ≠ 0 → (v.1 ^ 6 + 6) % 7 = 0 := by decide
    have hm : X ≡ X % 7 [MOD 7] := (Nat.mod_modEq X 7).symm
    have heq : (X ^ 6 + 6) % 7 = ((X % 7) ^ 6 + 6) % 7 := (hm.pow 6).add rfl
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero
      (heq.trans (hfin ⟨X % 7, Nat.mod_lt X (by decide)⟩ hX7))
    have hX6 : 7 ≤ X ^ 6 := by
      have : X ≤ X ^ 6 := le_self_pow (by omega) (by decide)
      omega
    exact ⟨t - 1, by omega⟩
  · obtain ⟨u, hu⟩ : 7 ^ k ∣ b := pow_padicValNat_dvd
    set Y := r ^ b with hY_def
    have hYo : Odd Y := hro.pow (n := b)
    have hY_eq : Y = (r ^ u) ^ (7 ^ k) := by rw [hY_def, hu, mul_comm, pow_mul]
    have hgt1 : 1 < 7 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
    have h49Y : ¬ 7 ^ 2 ∣ Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 := by
      intro hd
      have hd7 : 7 ∣ Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 := dvd_trans ⟨7, by ring⟩ hd
      have hfin : ∀ v : Fin 7,
          (v.1 ^ 6 + v.1 ^ 5 + v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 7 = 0 → v.1 = 1 := by
        decide
      have hm : Y ≡ Y % 7 [MOD 7] := (Nat.mod_modEq Y 7).symm
      have heq := ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
        (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
      have hY7 : Y % 7 = 1 :=
        hfin ⟨Y % 7, Nat.mod_lt Y (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd7)
      obtain ⟨c, hc⟩ : ∃ c, Y = 7 * c + 1 := ⟨Y / 7, by omega⟩
      have hexp : Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 =
          49 * (2401 * c ^ 6 + 2401 * c ^ 5 + 1029 * c ^ 4 + 245 * c ^ 3 + 35 * c ^ 2 + 3 * c) +
            7 := by rw [hc]; ring
      omega
    let c7X := (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) /
      Nat.gcd (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 7
    have hc7X_pos : 0 < c7X :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ 7))
        (Nat.gcd_pos_of_pos_right _ (by decide))
    have hs_mod : ∀ s ∈ c7X.primeFactors, s % 7 ^ (k + 1) = 1 := by
      intro s hs
      rw [hc7_eq] at hs
      obtain ⟨hsp, hsdvd, hsne7⟩ :=
        (gcd_strip_primeFactors hp7 (by positivity) h49Y).mp hs
      have : Fact s.Prime := ⟨hsp⟩
      have hY0 : (Y : ZMod s) ^ 6 + (Y : ZMod s) ^ 5 + (Y : ZMod s) ^ 4 +
          (Y : ZMod s) ^ 3 + (Y : ZMod s) ^ 2 + Y + 1 = 0 := by
        have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsdvd
        push_cast at hc; exact hc
      have hY7 : (Y : ZMod s) ^ 7 = 1 := by linear_combination ((Y : ZMod s) - 1) * hY0
      let x0 : ZMod s := ((r ^ u : ℕ) : ZMod s)
      have hx0_k : x0 ^ (7 ^ k) = (Y : ZMod s) := by
        dsimp [x0]; rw [← Nat.cast_pow, ← hY_eq]
      have hfull : x0 ^ (7 ^ (k + 1)) = 1 := by
        have : 7 ^ (k + 1) = 7 ^ k * 7 := by ring
        rw [this, pow_mul, hx0_k, hY7]
      have hshort : x0 ^ (7 ^ k) ≠ 1 := by
        rw [hx0_k]
        intro hY1
        rw [hY1] at hY0; norm_num at hY0
        exact hsne7 ((Nat.prime_dvd_prime_iff_eq hsp hp7).mp
          ((ZMod.natCast_eq_zero_iff 7 s).mp hY0))
      exact prime_mod_pow_of_order_tower hp7 hsp hfull hshort
    have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ hc7X_pos hs_mod
    have hdvd_c7 : 7 ^ (k + 1) ∣ c7X - 1 :=
      ⟨c7X / 7 ^ (k + 1), by have := Nat.mod_add_div c7X (7 ^ (k + 1)); omega⟩
    by_cases hX1 : X % 7 = 1
    · have hd7_phi : 7 ∣ X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
        have hm : X ≡ 1 [MOD 7] := by rw [show 1 = X % 7 by omega]; exact (Nat.mod_modEq X 7).symm
        have hmeq : X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 ≡
            1 ^ 6 + 1 ^ 5 + 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 [MOD 7] :=
          ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
            (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
        exact Nat.dvd_of_mod_eq_zero hmeq
      have hgcd7 : Nat.gcd (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 7 = 7 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ 7) (Nat.dvd_gcd hd7_phi dvd_rfl)
      have h7mul : 7 * c7X = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
        dsimp [c7X]; rw [hgcd7]; exact Nat.mul_div_cancel' hd7_phi
      let u0 := padicValNat 7 (X - 1)
      have h7_Xm1 : 7 ∣ X - 1 := ⟨X / 7, by omega⟩
      have hu0_ge1 : 1 ≤ u0 := by
        have := (padicValNat_dvd_iff 1 (X - 1)).mp (by simpa using h7_Xm1)
        rcases this with h0 | hle
        · omega
        · exact hle
      obtain ⟨c, hc⟩ : 7 ^ u0 ∣ X - 1 := pow_padicValNat_dvd
      have hnot_u0_succ : ¬ 7 ^ (u0 + 1) ∣ X - 1 := by
        rw [padicValNat_dvd_iff (u0 + 1) (X - 1)]
        change ¬ (X - 1 = 0 ∨ u0 + 1 ≤ u0)
        omega
      have hc_not7 : ¬ 7 ∣ c := fun ⟨w, hw⟩ => hnot_u0_succ ⟨w, by rw [hc, hw]; ring⟩
      have hle_u0 : k + 1 ≤ u0 := by
        by_contra! hlt_u0
        have hd_u0 : 7 ^ (u0 + 1) ∣ c7X - 1 :=
          (Nat.pow_dvd_pow 7 (show u0 + 1 ≤ k + 1 by omega)).trans hdvd_c7
        have hd_u2 : 7 ^ (u0 + 2) ∣ 7 * (c7X - 1) := by
          obtain ⟨m, hm⟩ := hd_u0
          exact ⟨m, by rw [hm]; ring⟩
        let t := 7 ^ u0 * c
        have hXt : X = t + 1 := by omega
        have hexp : 7 * (c7X - 1) =
            21 * t + 7 * t ^ 2 * (5 + 5 * t + 3 * t ^ 2 + t ^ 3) + t ^ 6 := by
          zify [hc7X_pos]
          have h7z : (7 : ℤ) * c7X = (X : ℤ) ^ 6 + (X : ℤ) ^ 5 + (X : ℤ) ^ 4 +
              (X : ℤ) ^ 3 + (X : ℤ) ^ 2 + X + 1 := by exact_mod_cast h7mul
          have hXtz : (X : ℤ) = t + 1 := by exact_mod_cast hXt
          rw [hXtz] at h7z
          linear_combination h7z
        rw [hexp] at hd_u2
        have hd_mid : 7 ^ (u0 + 2) ∣ 7 * t ^ 2 * (5 + 5 * t + 3 * t ^ 2 + t ^ 3) := by
          have hp : 7 * t ^ 2 = 7 ^ (2 * u0 + 1) * c ^ 2 := by dsimp [t]; ring
          rw [hp, mul_assoc]
          exact (Nat.pow_dvd_pow 7 (by omega : u0 + 2 ≤ 2 * u0 + 1)).trans (dvd_mul_right _ _)
        have hd_t6 : 7 ^ (u0 + 2) ∣ t ^ 6 := by
          have hp : t ^ 6 = 7 ^ (6 * u0) * c ^ 6 := by dsimp [t]; ring
          rw [hp]
          exact (Nat.pow_dvd_pow 7 (by omega : u0 + 2 ≤ 6 * u0)).trans (dvd_mul_right _ _)
        have hd_21t : 7 ^ (u0 + 2) ∣ 21 * t := by
          have h12 := (Nat.dvd_add_iff_left hd_t6).mpr hd_u2
          exact (Nat.dvd_add_iff_left hd_mid).mpr h12
        have h21_eq : 21 * t = 7 ^ (u0 + 1) * (3 * c) := by dsimp [t]; ring
        have hd_3c : 7 ∣ 3 * c := by
          have : 7 ^ (u0 + 1) * 7 ∣ 7 ^ (u0 + 1) * (3 * c) := by
            simpa [pow_succ, h21_eq] using hd_21t
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide) (u0 + 1)) this
        have hcop73 : Nat.Coprime 7 3 := by decide
        exact hc_not7 (hcop73.dvd_of_dvd_mul_left hd_3c)
      exact (Nat.pow_dvd_pow 7 hle_u0).trans (pow_padicValNat_dvd.trans
        ⟨X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1, by
          zify [show 1 ≤ X by omega, Nat.one_le_pow 6 X (by omega)]; ring⟩)
    · have hc7_gcd : Nat.gcd (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) 7 = 1 := by
        rcases (Nat.dvd_prime hp7).mp (Nat.gcd_dvd_right _ 7) with h | h
        · exact h
        · exfalso
          have hd7 := h ▸ Nat.gcd_dvd_left _ 7
          have hfin : ∀ v : Fin 7, v.1 ≠ 1 →
              (v.1 ^ 6 + v.1 ^ 5 + v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 7 ≠ 0 := by decide
          have hm : X ≡ X % 7 [MOD 7] := (Nat.mod_modEq X 7).symm
          have heq := ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
            (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
          exact hfin ⟨X % 7, Nat.mod_lt X (by decide)⟩ hX1 (heq ▸ Nat.mod_eq_zero_of_dvd hd7)
      have hc7_val : c7X = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
        dsimp [c7X]; rw [hc7_gcd, Nat.div_one]
      rw [hc7_val] at hdvd_c7
      have hdvd_mul : 7 ^ (k + 1) ∣ X * (X ^ 6 - 1) := by
        refine hdvd_c7.trans ⟨X - 1, ?_⟩
        have h1 : 1 ≤ X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by omega
        zify [h1, show 1 ≤ X by omega, Nat.one_le_pow 6 X (by omega)]; ring
      have hcop_X : Nat.Coprime (7 ^ (k + 1)) X :=
        (hp7.coprime_iff_not_dvd.mpr (fun hd => hX7 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
      exact hcop_X.dvd_of_dvd_mul_left hdvd_mul

private lemma order_ge_three_of_lt {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hou : Odd u) (hov : Odd v) (hlt : u < v) :
    3 ≤ orderOf (u : ZMod v) := by
  have : Fact v.Prime := ⟨hv⟩
  have hu3 : 3 ≤ u := by have := hu.two_le; have := hou.not_two_dvd_nat; omega
  have hgap : u + 2 ≤ v := by
    obtain ⟨a, rfl⟩ := hou
    obtain ⟨c, rfl⟩ := hov
    omega
  have hnz : (u : ZMod v) ≠ 0 := fun hz => by
    have := Nat.le_of_dvd hu.pos ((ZMod.natCast_eq_zero_iff u v).mp hz)
    omega
  have hpos : 0 < orderOf (u : ZMod v) :=
    Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hnz) (by omega)
  have hne1 : orderOf (u : ZMod v) ≠ 1 := fun h1 => by
    have hu1 : (u : ZMod v) = 1 := by simpa [h1] using pow_orderOf_eq_one (u : ZMod v)
    have hz : ((u - 1 : ℕ) : ZMod v) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one, hu1, sub_self]
    have := Nat.le_of_dvd (by omega : 0 < u - 1) ((ZMod.natCast_eq_zero_iff _ v).mp hz)
    omega
  have hne2 : orderOf (u : ZMod v) ≠ 2 := fun h2 => by
    have hu2 : (u : ZMod v) ^ 2 = 1 := by simpa [h2] using pow_orderOf_eq_one (u : ZMod v)
    have hz : ((u ^ 2 - 1 : ℕ) : ZMod v) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow 2 u (by omega)), Nat.cast_pow, Nat.cast_one, hu2, sub_self]
    have hdvd : v ∣ (u - 1) * (u + 1) := by
      have hfac : u ^ 2 - 1 = (u - 1) * (u + 1) := by
        zify [show 1 ≤ u by omega, Nat.one_le_pow 2 u (by omega)]; ring
      exact hfac ▸ (ZMod.natCast_eq_zero_iff _ v).mp hz
    rcases hv.dvd_mul.mp hdvd with hd1 | hd2
    · have := Nat.le_of_dvd (by omega : 0 < u - 1) hd1; omega
    · have := Nat.le_of_dvd (by omega : 0 < u + 1) hd2; omega
  omega

private lemma quad_eq_of_dvd_of_sq_mod {u v P : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hou : Odd u) (hov : Odd v) (hlt : u < v) (hu_sq : u ∣ v ^ 2 - 1)
    (hP_odd : Odd P) (hP_mod : P % u = 1) (hP_ub : P ≤ u ^ 2 + u + 1)
    (hv_dvd : v ∣ P) : v = P := by
  have hu3 : 3 ≤ u := by have := hu.two_le; have := hou.not_two_dvd_nat; omega
  have hgap : u + 2 ≤ v := by
    obtain ⟨a, rfl⟩ := hou
    obtain ⟨c, rfl⟩ := hov
    omega
  obtain ⟨t, ht⟩ := hv_dvd
  have hto : Odd t := by
    by_contra hte
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hte
    exact hP_odd.not_two_dvd_nat ⟨v * m, by rw [ht]; ring⟩
  by_cases ht1 : t = 1
  · subst ht1; omega
  · exfalso
    have ht_ge3 : 3 ≤ t := by obtain ⟨m, rfl⟩ := hto; omega
    have hv_pm : u ∣ v - 1 ∨ u ∣ v + 1 := by
      have hfac : v ^ 2 - 1 = (v - 1) * (v + 1) := by
        zify [show 1 ≤ v by omega, Nat.one_le_pow 2 v (by omega)]; ring
      exact hu.dvd_mul.mp (hfac ▸ hu_sq)
    have ht_ge : 2 * u - 1 ≤ t := by
      rcases hv_pm with hvm1 | hvp1
      · have hvm : v % u = 1 := by
          obtain ⟨k, hk⟩ := hvm1
          have hvk : v = u * k + 1 := by omega
          rw [hvk, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have htm : t % u = 1 := by
          have hm := hP_mod
          rw [ht, Nat.mul_mod, hvm, one_mul, Nat.mod_mod] at hm
          exact hm
        have hdiv : u * (t / u) + 1 = t := by
          have := Nat.mod_add_div t u; rw [htm] at this; omega
        have htu_pos : 0 < t / u := by
          by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hdiv; omega
        have htu_even : Even (t / u) := by
          by_contra htu_odd
          have := (hou.mul (Nat.not_even_iff_odd.mp htu_odd)).add_odd odd_one
          exact hto.not_two_dvd_nat (even_iff_two_dvd.mp (hdiv ▸ this))
        obtain ⟨c, hc⟩ := htu_even
        have hc1 : 1 ≤ c := by omega
        have : u * 2 ≤ u * (t / u) := Nat.mul_le_mul_left u (by omega)
        omega
      · obtain ⟨k, hk⟩ := hvp1
        have hu_tp1 : u ∣ t + 1 := by
          have hzP : ((P : ℤ) - 1) % u = 0 := by
            have hdiv := Nat.mod_add_div P u
            rw [hP_mod] at hdiv
            have hsub : (P : ℤ) - 1 = (u : ℤ) * (P / u : ℕ) := by omega
            rw [hsub, Int.mul_emod_right]
          have hzv : (v : ℤ) = (u : ℤ) * k - 1 := by omega
          have hz_prod : (u : ℤ) ∣ (t : ℤ) + 1 := by
            obtain ⟨q0, hq0⟩ := Int.dvd_of_emod_eq_zero hzP
            refine ⟨k * t - q0, ?_⟩
            have ht_z : (P : ℤ) = (v : ℤ) * t := by exact_mod_cast ht
            rw [ht_z, hzv] at hq0
            linear_combination -hq0
          exact Int.natCast_dvd_natCast.mp (by push_cast; exact hz_prod)
        obtain ⟨c, hc⟩ := hu_tp1
        have hc_pos : 0 < c := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hc
        have hc_even : Even c := by
          by_contra hco
          have := hou.mul (Nat.not_even_iff_odd.mp hco)
          have hte' : Even (t + 1) := hto.add_odd odd_one
          exact this.not_two_dvd_nat (even_iff_two_dvd.mp (hc ▸ hte'))
        obtain ⟨m, rfl⟩ := hc_even
        have hm1 : 1 ≤ m := by omega
        have : u * 2 ≤ u * (m + m) := Nat.mul_le_mul_left u (by omega)
        omega
    have hmul_ge : (u + 2) * (2 * u - 1) ≤ v * t := Nat.mul_le_mul hgap ht_ge
    have hprod_gt : u ^ 2 + u + 1 < (u + 2) * (2 * u - 1) := by
      zify [show 1 ≤ 2 * u by omega]
      nlinarith
    omega

private lemma not_quad_partner_of_sq_add_one {u v : ℕ} (hou : Odd u) (hu3 : 3 ≤ u)
    (hquad : v = u ^ 2 + u + 1 ∨ v = u ^ 2 - u + 1)
    (hsame : ∀ s ∈ ((u ^ 2 + 1) / 2).primeFactors, s ∣ v ^ 4 + 1) : False := by
  have ⟨hhu, hou_half⟩ := half_spec hou
  have hgt1 : 1 < (u ^ 2 + 1) / 2 := by nlinarith
  let s := ((u ^ 2 + 1) / 2).minFac
  have hsp : s.Prime := Nat.minFac_prime hgt1.ne'
  have hsd_half : s ∣ (u ^ 2 + 1) / 2 := Nat.minFac_dvd _
  have hso : Odd s := hsp.odd_of_ne_two
    (fun e => hou_half.not_two_dvd_nat (by rw [e] at hsd_half; exact hsd_half))
  have : Fact s.Prime := ⟨hsp⟩
  have hsm : s ∈ ((u ^ 2 + 1) / 2).primeFactors := hsp.mem_primeFactors hsd_half hou_half.pos.ne'
  have hsd_u2 : s ∣ u ^ 2 + 1 := hsd_half.trans ⟨2, by rw [mul_comm, hhu]⟩
  have hsd_v4 : s ∣ v ^ 4 + 1 := hsame s hsm
  have hu_sq : (u : ZMod s) ^ 2 = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsd_u2
    push_cast at hc; exact hc
  have hv4_0 : (v : ZMod s) ^ 4 + 1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hsd_v4
    push_cast at hc; exact hc
  have hv_pm : (v : ZMod s) = (u : ZMod s) ∨ (v : ZMod s) = -(u : ZMod s) := by
    rcases hquad with hplus | hminus
    · left
      rw [hplus]; push_cast
      linear_combination hu_sq
    · right
      have hu12 : u ≤ u ^ 2 := by nlinarith
      have hvc : (v : ZMod s) = (((u ^ 2 - u + 1 : ℕ) : ℤ) : ZMod s) := by rw [hminus]; norm_cast
      have hzc : ((u ^ 2 - u + 1 : ℕ) : ℤ) = (u : ℤ) ^ 2 - u + 1 := by zify [hu12]
      rw [hvc, hzc]; push_cast
      linear_combination hu_sq
  have hv4_1 : (v : ZMod s) ^ 4 = 1 := by
    rcases hv_pm with hv1 | hv2
    · rw [hv1, show (u : ZMod s) ^ 4 = ((u : ZMod s) ^ 2) ^ 2 by ring, hu_sq]; norm_num
    · rw [hv2, show (-(u : ZMod s)) ^ 4 = ((u : ZMod s) ^ 2) ^ 2 by ring, hu_sq]; norm_num
  rw [hv4_1] at hv4_0
  have h2_0 : (2 : ZMod s) = 0 := by norm_num at hv4_0; exact hv4_0
  have hd2 : s ∣ 2 := (ZMod.natCast_eq_zero_iff 2 s).mp h2_0
  exact hso.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp hd2 ▸ dvd_rfl)

private lemma odd_prime_dvd_of_dvd_two_pow_mul {r e m : ℕ} (hrp : r.Prime) (hro : Odd r)
    (hd : r ∣ 2 ^ e * m) : r ∣ m := by
  rcases hrp.dvd_mul.mp hd with hd2 | hdm
  · exact False.elim (hro.not_two_dvd_nat
      ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow hd2) ▸ dvd_rfl))
  · exact hdm

private lemma dvd_exp_of_period {p r b M d : ℕ} (hr_pos : 0 < r) (hp_gt1 : 1 < p)
    (hp_dvd : p ∣ r ^ b - 1) (hd_M : d ∣ M) (hM_pos : 0 < M)
    (hpowM : (r ^ M) % p = 1)
    (honly : ∀ i : Fin M, (r ^ i.1) % p = 1 → d ∣ i.1) : d ∣ b := by
  have hrb_mod : (r ^ b) % p = 1 := by
    obtain ⟨k, hk⟩ := hp_dvd
    have hr1 : 1 ≤ r ^ b := pow_pos hr_pos b
    have hrb_eq : r ^ b = p * k + 1 := by omega
    rw [hrb_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp_gt1]
  have hm_pow : ∀ q0 : ℕ, ((r ^ M) ^ q0) % p = 1 := by
    intro q0
    induction q0 with
    | zero => exact Nat.mod_eq_of_lt hp_gt1
    | succ q0 ih =>
      rw [pow_succ, Nat.mul_mod, ih, hpowM, one_mul, Nat.mod_eq_of_lt hp_gt1]
  have hrem_mod : (r ^ (b % M)) % p = 1 := by
    have hb_div : b = M * (b / M) + b % M := (Nat.mod_add_div b M).symm.trans (add_comm _ _)
    have hsplit : r ^ b = (r ^ M) ^ (b / M) * r ^ (b % M) := by
      conv_lhs => rw [hb_div, pow_add, pow_mul]
    rw [hsplit, Nat.mul_mod, hm_pow (b / M), one_mul, Nat.mod_mod] at hrb_mod
    exact hrb_mod
  have hd_rem : d ∣ b % M := honly ⟨b % M, Nat.mod_lt b hM_pos⟩ hrem_mod
  have hb_eq : b = b % M + M * (b / M) := (Nat.mod_add_div b M).symm
  rw [hb_eq]
  exact dvd_add hd_rem (hd_M.trans (dvd_mul_right M (b / M)))

private lemma odd_pow_add_one_dvd (z m : ℕ) : z + 1 ∣ z ^ (2 * m + 1) + 1 := by
  suffices hz : ((z : ℤ) + 1) ∣ (z : ℤ) ^ (2 * m + 1) + 1 by
    exact Int.natCast_dvd_natCast.mp (by push_cast; exact hz)
  induction m with
  | zero => exact ⟨1, by ring⟩
  | succ m ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨(z : ℤ) ^ 2 * S - (z : ℤ) + 1, ?_⟩
    have hexp : (z : ℤ) ^ (2 * (m + 1) + 1) = (z : ℤ) ^ 2 * (z : ℤ) ^ (2 * m + 1) := by ring
    rw [hexp]
    linear_combination (z : ℤ) ^ 2 * hS

end OMA.P_mo_134257_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_134257_R1_H2_R1.H1 := by
  intro p a r b hpp hrp hpo hro ha2 hb2 hq25 hr_dvd hlt hp_dvd hX8 hY8
    c hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  simp only [c] at hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  clear_value c; clear c
  have hp3 : 3 ≤ p := by have := hpp.two_le; have := hpo.not_two_dvd_nat; omega
  have hr3 : 3 ≤ r := by have := hrp.two_le; have := hro.not_two_dvd_nat; omega
  have hXo : Odd (p ^ a) := hpo.pow (n := a)
  have hYo : Odd (r ^ b) := hro.pow (n := b)
  have hY9 : 9 ≤ r ^ b := by omega
  -- 1 & 2: Bidirectional upgraded 2-adic Euler-reciprocity locks
  have hv2_p : 2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1 :=
    OMA.P_mo_134257_R1_H2_R1_H1.upgraded_two_adic_lock hXo hro (by omega) hr_dvd
      (fun s hs => hc8_eq ▸ hs)
  have hv2_r : 2 ^ (padicValNat 2 a + 4) ∣ (r ^ b) ^ 2 - 1 :=
    OMA.P_mo_134257_R1_H2_R1_H1.upgraded_two_adic_lock hYo hpo (by omega) hp_dvd
      (fun s hs => hc8_eq.symm ▸ hs)
  -- 3: Unconditional exclusion of mutual p, r ≡ ±3 (mod 8) bases
  have hmut8 : ¬ ((p % 8 = 3 ∨ p % 8 = 5) ∧ (r % 8 = 3 ∨ r % 8 = 5)) := by
    rintro ⟨hp35, hr35⟩
    have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by omega)
      (OMA.P_mo_134257_R1_H2_R1_H1.not_sixteen_dvd_sq_sub_one_of_mod_eight hp35) hv2_p
    have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
      (OMA.P_mo_134257_R1_H2_R1_H1.not_sixteen_dvd_sq_sub_one_of_mod_eight hr35) hv2_r
    omega
  -- 4 & 5: Bidirectional even-exponent mod-24 locks
  have hmod24_r : Even a → (r ^ b) % 24 = 1 ∨ (r ^ b) % 24 = 9 ∨ (r ^ b) % 24 = 23 :=
    fun hae => OMA.P_mo_134257_R1_H2_R1_H1.mod_24_of_even_partner hpo hae hY8 hc6_eq.symm
  have hmod24_p : Even b → (p ^ a) % 24 = 1 ∨ (p ^ a) % 24 = 9 ∨ (p ^ a) % 24 = 23 :=
    fun hbe => OMA.P_mo_134257_R1_H2_R1_H1.mod_24_of_even_partner hro hbe hX8 hc6_eq
  -- 6..11: Bidirectional {3, 5, 7}-adic valuation locks
  have pow_mod_ne_zero {u e l : ℕ} (hl : l.Prime) (hu : u.Prime) (hne : u ≠ l) :
      (u ^ e) % l ≠ 0 := fun h0 =>
    hne ((Nat.prime_dvd_prime_iff_eq hl hu).mp (hl.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))).symm
  have hv3_p : p ≠ 3 → 3 ^ (padicValNat 3 b + 1) ∣ (p ^ a) ^ 2 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.three_adic_lock (by omega)
      (pow_mod_ne_zero Nat.prime_three hpp hne) hro hc3_eq hc6_eq
  have hv3_r : r ≠ 3 → 3 ^ (padicValNat 3 a + 1) ∣ (r ^ b) ^ 2 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.three_adic_lock hY9
      (pow_mod_ne_zero Nat.prime_three hrp hne) hpo hc3_eq.symm hc6_eq.symm
  have hv5_p : p ≠ 5 → 5 ^ (padicValNat 5 b + 1) ∣ (p ^ a) ^ 4 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.five_adic_lock (by omega)
      (pow_mod_ne_zero (by decide) hpp hne) hro hc5_eq hc10_eq
  have hv5_r : r ≠ 5 → 5 ^ (padicValNat 5 a + 1) ∣ (r ^ b) ^ 4 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.five_adic_lock hY9
      (pow_mod_ne_zero (by decide) hrp hne) hpo hc5_eq.symm hc10_eq.symm
  have hv7_p : p ≠ 7 → 7 ^ (padicValNat 7 b + 1) ∣ (p ^ a) ^ 6 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.seven_adic_lock (by omega)
      (pow_mod_ne_zero (by decide) hpp hne) hro hc7_eq
  have hv7_r : r ≠ 7 → 7 ^ (padicValNat 7 a + 1) ∣ (r ^ b) ^ 6 - 1 := fun hne =>
    OMA.P_mo_134257_R1_H2_R1_H1.seven_adic_lock hY9
      (pow_mod_ne_zero (by decide) hrp hne) hpo hc7_eq.symm
  -- Distinctness and order divisibilities
  have hp_ne_r : p ≠ r := fun heq => by
    subst heq
    have hd_pa : p ∣ p ^ a := dvd_pow_self p (by omega)
    have hsum : p ∣ (p ^ a - 1) + 1 := by rwa [Nat.sub_add_cancel hXo.pos]
    exact hpp.not_dvd_one ((Nat.dvd_add_iff_right hr_dvd).mpr hsum)
  have hFact_p : Fact p.Prime := ⟨hpp⟩
  have hFact_r : Fact r.Prime := ⟨hrp⟩
  have hrb_one : (r : ZMod p) ^ b = 1 := by
    have hd : ((r ^ b - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    have hadd : r ^ b - 1 + 1 = r ^ b := Nat.sub_add_cancel hYo.pos
    have h1 := congrArg (fun n : ℕ => (n : ZMod p)) hadd
    push_cast at h1; rw [hd, zero_add] at h1; exact h1.symm
  have hpa_one : (p : ZMod r) ^ a = 1 := by
    have hd : ((p ^ a - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_dvd
    have hadd : p ^ a - 1 + 1 = p ^ a := Nat.sub_add_cancel hXo.pos
    have h1 := congrArg (fun n : ℕ => (n : ZMod r)) hadd
    push_cast at h1; rw [hd, zero_add] at h1; exact h1.symm
  have hdp_dvd_b : orderOf (r : ZMod p) ∣ b := orderOf_dvd_iff_pow_eq_one.mpr hrb_one
  have hdr_dvd_a : orderOf (p : ZMod r) ∣ a := orderOf_dvd_iff_pow_eq_one.mpr hpa_one
  -- 13: Small-exponent exclusion for b = 2
  have hb2_excl : b = 2 → p < r ∧ Odd a ∧ 5 ≤ a ∧ 5 ≤ orderOf (p : ZMod r) := by
    intro hb_eq2
    have hlt_sq : p ^ 2 < r ^ 2 := by
      calc p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hpp.pos ha2
        _ < r ^ 2 := hb_eq2 ▸ hlt
    have hp_lt_r : p < r := by
      by_contra! hr_le_p
      have := Nat.pow_le_pow_left hr_le_p 2
      omega
    have hao : Odd a := by
      by_contra hnae
      obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hnae
      have hm_pos : 0 < m := by omega
      have hpm_lt_r : p ^ m < r := by
        by_contra! hr_le_pm
        have hsq : r ^ 2 ≤ (p ^ m) ^ 2 := Nat.pow_le_pow_left hr_le_pm 2
        have h2m : (p ^ m) ^ 2 = p ^ (m + m) := by rw [← pow_mul, mul_comm, pow_mul]; ring
        have := hb_eq2 ▸ hlt
        omega
      have hfac : p ^ (m + m) - 1 = (p ^ m - 1) * (p ^ m + 1) := by
        have h1 : 1 ≤ p ^ m := pow_pos hpp.pos m
        have h2 : 1 ≤ p ^ (m + m) := pow_pos hpp.pos (m + m)
        zify [h1, h2]
        have : (p : ℤ) ^ (m + m) = ((p : ℤ) ^ m) ^ 2 := by rw [pow_add]; ring
        rw [this]; ring
      rcases hrp.dvd_mul.mp (hfac ▸ hr_dvd) with hd1 | hd2
      · have hpm3 : 3 ≤ p ^ m := hp3.trans (le_self_pow (by omega) hm_pos.ne')
        have := Nat.le_of_dvd (by omega : 0 < p ^ m - 1) hd1
        omega
      · obtain ⟨t, ht⟩ := hd2
        have hte : Even t := by
          by_contra hto
          have hodd_rhs := hro.mul (Nat.not_even_iff_odd.mp hto)
          have hev_lhs : Even (p ^ m + 1) := (hpo.pow (n := m)).add_odd odd_one
          exact hodd_rhs.not_two_dvd_nat (even_iff_two_dvd.mp (ht ▸ hev_lhs))
        obtain ⟨c, rfl⟩ := hte
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp at ht
          · exact hpos
        have : r * 2 ≤ r * (c + c) := Nat.mul_le_mul_left r (by omega)
        omega
    have hdr_ge3 : 3 ≤ orderOf (p : ZMod r) :=
      OMA.P_mo_134257_R1_H2_R1_H1.order_ge_three_of_lt hpp hrp hpo hro hp_lt_r
    have hdr_odd : Odd (orderOf (p : ZMod r)) := by
      obtain ⟨k, hk⟩ := hdr_dvd_a
      by_contra hde
      obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp hde
      exact hao.not_two_dvd_nat ⟨c * k, by rw [hk, hc]; ring⟩
    have hdr_ne4 : orderOf (p : ZMod r) ≠ 4 := fun h4 => by
      rw [h4] at hdr_odd; exact absurd hdr_odd (by decide)
    have hdr_ne3 : orderOf (p : ZMod r) ≠ 3 := fun h3 => by
      obtain ⟨hf3, hs3⟩ := (orderOf_eq_iff (by decide : 0 < 3)).mp h3
      have hn1 : (p : ZMod r) ≠ 1 := by simpa using hs3 1 (by decide) (by decide)
      have hfac : ((p : ZMod r) - 1) * ((p : ZMod r) ^ 2 + p + 1) = 0 := by linear_combination hf3
      have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hn1)
      have hdvd3 : r ∣ p ^ 2 + p + 1 := by
        have hc : ((p ^ 2 + p + 1 : ℕ) : ZMod r) = 0 := by push_cast; exact h0
        exact (ZMod.natCast_eq_zero_iff _ r).mp hc
      have hP_odd : Odd (p ^ 2 + p + 1) := by
        obtain ⟨t, rfl⟩ := hpo; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
      have hP_mod : (p ^ 2 + p + 1) % p = 1 := by
        have : p ^ 2 + p + 1 = p * (p + 1) + 1 := by ring
        rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hr_eq : r = p ^ 2 + p + 1 :=
        OMA.P_mo_134257_R1_H2_R1_H1.quad_eq_of_dvd_of_sq_mod hpp hrp hpo hro hp_lt_r
          (hb_eq2 ▸ hp_dvd) hP_odd hP_mod le_rfl hdvd3
      have hdiv_p2 : (p ^ 2 + 1) / 2 ∣ ((p ^ a) ^ 2 + 1) / 2 := by
        obtain ⟨m, rfl⟩ := hao
        obtain ⟨S, hS⟩ : p ^ 2 + 1 ∣ (p ^ 2) ^ (2 * m + 1) + 1 :=
          OMA.P_mo_134257_R1_H2_R1_H1.odd_pow_add_one_dvd (p ^ 2) m
        refine ⟨S, ?_⟩
        have ⟨hhp, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec hpo
        have ⟨hhX, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hpo.pow (n := 2 * m + 1))
        have h2 : 2 * (((p ^ (2 * m + 1)) ^ 2 + 1) / 2) = 2 * (((p ^ 2 + 1) / 2) * S) := by
          calc 2 * (((p ^ (2 * m + 1)) ^ 2 + 1) / 2) = (p ^ (2 * m + 1)) ^ 2 + 1 := hhX
            _ = (p ^ 2) ^ (2 * m + 1) + 1 := by ring
            _ = (p ^ 2 + 1) * S := hS
            _ = (2 * ((p ^ 2 + 1) / 2)) * S := by rw [hhp]
            _ = 2 * (((p ^ 2 + 1) / 2) * S) := by ring
        omega
      refine OMA.P_mo_134257_R1_H2_R1_H1.not_quad_partner_of_sq_add_one hpo hp3 (Or.inl hr_eq) ?_
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd := (Nat.dvd_of_mem_primeFactors hs).trans hdiv_p2
      have hsm_X := hsp.mem_primeFactors hsd (OMA.P_mo_134257_R1_H2_R1_H1.half_spec hXo).2.pos.ne'
      have hsm_Y : s ∈ (((r ^ 2) ^ 2 + 1) / 2).primeFactors := by
        have hc4' := hc4_eq
        rw [hb_eq2] at hc4'
        rw [← hc4']
        exact hsm_X
      have ⟨hhY, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hro.pow (n := 2))
      have hp4 : (r ^ 2) ^ 2 + 1 = r ^ 4 + 1 := by ring
      have hdvd_Y : s ∣ (r ^ 2) ^ 2 + 1 :=
        (Nat.dvd_of_mem_primeFactors hsm_Y).trans ⟨2, by rw [mul_comm, hhY]⟩
      rwa [hp4] at hdvd_Y
    have hdr_ge5 : 5 ≤ orderOf (p : ZMod r) := by omega
    have ha_ge5 : 5 ≤ a := hdr_ge5.trans (Nat.le_of_dvd (by omega) hdr_dvd_a)
    exact ⟨hp_lt_r, hao, ha_ge5, hdr_ge5⟩
  -- 12: Small-exponent exclusion for a = 2 (including Bezout resultant 8 at b = 6)
  have ha2_excl : a = 2 → r < p ∧ 3 ≤ orderOf (r : ZMod p) ∧ 5 ≤ b ∧ b ≠ 6 := by
    intro ha_eq2
    have hr_dvd_p2 : r ∣ p ^ 2 - 1 := ha_eq2 ▸ hr_dvd
    have hr_lt_p : r < p := by
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [show 1 ≤ p by omega, Nat.one_le_pow 2 p (by omega)]; ring
      rcases hrp.dvd_mul.mp (hfac ▸ hr_dvd_p2) with hd1 | hd2
      · have := Nat.le_of_dvd (by omega : 0 < p - 1) hd1; omega
      · obtain ⟨t, ht⟩ := hd2
        have hte : Even t := by
          by_contra hto
          have hodd_rhs := hro.mul (Nat.not_even_iff_odd.mp hto)
          have hev_lhs : Even (p + 1) := hpo.add_odd odd_one
          exact hodd_rhs.not_two_dvd_nat (even_iff_two_dvd.mp (ht ▸ hev_lhs))
        obtain ⟨c, rfl⟩ := hte
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp at ht
          · exact hpos
        have : r * 2 ≤ r * (c + c) := Nat.mul_le_mul_left r (by omega)
        omega
    have hdp_ge3 : 3 ≤ orderOf (r : ZMod p) :=
      OMA.P_mo_134257_R1_H2_R1_H1.order_ge_three_of_lt hrp hpp hro hpo hr_lt_p
    have hb_ne2 : b ≠ 2 := fun he2 => by
      have := Nat.le_of_dvd (by decide) (he2 ▸ hdp_dvd_b); omega
    have hb_ne4 : b ≠ 4 := fun he4 => by
      have hdp_le4 := Nat.le_of_dvd (by decide) (he4 ▸ hdp_dvd_b)
      have hdp_4 : orderOf (r : ZMod p) = 4 := by
        have hne3 : orderOf (r : ZMod p) ≠ 3 := fun h3 => by
          have : 3 ∣ 4 := h3 ▸ he4 ▸ hdp_dvd_b; omega
        omega
      obtain ⟨hf4, hs4⟩ := (orderOf_eq_iff (by decide : 0 < 4)).mp hdp_4
      have hne2 : (r : ZMod p) ^ 2 ≠ 1 := hs4 2 (by decide) (by decide)
      have hneg1 : (r : ZMod p) ^ 2 = -1 :=
        (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hf4)).resolve_left hne2
      have hp_dvd_r2 : p ∣ r ^ 2 + 1 := by
        have hz : ((r ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
          push_cast; exact eq_neg_iff_add_eq_zero.mp hneg1
        exact (ZMod.natCast_eq_zero_iff _ p).mp hz
      obtain ⟨t, ht⟩ := hp_dvd_r2
      have hte : Even t := by
        by_contra hto
        have hodd_rhs := hpo.mul (Nat.not_even_iff_odd.mp hto)
        obtain ⟨k, hk⟩ := hro
        have hev_lhs : Even (r ^ 2 + 1) := ⟨2 * k ^ 2 + 2 * k + 1, by rw [hk]; ring⟩
        exact hodd_rhs.not_two_dvd_nat (even_iff_two_dvd.mp (ht ▸ hev_lhs))
      have ht_ge2 : 2 ≤ t := by
        obtain ⟨c, rfl⟩ := hte
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · simp at ht
          · exact hpos
        omega
      have hp_pm : r ∣ p - 1 ∨ r ∣ p + 1 := by
        have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          zify [show 1 ≤ p by omega, Nat.one_le_pow 2 p (by omega)]; ring
        exact hrp.dvd_mul.mp (hfac ▸ hr_dvd_p2)
      have ht_ge : r - 1 ≤ t := by
        rcases hp_pm with hpm1 | hpp1
        · obtain ⟨k, hk⟩ := hpm1
          have hpk : p = r * k + 1 := by omega
          have hr_tm1 : r ∣ t - 1 := by
            have hz : (r : ℤ) ∣ (t : ℤ) - 1 := by
              have htz : (r : ℤ) ^ 2 + 1 = ((r : ℤ) * k + 1) * t := by
                have := ht; rw [hpk] at this; exact_mod_cast this
              refine ⟨r - k * t, ?_⟩
              linear_combination -htz
            exact Int.natCast_dvd_natCast.mp (by zify [show 1 ≤ t by omega]; exact hz)
          have := Nat.le_of_dvd (by omega : 0 < t - 1) hr_tm1
          omega
        · obtain ⟨k, hk⟩ := hpp1
          have hr_tp1 : r ∣ t + 1 := by
            have hz : (r : ℤ) ∣ (t : ℤ) + 1 := by
              have htz : (r : ℤ) ^ 2 + 1 = ((r : ℤ) * k - 1) * t := by
                have hpk : (p : ℤ) = (r : ℤ) * k - 1 := by omega
                have htz0 : (r : ℤ) ^ 2 + 1 = (p : ℤ) * t := by exact_mod_cast ht
                rw [hpk] at htz0; exact htz0
              refine ⟨k * t - r, ?_⟩
              linear_combination htz
            exact Int.natCast_dvd_natCast.mp (by push_cast; exact hz)
          have := Nat.le_of_dvd (by omega : 0 < t + 1) hr_tp1
          omega
      have hgap : r + 2 ≤ p := by obtain ⟨u, rfl⟩ := hro; obtain ⟨v, rfl⟩ := hpo; omega
      have hmul_le : (r + 2) * (r - 1) ≤ p * t := Nat.mul_le_mul hgap ht_ge
      have hr_le3 : r ≤ 3 := by
        zify [show 1 ≤ r by omega] at hmul_le
        have htz : (p : ℤ) * t = (r : ℤ) ^ 2 + 1 := by exact_mod_cast ht.symm
        nlinarith
      have hr_is3 : r = 3 := by omega
      have hp_dvd10 : p ∣ 2 ^ 1 * 5 := by
        refine ⟨t, ?_⟩
        rw [hr_is3] at ht
        linarith
      have hp_is5 : p = 5 := by
        have hd5 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 1) hpp hpo hp_dvd10
        exact (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp hd5
      exact hmut8 ⟨by rw [hp_is5]; right; rfl, by rw [hr_is3]; left; rfl⟩
    -- Helper: ord_p(r) ∈ {3, 6} forces p = r^2 + r + 1 ∨ p = r^2 - r + 1
    have quad_p_of_ord36 (h36 : orderOf (r : ZMod p) = 3 ∨ orderOf (r : ZMod p) = 6) :
        p = r ^ 2 + r + 1 ∨ p = r ^ 2 - r + 1 := by
      rcases h36 with h3 | h6
      · left
        obtain ⟨hf3, hs3⟩ := (orderOf_eq_iff (by decide : 0 < 3)).mp h3
        have hn1 : (r : ZMod p) ≠ 1 := by simpa using hs3 1 (by decide) (by decide)
        have hfac : ((r : ZMod p) - 1) * ((r : ZMod p) ^ 2 + r + 1) = 0 := by
          linear_combination hf3
        have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hn1)
        have hdvd3 : p ∣ r ^ 2 + r + 1 :=
          (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h0)
        have hP_odd : Odd (r ^ 2 + r + 1) := by
          obtain ⟨t, rfl⟩ := hro; exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
        have hP_mod : (r ^ 2 + r + 1) % r = 1 := by
          have : r ^ 2 + r + 1 = r * (r + 1) + 1 := by ring
          rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact OMA.P_mo_134257_R1_H2_R1_H1.quad_eq_of_dvd_of_sq_mod hrp hpp hro hpo hr_lt_p
          hr_dvd_p2 hP_odd hP_mod le_rfl hdvd3
      · right
        obtain ⟨hf6, hs6⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp h6
        have hn3 : (r : ZMod p) ^ 3 ≠ 1 := hs6 3 (by decide) (by decide)
        have hn2 : (r : ZMod p) ^ 2 ≠ 1 := hs6 2 (by decide) (by decide)
        have h3neg : (r : ZMod p) ^ 3 = -1 :=
          (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hf6)).resolve_left hn3
        have hr_ne_neg1 : (r : ZMod p) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
        have hfac : ((r : ZMod p) + 1) * ((r : ZMod p) ^ 2 - r + 1) = 0 := by
          have : (r : ZMod p) ^ 3 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h3neg
          linear_combination this
        have h0 := (mul_eq_zero.mp hfac).resolve_left
          (fun h => hr_ne_neg1 (eq_neg_iff_add_eq_zero.mpr h))
        have hr12 : r ≤ r ^ 2 := by nlinarith
        have hdvd6 : p ∣ r ^ 2 - r + 1 := by
          have hcz : (((r ^ 2 - r + 1 : ℕ) : ℤ) : ZMod p) = 0 := by
            have : ((r ^ 2 - r + 1 : ℕ) : ℤ) = (r : ℤ) ^ 2 - r + 1 := by zify [hr12]
            rw [this]; push_cast; exact h0
          exact (ZMod.natCast_eq_zero_iff _ p).mp (by exact_mod_cast hcz)
        have hP_odd : Odd (r ^ 2 - r + 1) := by
          obtain ⟨t, rfl⟩ := hro; refine ⟨2 * t ^ 2 + t, ?_⟩
          zify [show 2 * t + 1 ≤ (2 * t + 1) ^ 2 by nlinarith]; ring
        have hP_mod : (r ^ 2 - r + 1) % r = 1 := by
          have h : r ^ 2 - r + 1 = r * (r - 1) + 1 := by
            zify [hr12, show 1 ≤ r by omega]; ring
          rw [h, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        exact OMA.P_mo_134257_R1_H2_R1_H1.quad_eq_of_dvd_of_sq_mod hrp hpp hro hpo hr_lt_p
          hr_dvd_p2 hP_odd hP_mod (by omega) hdvd6
    have hb_ne3 : b ≠ 3 := fun he3 => by
      have hdp_le3 := Nat.le_of_dvd (by decide) (he3 ▸ hdp_dvd_b)
      have hp_quad := quad_p_of_ord36 (Or.inl (by omega))
      have hdiv_r2 : (r ^ 2 + 1) / 2 ∣ ((r ^ 3) ^ 2 + 1) / 2 := by
        refine ⟨r ^ 4 - r ^ 2 + 1, ?_⟩
        have ⟨hhr, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec hro
        have ⟨hhY, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hro.pow (n := 3))
        have hr24 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right hrp.pos (by decide)
        have h2 : 2 * (((r ^ 3) ^ 2 + 1) / 2) = 2 * (((r ^ 2 + 1) / 2) * (r ^ 4 - r ^ 2 + 1)) := by
          calc 2 * (((r ^ 3) ^ 2 + 1) / 2) = (r ^ 3) ^ 2 + 1 := hhY
            _ = (r ^ 2 + 1) * (r ^ 4 - r ^ 2 + 1) := by zify [hr24]; ring
            _ = (2 * ((r ^ 2 + 1) / 2)) * (r ^ 4 - r ^ 2 + 1) := by rw [hhr]
            _ = 2 * (((r ^ 2 + 1) / 2) * (r ^ 4 - r ^ 2 + 1)) := by ring
        omega
      refine OMA.P_mo_134257_R1_H2_R1_H1.not_quad_partner_of_sq_add_one hro hr3 hp_quad ?_
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd := (Nat.dvd_of_mem_primeFactors hs).trans hdiv_r2
      have hsm_Y := hsp.mem_primeFactors hsd
        (OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hro.pow (n := 3))).2.pos.ne'
      have hsm_X : s ∈ (((p ^ 2) ^ 2 + 1) / 2).primeFactors := by
        have hc4' := hc4_eq
        rw [ha_eq2, he3] at hc4'
        rw [hc4']
        exact hsm_Y
      have ⟨hhX, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hpo.pow (n := 2))
      have hp4 : (p ^ 2) ^ 2 + 1 = p ^ 4 + 1 := by ring
      have hdvd_X : s ∣ (p ^ 2) ^ 2 + 1 :=
        (Nat.dvd_of_mem_primeFactors hsm_X).trans ⟨2, by rw [mul_comm, hhX]⟩
      rwa [hp4] at hdvd_X
    have hb_ne6 : b ≠ 6 := fun he6 => by
      have hd6 : orderOf (r : ZMod p) ∣ 6 := he6 ▸ hdp_dvd_b
      have hdp_le6 := Nat.le_of_dvd (by decide) hd6
      have h36 : orderOf (r : ZMod p) = 3 ∨ orderOf (r : ZMod p) = 6 := by
        have hne4 : orderOf (r : ZMod p) ≠ 4 := fun h4 => by rw [h4] at hd6; omega
        have hne5 : orderOf (r : ZMod p) ≠ 5 := fun h5 => by rw [h5] at hd6; omega
        omega
      have hp_quad := quad_p_of_ord36 h36
      have ⟨hhr4, hor4⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_four_spec hro
      have hr4_gt1 : 1 < (r ^ 4 + 1) / 2 := by
        have : 81 ≤ r ^ 4 := by
          calc 81 = 3 ^ 4 := by norm_num
            _ ≤ r ^ 4 := Nat.pow_le_pow_left hr3 4
        omega
      let s := ((r ^ 4 + 1) / 2).minFac
      have hsp : s.Prime := Nat.minFac_prime hr4_gt1.ne'
      have hsd_r4_half : s ∣ (r ^ 4 + 1) / 2 := Nat.minFac_dvd _
      have hso : Odd s := hsp.odd_of_ne_two
        (fun e => hor4.not_two_dvd_nat (by rw [e] at hsd_r4_half; exact hsd_r4_half))
      have hdiv_r4 : (r ^ 4 + 1) / 2 ∣ ((r ^ 6) ^ 2 + 1) / 2 := by
        refine ⟨r ^ 8 - r ^ 4 + 1, ?_⟩
        have ⟨hhY, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hro.pow (n := 6))
        have hr48 : r ^ 4 ≤ r ^ 8 := Nat.pow_le_pow_right hrp.pos (by decide)
        have h2 : 2 * (((r ^ 6) ^ 2 + 1) / 2) = 2 * (((r ^ 4 + 1) / 2) * (r ^ 8 - r ^ 4 + 1)) := by
          calc 2 * (((r ^ 6) ^ 2 + 1) / 2) = (r ^ 6) ^ 2 + 1 := hhY
            _ = (r ^ 4 + 1) * (r ^ 8 - r ^ 4 + 1) := by zify [hr48]; ring
            _ = (2 * ((r ^ 4 + 1) / 2)) * (r ^ 8 - r ^ 4 + 1) := by rw [hhr4]
            _ = 2 * (((r ^ 4 + 1) / 2) * (r ^ 8 - r ^ 4 + 1)) := by ring
        omega
      have hsm_Y := hsp.mem_primeFactors (hsd_r4_half.trans hdiv_r4)
        (OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hro.pow (n := 6))).2.pos.ne'
      have hsm_X : s ∈ (((p ^ 2) ^ 2 + 1) / 2).primeFactors := by
        have hc4' := hc4_eq
        rw [ha_eq2, he6] at hc4'
        rw [hc4']
        exact hsm_Y
      have ⟨hhX, _⟩ := OMA.P_mo_134257_R1_H2_R1_H1.half_spec (hpo.pow (n := 2))
      have hsd_r4 : (s : ℤ) ∣ (r : ℤ) ^ 4 + 1 := by
        exact_mod_cast (hsd_r4_half.trans ⟨2, by rw [mul_comm, hhr4]⟩)
      have hsd_p4 : (s : ℤ) ∣ (p : ℤ) ^ 4 + 1 := by
        have hp4 : (p ^ 2) ^ 2 + 1 = p ^ 4 + 1 := by ring
        have hdvd_X : s ∣ (p ^ 2) ^ 2 + 1 :=
          (Nat.dvd_of_mem_primeFactors hsm_X).trans ⟨2, by rw [mul_comm, hhX]⟩
        rw [hp4] at hdvd_X
        exact_mod_cast hdvd_X
      -- Exact Bezout resultant: Res_r(r^4 + 1, (r^2 ± r + 1)^4 + 1) = 8 = 2^3
      have hz_8 : (s : ℤ) ∣ ((8 : ℕ) : ℤ) := by
        obtain ⟨u, hu⟩ := hsd_r4
        obtain ⟨v, hv⟩ := hsd_p4
        rcases hp_quad with hplus | hminus
        · have hpz : (p : ℤ) = (r : ℤ) ^ 2 + r + 1 := by exact_mod_cast hplus
          rw [hpz] at hv
          refine ⟨(-10 * (r : ℤ) - 28 * (r : ℤ) ^ 2 - 40 * (r : ℤ) ^ 3 - 40 * (r : ℤ) ^ 4 -
              27 * (r : ℤ) ^ 5 - 12 * (r : ℤ) ^ 6 - 3 * (r : ℤ) ^ 7) * u +
            (4 - 3 * (r : ℤ) + 3 * (r : ℤ) ^ 3) * v, ?_⟩
          push_cast
          linear_combination (-10 * (r : ℤ) - 28 * (r : ℤ) ^ 2 - 40 * (r : ℤ) ^ 3 -
            40 * (r : ℤ) ^ 4 - 27 * (r : ℤ) ^ 5 - 12 * (r : ℤ) ^ 6 - 3 * (r : ℤ) ^ 7) * hu +
            (4 - 3 * (r : ℤ) + 3 * (r : ℤ) ^ 3) * hv
        · have hpz : (p : ℤ) = (r : ℤ) ^ 2 - r + 1 := by
            rw [hminus]; zify [show r ≤ r ^ 2 by nlinarith]
          rw [hpz] at hv
          refine ⟨(10 * (r : ℤ) - 28 * (r : ℤ) ^ 2 + 40 * (r : ℤ) ^ 3 - 40 * (r : ℤ) ^ 4 +
              27 * (r : ℤ) ^ 5 - 12 * (r : ℤ) ^ 6 + 3 * (r : ℤ) ^ 7) * u +
            (4 + 3 * (r : ℤ) - 3 * (r : ℤ) ^ 3) * v, ?_⟩
          push_cast
          linear_combination (10 * (r : ℤ) - 28 * (r : ℤ) ^ 2 + 40 * (r : ℤ) ^ 3 -
            40 * (r : ℤ) ^ 4 + 27 * (r : ℤ) ^ 5 - 12 * (r : ℤ) ^ 6 + 3 * (r : ℤ) ^ 7) * hu +
            (4 + 3 * (r : ℤ) - 3 * (r : ℤ) ^ 3) * hv
      have hd8 : s ∣ 2 ^ 3 := Int.natCast_dvd_natCast.mp hz_8
      have hd2 := hsp.dvd_of_dvd_pow hd8
      exact hso.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp hd2 ▸ dvd_rfl)
    exact ⟨hr_lt_p, hdp_ge3, by omega, hb_ne6⟩
  -- 14: Sharp proper-prime-power threshold 2209 ≤ p ^ a
  have hq2209 : 2209 ≤ p ^ a := by
    by_contra! hlt2209
    have hp_lt47 : p < 47 := by
      by_contra! hp47
      have : 2209 ≤ p ^ 2 := by nlinarith
      have : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hpp.pos ha2
      omega
    have hfin_p : ∀ v : Fin 47, Nat.Prime v.1 → Odd v.1 →
        v.1 = 3 ∨ v.1 = 5 ∨ v.1 = 7 ∨ v.1 = 11 ∨ v.1 = 13 ∨ v.1 = 17 ∨ v.1 = 19 ∨
          v.1 = 23 ∨ v.1 = 29 ∨ v.1 = 31 ∨ v.1 = 37 ∨ v.1 = 41 ∨ v.1 = 43 := by decide
    have hp_cases := hfin_p ⟨p, hp_lt47⟩ hpp hpo
    -- Helper: for p ≥ 17 and p ^ a < 2209, a = 2
    have ha_eq2_of_p17 (hp17 : 17 ≤ p) : a = 2 := by
      by_contra! ha_ne2
      have ha3 : 3 ≤ a := by omega
      have : 4913 ≤ p ^ a := by
        calc 4913 = 17 ^ 3 := by norm_num
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp17 3
          _ ≤ p ^ a := Nat.pow_le_pow_right hpp.pos ha3
      omega
    -- Helper: padicValNat 2 2 = 1, padicValNat 2 3 = 0, padicValNat 2 6 = 1
    have hv2_val {n k : ℕ} (hn : n ≠ 0) (hd1 : 2 ^ k ∣ n) (hd2 : ¬ 2 ^ (k + 1) ∣ n) :
        padicValNat 2 n = k := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hle1 := (padicValNat_dvd_iff_le hn).mp hd1
      have hle2 : ¬ k + 1 ≤ padicValNat 2 n := fun h =>
        hd2 ((padicValNat_dvd_iff_le hn).mpr h)
      omega
    have hv2_two : padicValNat 2 2 = 1 := hv2_val (by decide) (by decide) (by decide)
    have hv2_three : padicValNat 2 3 = 0 := hv2_val (by decide) (by decide) (by decide)
    have hv2_six : padicValNat 2 6 = 1 := hv2_val (by decide) (by decide) (by decide)
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- p = 3: 25 ≤ 3^a < 2209 and (3^a) % 8 ∈ {1, 7} -> a ∈ {4, 6}
      have ha_lt7 : a < 7 := by
        by_contra! ha7
        have : 2187 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) ha7
        have ha_eq7 : a = 7 := by
          by_contra! ha_ne7
          have : 6561 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) (show 8 ≤ a by omega)
          omega
        subst ha_eq7; norm_num at hX8
      have ha_46 : a = 4 ∨ a = 6 := by
        have : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · norm_num at hq25
        · norm_num at hX8
        · exact Or.inl rfl
        · norm_num at hX8
        · exact Or.inr rfl
      rcases ha_46 with rfl | rfl
      · -- (3, 4): 80 = 2^4 * 5 -> r = 5 -> mutual ±3 mod 8
        have hd5 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 4) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 4 * 5)
        have hr5 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5
        subst hr5; exact hmut8 ⟨Or.inl rfl, Or.inr rfl⟩
      · -- (3, 6): 728 = 2^3 * (7 * 13) -> r ∈ {7, 13}
        have hd91 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (7 * 13))
        rcases hrp.dvd_mul.mp hd91 with hd7 | hd13
        · have hr7 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd7
          subst hr7
          have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
            (v := 3) (by decide) hv2_p
          have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
            (v := 4) (by decide) hv2_r
          rw [hv2_six] at h1 h2; omega
        · have hr13 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd13
          subst hr13; exact hmut8 ⟨Or.inl rfl, Or.inr rfl⟩
    · -- p = 5: 5^a < 2209 and (5^a) % 8 ∈ {1, 7} -> a ∈ {2, 4}
      have ha_lt5 : a < 5 := by
        by_contra! ha5
        have : 3125 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide : 0 < 5) ha5; omega
      have ha_24 : a = 2 ∨ a = 4 := by
        have : a = 2 ∨ a = 3 ∨ a = 4 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · norm_num at hX8
        · exact Or.inr rfl
      rcases ha_24 with rfl | rfl
      · have hd3 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * 3)
        have hr3' := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
        subst hr3'; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
      · have hd39 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 4) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 4 * (3 * 13))
        rcases hrp.dvd_mul.mp hd39 with hd3 | hd13
        · have hr3' := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
          subst hr3'; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
        · have hr13 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd13
          subst hr13; exact hmut8 ⟨Or.inr rfl, Or.inr rfl⟩
    · -- p = 7: 7^a < 2209 -> a ∈ {2, 3}
      have ha_lt4 : a < 4 := by
        by_contra! ha4
        have : 2401 ≤ 7 ^ a := Nat.pow_le_pow_right (by decide : 0 < 7) ha4; omega
      have ha_23 : a = 2 ∨ a = 3 := by omega
      rcases ha_23 with rfl | rfl
      · have hd3 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 4) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 4 * 3)
        have hr3' := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
        subst hr3'
        have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
          (v := 4) (by decide) hv2_p
        have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
          (v := 3) (by decide) hv2_r
        rw [hv2_two] at h1 h2; omega
      · have hd171 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
          (e := 1) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 1 * (3 ^ 2 * 19))
        have hr_3_19 : r = 3 ∨ r = 19 := by
          rcases hrp.dvd_mul.mp hd171 with hd9 | hd19
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp
              (hrp.dvd_of_dvd_pow hd9))
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd19)
        have hr8_3 : r % 8 = 3 := by rcases hr_3_19 with rfl | rfl <;> rfl
        have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
          (v := 4) (by decide) hv2_p
        have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
          (v := 3) (OMA.P_mo_134257_R1_H2_R1_H1.not_sixteen_dvd_sq_sub_one_of_mod_eight
            (Or.inl hr8_3)) hv2_r
        rw [hv2_three] at h1 h2; omega
    · -- p = 11: 11^a < 2209 and (11^a) % 8 ∈ {1, 7} -> a = 2
      have ha_lt4 : a < 4 := by
        by_contra! ha4
        have : 14641 ≤ 11 ^ a := Nat.pow_le_pow_right (by decide : 0 < 11) ha4; omega
      have ha_is2 : a = 2 := by
        have : a = 2 ∨ a = 3 := by omega
        rcases this with rfl | rfl
        · rfl
        · norm_num at hX8
      subst ha_is2
      have hd15 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 * 5))
      rcases hrp.dvd_mul.mp hd15 with hd3 | hd5
      · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
        subst this; exact hmut8 ⟨Or.inl rfl, Or.inl rfl⟩
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5
        subst this; exact hmut8 ⟨Or.inl rfl, Or.inr rfl⟩
    · -- p = 13: 13^a < 2209 and (13^a) % 8 ∈ {1, 7} -> a = 2
      have ha_lt4 : a < 4 := by
        by_contra! ha4
        have : 28561 ≤ 13 ^ a := Nat.pow_le_pow_right (by decide : 0 < 13) ha4; omega
      have ha_is2 : a = 2 := by
        have : a = 2 ∨ a = 3 := by omega
        rcases this with rfl | rfl
        · rfl
        · norm_num at hX8
      subst ha_is2
      have hd21 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 * 7))
      rcases hrp.dvd_mul.mp hd21 with hd3 | hd7
      · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
        subst this; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd7
        subst this
        have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
          (v := 3) (by decide) hv2_p
        have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
          (v := 4) (by decide) hv2_r
        rw [hv2_two] at h1 h2; omega
    · -- p = 17: a = 2, 288 = 2^5 * 3^2 -> r = 3, ord_17(3) = 16 | b -> v_2(b) ≥ 4 > 2
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd9 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 5) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 5 * 3 ^ 2)
      have hr3' := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow hd9)
      subst hr3'
      have h16_b : 2 ^ 4 ∣ b := OMA.P_mo_134257_R1_H2_R1_H1.dvd_exp_of_period
        (M := 16) (by decide) (by decide) hp_dvd (by decide) (by decide) (by decide) (by decide)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hkb4 := (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp h16_b
      have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
        (v := 5) (by decide) hv2_p
      rw [hv2_two] at h1; omega
    · -- p = 19: a = 2, 360 = 2^3 * (3^2 * 5) -> r ∈ {3, 5} -> mutual ±3 mod 8
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd45 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 ^ 2 * 5))
      rcases hrp.dvd_mul.mp hd45 with hd9 | hd5
      · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow hd9)
        subst this; exact hmut8 ⟨Or.inl rfl, Or.inl rfl⟩
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5
        subst this; exact hmut8 ⟨Or.inl rfl, Or.inr rfl⟩
    · -- p = 23: a = 2, 528 = 2^4 * (3 * 11) -> r ∈ {3, 11}, r % 8 = 3
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd33 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 4) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 4 * (3 * 11))
      have hr8_3 : r % 8 = 3 := by
        rcases hrp.dvd_mul.mp hd33 with hd3 | hd11
        · rw [(Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3]
        · rw [(Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd11]
      have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
        (v := 4) (by decide) hv2_p
      have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
        (v := 3) (OMA.P_mo_134257_R1_H2_R1_H1.not_sixteen_dvd_sq_sub_one_of_mod_eight
          (Or.inl hr8_3)) hv2_r
      rw [hv2_two] at h1 h2; omega
    · -- p = 29: a = 2, 840 = 2^3 * (3 * 5 * 7) -> r ∈ {3, 5, 7}
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd105 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 * 5 * 7))
      rcases hrp.dvd_mul.mp hd105 with hd15 | hd7
      · rcases hrp.dvd_mul.mp hd15 with hd3 | hd5
        · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
          subst this; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
        · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5
          subst this; exact hmut8 ⟨Or.inr rfl, Or.inr rfl⟩
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd7
        subst this
        have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
          (v := 3) (by decide) hv2_p
        have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
          (v := 4) (by decide) hv2_r
        rw [hv2_two] at h1 h2; omega
    · -- p = 31: a = 2, 960 = 2^6 * (3 * 5) -> r ∈ {3, 5} -> 3 | b -> 9 | 31^4 - 1 (false)
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd15 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 6) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 6 * (3 * 5))
      have h3_b : 3 ^ 1 ∣ b := by
        rcases hrp.dvd_mul.mp hd15 with hd3 | hd5
        · have hr_is3 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
          subst hr_is3
          exact OMA.P_mo_134257_R1_H2_R1_H1.dvd_exp_of_period
            (M := 30) (by decide) (by decide) hp_dvd (by decide) (by decide)
            (by decide) (by decide)
        · have hr_is5 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5
          subst hr_is5
          exact OMA.P_mo_134257_R1_H2_R1_H1.dvd_exp_of_period
            (M := 3) (by decide) (by decide) hp_dvd (by decide) (by decide)
            (by decide) (by decide)
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hv3_ge1 := (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp h3_b
      have h9_dvd : 9 ∣ (31 ^ 2) ^ 2 - 1 :=
        (Nat.pow_dvd_pow 3 (show 2 ≤ padicValNat 3 b + 1 by omega)).trans (hv3_p (by decide))
      exact absurd h9_dvd (by decide)
    · -- p = 37: a = 2, 1368 = 2^3 * (3^2 * 19) -> r ∈ {3, 19} -> mutual ±3 mod 8
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd171 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 ^ 2 * 19))
      rcases hrp.dvd_mul.mp hd171 with hd9 | hd19
      · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow hd9)
        subst this; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd19
        subst this; exact hmut8 ⟨Or.inr rfl, Or.inl rfl⟩
    · -- p = 41: a = 2, 1680 = 2^4 * (3 * 5 * 7) -> r ∈ {3, 5, 7}
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
        (v := 4) (by decide) hv2_p
      rw [hv2_two] at h1
      have hd105 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 4) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 4 * (3 * 5 * 7))
      rcases hrp.dvd_mul.mp hd105 with hd15 | hd7
      · have hr35 : r % 8 = 3 ∨ r % 8 = 5 := by
          rcases hrp.dvd_mul.mp hd15 with hd3 | hd5
          · left; rw [(Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3]
          · right; rw [(Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd5]
        have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
          (v := 3) (OMA.P_mo_134257_R1_H2_R1_H1.not_sixteen_dvd_sq_sub_one_of_mod_eight hr35)
          hv2_r
        rw [hv2_two] at h2; omega
      · have hr7 := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd7
        subst hr7
        have h8_b : 2 ^ 3 ∣ b := OMA.P_mo_134257_R1_H2_R1_H1.dvd_exp_of_period
          (M := 40) (by decide) (by decide) hp_dvd (by decide) (by decide)
          (by decide) (by decide)
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hkb3 := (padicValNat_dvd_iff_le (by omega : b ≠ 0)).mp h8_b
        omega
    · -- p = 43: a = 2, 1848 = 2^3 * (3 * 7 * 11) -> r ∈ {3, 7, 11}
      have ha_is2 := ha_eq2_of_p17 (by decide); subst ha_is2
      have hd231 := OMA.P_mo_134257_R1_H2_R1_H1.odd_prime_dvd_of_dvd_two_pow_mul
        (e := 3) hrp hro (by simpa using hr_dvd : r ∣ 2 ^ 3 * (3 * 7 * 11))
      rcases hrp.dvd_mul.mp hd231 with hd21 | hd11
      · rcases hrp.dvd_mul.mp hd21 with hd3 | hd7
        · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
          subst this; exact hmut8 ⟨Or.inl rfl, Or.inl rfl⟩
        · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd7
          subst this
          have h1 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hpo (by decide)
            (v := 3) (by decide) hv2_p
          have h2 := OMA.P_mo_134257_R1_H2_R1_H1.v2_le_of_not_dvd hro (by omega)
            (v := 4) (by decide) hv2_r
          rw [hv2_two] at h1 h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hrp (by decide)).mp hd11
        subst this; exact hmut8 ⟨Or.inl rfl, Or.inl rfl⟩
  exact ⟨hv2_p, hv2_r, hmut8, hmod24_r, hmod24_p, hv3_p, hv3_r, hv5_p, hv5_r, hv7_p, hv7_r,
    ha2_excl, hb2_excl, hq2209⟩
