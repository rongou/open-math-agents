import OMAReductions.R_mo_134257_R1_H1_R1

/-!
# Proof of Step `mo-134257.R1.H1.R1.H1`

Proves `OMA.R_mo_134257_R1_H1_R1.H1` unconditionally:
1. Exact `{2, 3, 5, 7}`-adic valuation locks `2 ^ (v_2(b) + 3) ∣ q ^ 2 - 1`,
   `3 ^ (v_3(b) + 1) ∣ q ^ 2 - 1`, `5 ^ (v_5(b) + 1) ∣ q ^ 4 - 1`, and
   `7 ^ (v_7(b) + 1) ∣ q ^ 6 - 1` (including the `q ≡ 1 (mod 7)` Taylor valuation lift).
2. Multiplicative order bounds and exclusions for `d = orderOf (r : ZMod q)`:
   `d ∣ gcd(b, q - 1)`, `3 ≤ d`, `d ≠ 4`, `d ≠ 6`, and
   `d = 3 → q = r ^ 2 + r + 1 ∧ Odd b ∧ r % 8 = 7 ∧ r % 9 = 8`.
3. Unconditional elimination of small exponents `b ∈ {2, 3, 4, 6}` (`5 ≤ b ∧ b ≠ 6`),
   eliminating `b = 3` via the resultant identity `Res((r + 1)^2 + 1, r^6 + 1) = 65 = 5 * 13`
   and `{5, 13}`-smooth parity forcing `(r + 1)^2 + 1` to be a square.
4. Cyclotomic quadratic reciprocity congruence locks across `m ∈ {3, 5, 6, 10}`.
-/

namespace OMA.P_mo_134257_R1_H1_R1_H1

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

private lemma jacobiSym_eq_one_of_primeFactors (m : ℕ) :
    ∀ N : ℕ, 0 < N → (∀ s ∈ N.primeFactors, jacobiSym (s : ℤ) m = 1) →
      jacobiSym (N : ℤ) m = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNp hall
    by_cases h1 : N = 1
    · subst h1
      simp
    · let s := N.minFac
      have hsp := Nat.minFac_prime h1
      have hsd := Nat.minFac_dvd N
      have hmul := Nat.mul_div_cancel' hsd
      have hsm := hsp.mem_primeFactors hsd hNp.ne'
      have hkp : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hNp hsd) hsp.pos
      have hlt : N / s < N := Nat.div_lt_self hNp hsp.one_lt
      have hkall : ∀ t ∈ (N / s).primeFactors, jacobiSym (t : ℤ) m = 1 := fun t ht =>
        hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hmul]⟩) hNp.ne')
      rw [← hmul, Nat.cast_mul, jacobiSym.mul_left, hall s hsm, ih (N / s) hlt hkp hkall,
        mul_one]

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
    have hnp : ¬ p ∣ N := fun h =>
      hp.not_dvd_one (hg1 ▸ Nat.dvd_gcd h dvd_rfl)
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

private lemma half_four_spec {x : ℕ} (hx : Odd x) :
    2 * ((x ^ 4 + 1) / 2) = x ^ 4 + 1 ∧ Odd ((x ^ 4 + 1) / 2) := by
  obtain ⟨k, hk⟩ := hx.pow (n := 2)
  have hp : x ^ 4 + 1 = (x ^ 2) ^ 2 + 1 := by ring
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
  rw [hp, hk]
  simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨trivial, ⟨_, rfl⟩⟩

private lemma two_adic_lock {q r b : ℕ} (hqo : Odd q) (hro : Odd r) (_hb2 : 2 ≤ b)
    (hc8_eq : ((q ^ 4 + 1) / 2).primeFactors = (((r ^ b) ^ 4 + 1) / 2).primeFactors) :
    2 ^ (padicValNat 2 b + 3) ∣ q ^ 2 - 1 := by
  let k := padicValNat 2 b
  have hk_dvd : 2 ^ k ∣ b := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hk_dvd
  have ⟨hhq8, hoq8⟩ := half_four_spec hqo
  have ⟨hhr8, hor8⟩ := half_four_spec (hro.pow (n := b))
  have hs_mod : ∀ s ∈ ((q ^ 4 + 1) / 2).primeFactors, s % 2 ^ (k + 3) = 1 := by
    intro s hs
    rw [hc8_eq] at hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have hsd_half := Nat.dvd_of_mem_primeFactors hs
    have : Fact s.Prime := ⟨hsp⟩
    have hso : Odd s := hsp.odd_of_ne_two
      (fun e => hor8.not_two_dvd_nat (by rw [e] at hsd_half; exact hsd_half))
    have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
    have : Fact (2 < s) := ⟨lt_of_le_of_ne hsp.two_le (Ne.symm hne2)⟩
    have hdvd4 : s ∣ (r ^ u) ^ (2 ^ (k + 2)) + 1 := by
      have hp : (r ^ b) ^ 4 + 1 = (r ^ u) ^ (2 ^ (k + 2)) + 1 := by
        rw [hu]
        have : 2 ^ k * u * 4 = u * 2 ^ (k + 2) := by ring
        simp only [← pow_mul, this]
      exact hp ▸ (Nat.dvd_of_mem_primeFactors hs).trans ⟨2, by rw [mul_comm, hhr8]⟩
    have hz : ((r : ZMod s) ^ u) ^ (2 ^ (k + 2)) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      have h0 : (((r ^ u) ^ (2 ^ (k + 2)) + 1 : ℕ) : ZMod s) = 0 :=
        (ZMod.natCast_eq_zero_iff _ s).mpr hdvd4
      push_cast at h0
      exact h0
    have hfull : ((r : ZMod s) ^ u) ^ (2 ^ (k + 3)) = 1 := by
      have hp : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := by ring
      rw [hp, pow_mul, hz]
      norm_num
    exact prime_mod_pow_of_order_tower Nat.prime_two hsp hfull (hz ▸ ZMod.neg_one_ne_one)
  have hgt1 : 1 < 2 ^ (k + 3) := one_lt_pow₀ (by decide) (by omega)
  have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ hoq8.pos hs_mod
  have hdvd_sub : 2 ^ (k + 3) ∣ (q ^ 4 + 1) / 2 - 1 := by
    have hpos := hoq8.pos
    exact ⟨((q ^ 4 + 1) / 2) / 2 ^ (k + 3), by
      have := Nat.mod_add_div ((q ^ 4 + 1) / 2) (2 ^ (k + 3))
      omega⟩
  obtain ⟨hhq4, hoq4⟩ : 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
    obtain ⟨t, rfl⟩ := hqo
    have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
    simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨trivial, ⟨_, rfl⟩⟩
  have hfac : (q ^ 4 + 1) / 2 - 1 = (q ^ 2 - 1) * ((q ^ 2 + 1) / 2) := by
    have hq2_ge1 : 1 ≤ q ^ 2 := hqo.pow.pos
    have hsub : (q ^ 2 - 1) * (q ^ 2 + 1) + 2 = q ^ 4 + 1 := by
      zify [hq2_ge1]; ring
    have h2mul : 2 * ((q ^ 4 + 1) / 2) = 2 * ((q ^ 2 - 1) * ((q ^ 2 + 1) / 2)) + 2 := by
      calc 2 * ((q ^ 4 + 1) / 2) = q ^ 4 + 1 := hhq8
        _ = (q ^ 2 - 1) * (q ^ 2 + 1) + 2 := hsub.symm
        _ = (q ^ 2 - 1) * (2 * ((q ^ 2 + 1) / 2)) + 2 := by rw [hhq4]
        _ = 2 * ((q ^ 2 - 1) * ((q ^ 2 + 1) / 2)) + 2 := by ring
    omega
  rw [hfac] at hdvd_sub
  have hcop : Nat.Coprime (2 ^ (k + 3)) ((q ^ 2 + 1) / 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hoq4.not_two_dvd_nat).pow_left (k + 3)
  exact hcop.dvd_of_dvd_mul_right hdvd_sub

private lemma three_adic_lock {q r b : ℕ} (hqp : q.Prime) (hq23 : 23 ≤ q) (hro : Odd r)
    (hc3_eq : ((q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 + r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 + r ^ b + 1) 3).primeFactors)
    (hc6_eq : ((q ^ 2 - q + 1) / Nat.gcd (q ^ 2 - q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors) :
    3 ^ (padicValNat 3 b + 1) ∣ q ^ 2 - 1 := by
  have hq3_ne0 : q % 3 ≠ 0 := fun h0 => by
    have := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp this
    omega
  set k := padicValNat 3 b
  by_cases hk0 : k = 0
  · rw [hk0]
    simp only [zero_add, pow_one]
    have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq_mod with h1 | h2
    · exact dvd_trans (b := q - 1) ⟨q / 3, by omega⟩
        ⟨q + 1, by zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring⟩
    · exact dvd_trans (b := q + 1) ⟨q / 3 + 1, by omega⟩
        ⟨q - 1, by zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨u, hu⟩ : 3 ^ k ∣ b := pow_padicValNat_dvd
    set Y := r ^ b with hY_def
    have hYo : Odd Y := hro.pow (n := b)
    have hY_eq : Y = (r ^ u) ^ (3 ^ k) := by rw [hY_def, hu, mul_comm, pow_mul]
    have hgt1 : 1 < 3 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
    have hcop_q : Nat.Coprime (3 ^ (k + 1)) q :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr
        (fun hd => hq3_ne0 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
    have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq_mod with hq1 | hq2
    · -- Use index 6: C6(q) = q^2 - q + 1
      have hc6_gcd : Nat.gcd (q ^ 2 - q + 1) 3 = 1 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (q ^ 2 - q + 1) 3) with h | h
        · exact h
        · exfalso
          have hd3 : 3 ∣ q ^ 2 - q + 1 := h ▸ Nat.gcd_dvd_left _ 3
          obtain ⟨t, ht⟩ : ∃ t, q = 3 * t + 1 := ⟨q / 3, by omega⟩
          have : (q ^ 2 - q + 1) % 3 = 1 := by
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
      have hNY_pos : 0 < Y ^ 2 - Y + 1 := by omega
      have hs_mod : ∀ s ∈ (q ^ 2 - q + 1).primeFactors, s % 3 ^ (k + 1) = 1 := by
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
          rw [hYn1] at hY0
          norm_num at hY0
          exact hsne3 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).mp
            ((ZMod.natCast_eq_zero_iff 3 s).mp hY0))
        exact prime_mod_pow_of_order_tower Nat.prime_three hsp hfull hshort
      have hNq_pos : 0 < q ^ 2 - q + 1 := by omega
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ hNq_pos hs_mod
      have hdvd_sub : 3 ^ (k + 1) ∣ q * (q - 1) := by
        have hsub : q ^ 2 - q + 1 - 1 = q * (q - 1) := by
          rw [Nat.add_sub_cancel]
          zify [show q ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
          ring
        rw [← hsub]
        exact ⟨(q ^ 2 - q + 1) / 3 ^ (k + 1), by
          have := Nat.mod_add_div (q ^ 2 - q + 1) (3 ^ (k + 1)); omega⟩
      exact (hcop_q.dvd_of_dvd_mul_left hdvd_sub).trans
        ⟨q + 1, by zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring⟩
    · -- Use index 3: C3(q) = q^2 + q + 1
      have hc3_gcd : Nat.gcd (q ^ 2 + q + 1) 3 = 1 := by
        rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right (q ^ 2 + q + 1) 3) with h | h
        · exact h
        · exfalso
          have hd3 : 3 ∣ q ^ 2 + q + 1 := h ▸ Nat.gcd_dvd_left _ 3
          obtain ⟨t, ht⟩ : ∃ t, q = 3 * t + 2 := ⟨q / 3, by omega⟩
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
      have hs_mod : ∀ s ∈ (q ^ 2 + q + 1).primeFactors, s % 3 ^ (k + 1) = 1 := by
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
          rw [hY1] at hY0
          norm_num at hY0
          exact hsne3 ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_three).mp
            ((ZMod.natCast_eq_zero_iff 3 s).mp hY0))
        exact prime_mod_pow_of_order_tower Nat.prime_three hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (by positivity) hs_mod
      have hdvd_sub : 3 ^ (k + 1) ∣ q * (q + 1) := by
        have hsub : q ^ 2 + q + 1 - 1 = q * (q + 1) := by ring_nf; omega
        rw [← hsub]
        exact ⟨(q ^ 2 + q + 1) / 3 ^ (k + 1), by
          have := Nat.mod_add_div (q ^ 2 + q + 1) (3 ^ (k + 1)); omega⟩
      exact (hcop_q.dvd_of_dvd_mul_left hdvd_sub).trans
        ⟨q - 1, by zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring⟩

private lemma five_adic_lock {q r b : ℕ} (hqp : q.Prime) (hq23 : 23 ≤ q) (hro : Odd r)
    (hc5_eq : ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
        Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) 5).primeFactors)
    (hc10_eq : ((q ^ 4 - q ^ 3 + q ^ 2 - q + 1) /
        Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) 5).primeFactors) :
    5 ^ (padicValNat 5 b + 1) ∣ q ^ 4 - 1 := by
  have hp5 : Nat.Prime 5 := by decide
  have hq5_ne0 : q % 5 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hp5 hqp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  set k := padicValNat 5 b
  by_cases hk0 : k = 0
  · rw [hk0]
    simp only [zero_add, pow_one]
    have hfin : ∀ v : Fin 5, v.1 ≠ 0 → (v.1 ^ 4 + 4) % 5 = 0 := by decide
    have hm : q ≡ q % 5 [MOD 5] := (Nat.mod_modEq q 5).symm
    have heq : (q ^ 4 + 4) % 5 = ((q % 5) ^ 4 + 4) % 5 := (hm.pow 4).add rfl
    have h0 := hfin ⟨q % 5, Nat.mod_lt q (by decide)⟩ hq5_ne0
    have hd : 5 ∣ q ^ 4 + 4 := Nat.dvd_of_mod_eq_zero (heq.trans h0)
    obtain ⟨t, ht⟩ := hd
    have hq4 : 5 ≤ q ^ 4 := by
      have : q ≤ q ^ 4 := le_self_pow (by omega) (by decide)
      omega
    exact ⟨t - 1, by omega⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨u, hu⟩ : 5 ^ k ∣ b := pow_padicValNat_dvd
    set Y := r ^ b with hY_def
    have hYo : Odd Y := hro.pow (n := b)
    have hY_eq : Y = (r ^ u) ^ (5 ^ k) := by rw [hY_def, hu, mul_comm, pow_mul]
    have hgt1 : 1 < 5 ^ (k + 1) := one_lt_pow₀ (by decide) (by omega)
    have hcop_q : Nat.Coprime (5 ^ (k + 1)) q :=
      (hp5.coprime_iff_not_dvd.mpr (fun hd => hq5_ne0 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
    by_cases hq1 : q % 5 = 1
    · -- Use index 10
      have hcast10 (x : ℕ) (hx : 1 ≤ x) : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ℤ) =
          (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 := by
        have h34 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
        have h12 : x ≤ x ^ 2 := by nlinarith
        have hsub : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by omega
        zify [h34, hsub]
      have hc10_gcd : Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5 = 1 := by
        rcases (Nat.dvd_prime hp5).mp (Nat.gcd_dvd_right _ 5) with h | h
        · exact h
        · exfalso
          have hd5_nat : 5 ∣ q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := h ▸ Nat.gcd_dvd_left _ 5
          have hd5 : (5 : ℤ) ∣ (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - q + 1 :=
            hcast10 q (by omega) ▸ Int.natCast_dvd_natCast.mpr hd5_nat
          have hm : (q : ℤ) ≡ 1 [ZMOD 5] := by
            rw [Int.modEq_iff_dvd]; refine ⟨-(q / 5 : ℕ), ?_⟩
            have := Nat.mod_add_div q 5; omega
          have hmeq : (q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - q + 1 ≡
              1 ^ 4 - 1 ^ 3 + 1 ^ 2 - 1 + 1 [ZMOD 5] :=
            ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
          have heq : ((q : ℤ) ^ 4 - (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - q + 1) % 5 = 1 := hmeq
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
        rw [hexp] at hzdvd
        omega
      have hpos10 (x : ℕ) (hx : 1 ≤ x) : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
        have : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
        have : x ≤ x ^ 2 := by nlinarith
        omega
      have hs_mod : ∀ s ∈ (q ^ 4 - q ^ 3 + q ^ 2 - q + 1).primeFactors,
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
          rw [hYn1] at hY0
          norm_num at hY0
          exact hsne5 ((Nat.prime_dvd_prime_iff_eq hsp hp5).mp
            ((ZMod.natCast_eq_zero_iff 5 s).mp hY0))
        exact prime_mod_pow_of_order_tower hp5 hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (hpos10 q (by omega)) hs_mod
      have hdvd_sub : 5 ^ (k + 1) ∣ q ^ 4 - q ^ 3 + q ^ 2 - q := by
        exact ⟨(q ^ 4 - q ^ 3 + q ^ 2 - q + 1) / 5 ^ (k + 1), by
          have := Nat.mod_add_div (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) (5 ^ (k + 1)); omega⟩
      have hdvd_mul : 5 ^ (k + 1) ∣ q * (q ^ 4 - 1) := by
        refine hdvd_sub.trans ⟨q + 1, ?_⟩
        have h34 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have h12 : q ≤ q ^ 2 := by nlinarith
        have hsub : q ≤ q ^ 4 - q ^ 3 + q ^ 2 := by omega
        have hq41 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
        zify [h34, hsub, hq41]
        ring
      exact hcop_q.dvd_of_dvd_mul_left hdvd_mul
    · -- Use index 5
      have hc5_gcd : Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5 = 1 := by
        rcases (Nat.dvd_prime hp5).mp (Nat.gcd_dvd_right _ 5) with h | h
        · exact h
        · exfalso
          have hd5 : 5 ∣ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := h ▸ Nat.gcd_dvd_left _ 5
          have hfin : ∀ v : Fin 5, v.1 ≠ 1 → (v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 5 ≠ 0 := by
            decide
          have hm : q ≡ q % 5 [MOD 5] := (Nat.mod_modEq q 5).symm
          have heq := ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
          exact hfin ⟨q % 5, Nat.mod_lt q (by decide)⟩ hq1 (heq ▸ Nat.mod_eq_zero_of_dvd hd5)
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
      have hs_mod : ∀ s ∈ (q ^ 4 + q ^ 3 + q ^ 2 + q + 1).primeFactors,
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
          rw [hY1] at hY0
          norm_num at hY0
          exact hsne5 ((Nat.prime_dvd_prime_iff_eq hsp hp5).mp
            ((ZMod.natCast_eq_zero_iff 5 s).mp hY0))
        exact prime_mod_pow_of_order_tower hp5 hsp hfull hshort
      have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ (by positivity) hs_mod
      have hdvd_sub : 5 ^ (k + 1) ∣ q ^ 4 + q ^ 3 + q ^ 2 + q := by
        exact ⟨(q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / 5 ^ (k + 1), by
          have := Nat.mod_add_div (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) (5 ^ (k + 1)); omega⟩
      have hdvd_mul : 5 ^ (k + 1) ∣ q * (q ^ 4 - 1) := by
        refine hdvd_sub.trans ⟨q - 1, ?_⟩
        zify [show 1 ≤ q by omega, Nat.one_le_pow 4 q (by omega)]
        ring
      exact hcop_q.dvd_of_dvd_mul_left hdvd_mul

private lemma seven_adic_lock {q r b : ℕ} (hqp : q.Prime) (hq23 : 23 ≤ q) (hro : Odd r)
    (hc7_eq : ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
        Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 +
          (r ^ b) ^ 2 + r ^ b + 1) 7).primeFactors) :
    7 ^ (padicValNat 7 b + 1) ∣ q ^ 6 - 1 := by
  have hp7 : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨hp7⟩
  have hq7_ne0 : q % 7 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq hp7 hqp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  set k := padicValNat 7 b
  by_cases hk0 : k = 0
  · rw [hk0]
    simp only [zero_add, pow_one]
    have hfin : ∀ v : Fin 7, v.1 ≠ 0 → (v.1 ^ 6 + 6) % 7 = 0 := by decide
    have hm : q ≡ q % 7 [MOD 7] := (Nat.mod_modEq q 7).symm
    have heq : (q ^ 6 + 6) % 7 = ((q % 7) ^ 6 + 6) % 7 := (hm.pow 6).add rfl
    have hd : 7 ∣ q ^ 6 + 6 :=
      Nat.dvd_of_mod_eq_zero (heq.trans (hfin ⟨q % 7, Nat.mod_lt q (by decide)⟩ hq7_ne0))
    obtain ⟨t, ht⟩ := hd
    have hq6 : 7 ≤ q ^ 6 := by
      have : q ≤ q ^ 6 := le_self_pow (by omega) (by decide)
      omega
    exact ⟨t - 1, by omega⟩
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨u, hu⟩ : 7 ^ k ∣ b := pow_padicValNat_dvd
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
            7 := by
        rw [hc]; ring
      omega
    let c7q := (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
      Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7
    have hc7q_pos : 0 < c7q :=
      Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left _ 7))
        (Nat.gcd_pos_of_pos_right _ (by decide))
    have hs_mod : ∀ s ∈ c7q.primeFactors, s % 7 ^ (k + 1) = 1 := by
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
        rw [hY1] at hY0
        norm_num at hY0
        exact hsne7 ((Nat.prime_dvd_prime_iff_eq hsp hp7).mp
          ((ZMod.natCast_eq_zero_iff 7 s).mp hY0))
      exact prime_mod_pow_of_order_tower hp7 hsp hfull hshort
    have hmod1 := mod_eq_one_of_primeFactors_mod_eq_one hgt1 _ hc7q_pos hs_mod
    have hdvd_c7 : 7 ^ (k + 1) ∣ c7q - 1 :=
      ⟨c7q / 7 ^ (k + 1), by have := Nat.mod_add_div c7q (7 ^ (k + 1)); omega⟩
    by_cases hq1 : q % 7 = 1
    · -- Taylor valuation lift at q ≡ 1 (mod 7)
      have hd7_phi : 7 ∣ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        have hm : q ≡ 1 [MOD 7] := by
          rw [show 1 = q % 7 by omega]
          exact (Nat.mod_modEq q 7).symm
        have hmeq : q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≡
            1 ^ 6 + 1 ^ 5 + 1 ^ 4 + 1 ^ 3 + 1 ^ 2 + 1 + 1 [MOD 7] :=
          ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
            (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
        exact Nat.dvd_of_mod_eq_zero hmeq
      have hgcd7 : Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7 = 7 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ 7) (Nat.dvd_gcd hd7_phi dvd_rfl)
      have h7mul : 7 * c7q = q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        dsimp [c7q]; rw [hgcd7]; exact Nat.mul_div_cancel' hd7_phi
      let u0 := padicValNat 7 (q - 1)
      have h7_qm1 : 7 ∣ q - 1 := ⟨q / 7, by omega⟩
      have hu0_ge1 : 1 ≤ u0 := by
        have := (padicValNat_dvd_iff 1 (q - 1)).mp (by simpa using h7_qm1)
        rcases this with h0 | hle
        · omega
        · exact hle
      obtain ⟨c, hc⟩ : 7 ^ u0 ∣ q - 1 := pow_padicValNat_dvd
      have hnot_u0_succ : ¬ 7 ^ (u0 + 1) ∣ q - 1 := by
        rw [padicValNat_dvd_iff (u0 + 1) (q - 1)]
        change ¬ (q - 1 = 0 ∨ u0 + 1 ≤ u0)
        omega
      have hc_not7 : ¬ 7 ∣ c := fun ⟨w, hw⟩ =>
        hnot_u0_succ ⟨w, by rw [hc, hw]; ring⟩
      have hle_u0 : k + 1 ≤ u0 := by
        by_contra! hlt_u0
        have hd_u0 : 7 ^ (u0 + 1) ∣ c7q - 1 :=
          (Nat.pow_dvd_pow 7 (show u0 + 1 ≤ k + 1 by omega)).trans hdvd_c7
        have hd_u2 : 7 ^ (u0 + 2) ∣ 7 * (c7q - 1) := by
          obtain ⟨m, hm⟩ := hd_u0
          exact ⟨m, by rw [hm]; ring⟩
        let t := 7 ^ u0 * c
        have hqt : q = t + 1 := by omega
        have hexp : 7 * (c7q - 1) =
            21 * t + 7 * t ^ 2 * (5 + 5 * t + 3 * t ^ 2 + t ^ 3) + t ^ 6 := by
          have : 7 * (c7q - 1) + 7 = 7 * c7q := by omega
          zify [hc7q_pos]
          have h7z : (7 : ℤ) * c7q = (q : ℤ) ^ 6 + (q : ℤ) ^ 5 + (q : ℤ) ^ 4 +
              (q : ℤ) ^ 3 + (q : ℤ) ^ 2 + q + 1 := by exact_mod_cast h7mul
          have hqtz : (q : ℤ) = t + 1 := by exact_mod_cast hqt
          rw [hqtz] at h7z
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
        ⟨q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1, by
          zify [show 1 ≤ q by omega, Nat.one_le_pow 6 q (by omega)]; ring⟩)
    · have hc7_gcd : Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7 = 1 := by
        rcases (Nat.dvd_prime hp7).mp (Nat.gcd_dvd_right _ 7) with h | h
        · exact h
        · exfalso
          have hd7 := h ▸ Nat.gcd_dvd_left _ 7
          have hfin : ∀ v : Fin 7, v.1 ≠ 1 →
              (v.1 ^ 6 + v.1 ^ 5 + v.1 ^ 4 + v.1 ^ 3 + v.1 ^ 2 + v.1 + 1) % 7 ≠ 0 := by decide
          have hm : q ≡ q % 7 [MOD 7] := (Nat.mod_modEq q 7).symm
          have heq := ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
            (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
          exact hfin ⟨q % 7, Nat.mod_lt q (by decide)⟩ hq1 (heq ▸ Nat.mod_eq_zero_of_dvd hd7)
      have hc7_val : c7q = q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
        dsimp [c7q]; rw [hc7_gcd, Nat.div_one]
      rw [hc7_val] at hdvd_c7
      have hdvd_mul : 7 ^ (k + 1) ∣ q * (q ^ 6 - 1) := by
        refine hdvd_c7.trans ⟨q - 1, ?_⟩
        have h1 : 1 ≤ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by omega
        zify [h1, show 1 ≤ q by omega, Nat.one_le_pow 6 q (by omega)]
        ring
      have hcop_q : Nat.Coprime (7 ^ (k + 1)) q :=
        (hp7.coprime_iff_not_dvd.mpr (fun hd => hq7_ne0 (Nat.mod_eq_zero_of_dvd hd))).pow_left _
      exact hcop_q.dvd_of_dvd_mul_left hdvd_mul

private lemma smooth_5_13_representation :
    ∀ M : ℕ, 0 < M → (∀ s ∈ M.primeFactors, s = 5 ∨ s = 13) →
      ∃ a c : ℕ, M = 5 ^ a * 13 ^ c := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hMp hall
    by_cases h1 : M = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · let s := M.minFac
      have hsp := Nat.minFac_prime h1
      have hsd := Nat.minFac_dvd M
      have hmul := Nat.mul_div_cancel' hsd
      have hsm := hsp.mem_primeFactors hsd hMp.ne'
      have hkp : 0 < M / s := Nat.div_pos (Nat.le_of_dvd hMp hsd) hsp.pos
      have hlt : M / s < M := Nat.div_lt_self hMp hsp.one_lt
      have hkall : ∀ t ∈ (M / s).primeFactors, t = 5 ∨ t = 13 := fun t ht =>
        hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hmul]⟩) hMp.ne')
      obtain ⟨a, c, hac⟩ := ih (M / s) hlt hkp hkall
      rcases hall s hsm with hs5 | hs13
      · refine ⟨a + 1, c, ?_⟩
        calc M = s * (M / s) := hmul.symm
          _ = 5 * (5 ^ a * 13 ^ c) := by rw [hac, hs5]
          _ = 5 ^ (a + 1) * 13 ^ c := by ring
      · refine ⟨a, c + 1, ?_⟩
        calc M = s * (M / s) := hmul.symm
          _ = 13 * (5 ^ a * 13 ^ c) := by rw [hac, hs13]
          _ = 5 ^ a * 13 ^ (c + 1) := by ring

private lemma qr_locks {q r b : ℕ} (hqp : q.Prime) (hq23 : 23 ≤ q) (hro : Odd r)
    (hq8 : q % 8 = 1 ∨ q % 8 = 7) (hq_dvd : q ∣ r ^ b - 1)
    (hc3_eq : ((q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 + r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 + r ^ b + 1) 3).primeFactors)
    (hc5_eq : ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
        Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) 5).primeFactors)
    (hc6_eq : ((q ^ 2 - q + 1) / Nat.gcd (q ^ 2 - q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors)
    (hc10_eq : ((q ^ 4 - q ^ 3 + q ^ 2 - q + 1) /
        Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) 5).primeFactors) :
    (q % 8 = 1 ∧ (r ^ b) % 3 ≠ 1 → q % 3 = 1) ∧
      ((r ^ b) % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4) ∧
      (q % 8 = 7 ∧ (r ^ b) % 3 = 2 → q % 3 = 2) := by
  set Y := r ^ b
  have hYo : Odd Y := hro.pow (n := b)
  have hqo : Odd q := hqp.odd_of_ne_two (by omega)
  have hYm1 : (Y : ℤ) ≡ 1 [ZMOD q] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hq_dvd
    refine ⟨-(k : ℤ), ?_⟩
    have h1Y : 1 ≤ Y := hYo.pos
    have hk' : ((Y - 1 : ℕ) : ℤ) = (q : ℤ) * k := by exact_mod_cast hk
    rw [Int.ofNat_sub h1Y] at hk'
    push_cast at hk'
    linear_combination -hk'
  -- Helper: when q % 4 = 1 and s | q^m - 1 (Odd m, Odd s), jacobiSym s q = 1
  have hj_plus {m s : ℕ} (hq4 : q % 4 = 1) (hm : Odd m) (hsp : s.Prime) (hso : Odd s)
      (hdvd : s ∣ q ^ m - 1) : jacobiSym (s : ℤ) q = 1 := by
    have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hmod : ((q : ℤ) ^ m) % s = 1 % s := by
      apply Int.ModEq.eq; rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨-(t : ℤ), ?_⟩; zify [hqm1] at ht; linear_combination -ht
    have hpow : (jacobiSym (q : ℤ) s) ^ m = 1 := by
      rw [← jacobiSym.pow_left, jacobiSym.mod_left' hmod, jacobiSym.one_left]
    have hcop : Int.gcd (q : ℤ) s = 1 := by
      have hnd : ¬ s ∣ q := fun hsq => by
        have hqm_dvd : s ∣ q ^ m := hsq.trans (dvd_pow_self q hm.pos.ne')
        have h1 : s ∣ (q ^ m - 1) + 1 := by rwa [Nat.sub_add_cancel hqm1]
        exact hsp.not_dvd_one ((Nat.dvd_add_iff_right hdvd).mpr h1)
      rw [Int.gcd_natCast_natCast]
      exact (hsp.coprime_iff_not_dvd.mpr hnd).symm
    have hjqs : jacobiSym (q : ℤ) s = 1 := by
      rcases jacobiSym.eq_one_or_neg_one (b := s) hcop with h1 | hn1
      · exact h1
      · rw [hn1, hm.neg_one_pow] at hpow; omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hso hq4, hjqs]
  -- Helper: when q % 4 = 3 and s | q^m + 1 (Odd m, Odd s), jacobiSym s q = 1
  have hj_minus {m s : ℕ} (hq4 : q % 4 = 3) (hm : Odd m) (hsp : s.Prime) (hso : Odd s)
      (hdvd : s ∣ q ^ m + 1) : jacobiSym (s : ℤ) q = 1 := by
    have hmod : ((q : ℤ) ^ m) % s = (-1 : ℤ) % s := by
      apply Int.ModEq.eq; rw [Int.modEq_iff_dvd]
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨-(t : ℤ), ?_⟩
      have htz : ((q ^ m + 1 : ℕ) : ℤ) = s * t := by exact_mod_cast ht
      push_cast at htz
      linear_combination -htz
    have hpow : (jacobiSym (q : ℤ) s) ^ m = jacobiSym (-1) s := by
      rw [← jacobiSym.pow_left, jacobiSym.mod_left' hmod]
    have hcop : Int.gcd (q : ℤ) s = 1 := by
      have hnd : ¬ s ∣ q := fun hsq => by
        have hqm_dvd : s ∣ q ^ m := hsq.trans (dvd_pow_self q hm.pos.ne')
        exact hsp.not_dvd_one ((Nat.dvd_add_iff_right hqm_dvd).mpr hdvd)
      rw [Int.gcd_natCast_natCast]
      exact (hsp.coprime_iff_not_dvd.mpr hnd).symm
    have hjqs : jacobiSym (q : ℤ) s = jacobiSym (-1) s := by
      rcases jacobiSym.eq_one_or_neg_one (b := s) hcop with h1 | hn1
      · rw [h1, one_pow] at hpow; exact h1.trans hpow
      · rw [hn1, hm.neg_one_pow] at hpow; exact hn1.trans hpow
    have hmr := jacobiSym.mod_right (-1) hso
    change jacobiSym (-1) s = jacobiSym (-1) (s % 4) at hmr
    have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by have := Nat.odd_iff.mp hso; omega
    rcases hs4 with hs1 | hs3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hs1 hqo, hjqs, hmr, hs1]
      exact jacobiSym.one_right (-1)
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hs3 hq4, hjqs, hmr, hs3]
      have hn3 : jacobiSym (-1) 3 = -1 := by rw [jacobiSym.at_neg_one (by decide)]; rfl
      rw [hn3]; rfl
  have hq3_ne0 : q % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hq5_ne0 : q % 5 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hqp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Lock 1: q % 8 = 1 ∧ Y % 3 ≠ 1 → q % 3 = 1
    rintro ⟨hq8_1, hY3⟩
    have hq4 : q % 4 = 1 := by omega
    have hc3Y_gcd : Nat.gcd (Y ^ 2 + Y + 1) 3 = 1 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp (Nat.gcd_dvd_right _ 3) with h | h
      · exact h
      · exfalso
        have hd3 := h ▸ Nat.gcd_dvd_left _ 3
        have hfin : ∀ v : Fin 3, v.1 ≠ 1 → (v.1 ^ 2 + v.1 + 1) % 3 ≠ 0 := by decide
        have hm : Y ≡ Y % 3 [MOD 3] := (Nat.mod_modEq Y 3).symm
        have heq := ((hm.pow 2).add hm).add (Nat.ModEq.refl 1)
        exact hfin ⟨Y % 3, Nat.mod_lt Y (by decide)⟩ hY3 (heq ▸ Nat.mod_eq_zero_of_dvd hd3)
    have hodd_phi3q : Odd (q ^ 2 + q + 1) := by
      obtain ⟨t, rfl⟩ := hqo
      exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
    have hj_phi3Y : jacobiSym ((Y ^ 2 + Y + 1 : ℕ) : ℤ) q = 1 := by
      have : ((Y ^ 2 + Y + 1 : ℕ) : ℤ) =
          (((Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 2 + Y + 1) 3 : ℕ) : ℤ) := by
        rw [hc3Y_gcd, Nat.div_one]
      rw [this]
      apply jacobiSym_eq_one_of_primeFactors q _ (by rw [hc3Y_gcd, Nat.div_one]; positivity)
      intro s hs
      rw [← hc3_eq] at hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd := (Nat.dvd_of_mem_primeFactors hs).trans
        ⟨Nat.gcd (q ^ 2 + q + 1) 3, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ 3)).symm⟩
      have hso := hsp.odd_of_ne_two
        (fun e => hodd_phi3q.not_two_dvd_nat (by rw [e] at hsd; exact hsd))
      have hd_q3 : s ∣ q ^ 3 - 1 := hsd.trans ⟨q - 1, by
        zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]; ring⟩
      exact hj_plus hq4 ⟨1, by ring⟩ hsp hso hd_q3
    have hmod_q : ((Y ^ 2 + Y + 1 : ℕ) : ℤ) % q = (3 : ℤ) % q := by
      push_cast
      exact ((hYm1.pow 2).add hYm1).add rfl
    have hj3q : jacobiSym 3 q = 1 := by
      rw [← jacobiSym.mod_left' hmod_q]
      exact hj_phi3Y
    have hjq3 : jacobiSym (q : ℤ) 3 = 1 := by
      have := jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3) (b := q) (by decide) hq4
      simpa [hj3q] using this.symm
    have hmr := jacobiSym.mod_left (q : ℤ) 3
    rw [hjq3] at hmr
    have hq3_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq3_cases with h1 | h2
    · exact h1
    · have hzm : (q : ℤ) % (3 : ℕ) = 2 := by omega
      rw [hzm] at hmr
      have hj23 : jacobiSym 2 3 = -1 := by rw [jacobiSym.at_two (by decide)]; rfl
      omega
  · -- Lock 2: Y % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4
    intro hY5
    have hj5q : jacobiSym 5 q = 1 := by
      rcases hq8 with hq8_1 | hq8_7
      · have hq4 : q % 4 = 1 := by omega
        have hc5Y_gcd : Nat.gcd (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 5 = 1 := by
          rcases (Nat.dvd_prime (by decide)).mp (Nat.gcd_dvd_right _ 5) with h | h
          · exact h
          · exfalso
            have hd5 := h ▸ Nat.gcd_dvd_left _ 5
            have hm : Y ≡ 4 [MOD 5] := by
              rw [show 4 = Y % 5 by omega]; exact (Nat.mod_modEq Y 5).symm
            have hmeq : Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1 ≡
                4 ^ 4 + 4 ^ 3 + 4 ^ 2 + 4 + 1 [MOD 5] :=
              ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add (Nat.ModEq.refl 1)
            have heq : (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) % 5 = 1 := hmeq
            exact absurd (Nat.mod_eq_zero_of_dvd hd5) (by omega)
        have hodd_phi5q : Odd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
          obtain ⟨t, rfl⟩ := hqo
          exact ⟨8 * t ^ 4 + 20 * t ^ 3 + 20 * t ^ 2 + 10 * t + 2, by ring⟩
        let N5Y := Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1
        have hj_N5Y : jacobiSym (N5Y : ℤ) q = 1 := by
          have hdiv1 : N5Y / Nat.gcd N5Y 5 = N5Y := by
            dsimp only [N5Y]; rw [hc5Y_gcd, Nat.div_one]
          have : (N5Y : ℤ) = ((N5Y / Nat.gcd N5Y 5 : ℕ) : ℤ) := congrArg Nat.cast hdiv1.symm
          rw [this]
          apply jacobiSym_eq_one_of_primeFactors q _
            (by dsimp [N5Y]; rw [hc5Y_gcd, Nat.div_one]; positivity)
          intro s hs
          dsimp [N5Y] at hs
          rw [← hc5_eq] at hs
          have hsp := Nat.prime_of_mem_primeFactors hs
          have hsd := (Nat.dvd_of_mem_primeFactors hs).trans
            ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ 5)).symm⟩
          have hso := hsp.odd_of_ne_two
            (fun e => hodd_phi5q.not_two_dvd_nat (by rw [e] at hsd; exact hsd))
          have hd_q5 : s ∣ q ^ 5 - 1 := hsd.trans ⟨q - 1, by
            zify [show 1 ≤ q by omega, Nat.one_le_pow 5 q (by omega)]; ring⟩
          exact hj_plus hq4 ⟨2, by ring⟩ hsp hso hd_q5
        have hmod_q : (N5Y : ℤ) % q = (5 : ℤ) % q := by
          dsimp [N5Y]
          exact ((((hYm1.pow 4).add (hYm1.pow 3)).add (hYm1.pow 2)).add hYm1).add rfl
        rw [← jacobiSym.mod_left' hmod_q, hj_N5Y]
      · have hq4 : q % 4 = 3 := by omega
        have hcast10 (x : ℕ) (hx : 1 ≤ x) : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ℤ) =
            (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 := by
          have h34 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
          have h12 : x ≤ x ^ 2 := by nlinarith
          have hsub : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by omega
          zify [h34, hsub]
        let N10Y := Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1
        have hd5_N10Y : 5 ∣ N10Y := by
          apply Int.natCast_dvd_natCast.mp
          dsimp only [N10Y]
          rw [hcast10 Y hYo.pos]
          have hm : (Y : ℤ) ≡ 4 [ZMOD 5] := by
            rw [Int.modEq_iff_dvd]; refine ⟨-(Y / 5 : ℕ), ?_⟩
            have := Nat.mod_add_div Y 5; omega
          have hmeq : (Y : ℤ) ^ 4 - (Y : ℤ) ^ 3 + (Y : ℤ) ^ 2 - Y + 1 ≡
              4 ^ 4 - 4 ^ 3 + 4 ^ 2 - 4 + 1 [ZMOD 5] :=
            ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
          exact Int.dvd_of_emod_eq_zero hmeq
        have hc10Y_gcd : Nat.gcd N10Y 5 = 5 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right _ 5) (Nat.dvd_gcd hd5_N10Y dvd_rfl)
        have hmul5 : 5 * (N10Y / Nat.gcd N10Y 5) = N10Y := by
          rw [hc10Y_gcd]; exact Nat.mul_div_cancel' hd5_N10Y
        have hodd_phi10q : Odd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) := by
          obtain ⟨t, rfl⟩ := hqo
          have h34 : (2 * t + 1) ^ 3 ≤ (2 * t + 1) ^ 4 :=
            Nat.pow_le_pow_right (by omega) (by decide)
          have hsub : 2 * t + 1 ≤ (2 * t + 1) ^ 4 - (2 * t + 1) ^ 3 + (2 * t + 1) ^ 2 := by
            have : 2 * t + 1 ≤ (2 * t + 1) ^ 2 := by nlinarith
            omega
          refine ⟨8 * t ^ 4 + 12 * t ^ 3 + 8 * t ^ 2 + 2 * t, ?_⟩
          zify [h34, hsub]; ring
        have hN10Y_pos : 0 < N10Y / Nat.gcd N10Y 5 := by
          rw [hc10Y_gcd]
          have : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hYo.pos (by decide)
          have : Y ≤ Y ^ 2 := by nlinarith [hYo.pos]
          have hpos : 0 < N10Y := by dsimp [N10Y]; omega
          exact Nat.div_pos (Nat.le_of_dvd hpos hd5_N10Y) (by decide)
        have hj_c10Y : jacobiSym ((N10Y / Nat.gcd N10Y 5 : ℕ) : ℤ) q = 1 := by
          apply jacobiSym_eq_one_of_primeFactors q _ hN10Y_pos
          intro s hs
          dsimp [N10Y] at hs
          rw [← hc10_eq] at hs
          have hsp := Nat.prime_of_mem_primeFactors hs
          have hsd := (Nat.dvd_of_mem_primeFactors hs).trans
            ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ 5)).symm⟩
          have hso := hsp.odd_of_ne_two
            (fun e => hodd_phi10q.not_two_dvd_nat (by rw [e] at hsd; exact hsd))
          have hd_q5 : s ∣ q ^ 5 + 1 := hsd.trans ⟨q + 1, by
            apply Int.natCast_inj.mp
            rw [Nat.cast_mul, hcast10 q (by omega)]
            push_cast
            ring⟩
          exact hj_minus hq4 ⟨2, by ring⟩ hsp hso hd_q5
        have hmod_q : (N10Y : ℤ) % q = (1 : ℤ) % q := by
          dsimp only [N10Y]; rw [hcast10 Y hYo.pos]
          exact ((((hYm1.pow 4).sub (hYm1.pow 3)).add (hYm1.pow 2)).sub hYm1).add rfl
        have hj_tot : jacobiSym (N10Y : ℤ) q = 1 := by
          rw [jacobiSym.mod_left' hmod_q, jacobiSym.one_left]
        have hmulz : (N10Y : ℤ) = 5 * ((N10Y / Nat.gcd N10Y 5 : ℕ) : ℤ) := by
          exact_mod_cast hmul5.symm
        rw [hmulz, jacobiSym.mul_left, hj_c10Y, mul_one] at hj_tot
        exact hj_tot
    have hjq5 : jacobiSym (q : ℤ) 5 = 1 := by
      have := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := q) (by decide) hqo
      simpa [hj5q] using this.symm
    have hmr := jacobiSym.mod_left (q : ℤ) 5
    rw [hjq5] at hmr
    have hq5_cases : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
    rcases hq5_cases with h1 | h2 | h3 | h4
    · exact Or.inl h1
    · have hzm : (q : ℤ) % (5 : ℕ) = 2 := by omega
      rw [hzm] at hmr
      have hj25 : jacobiSym 2 5 = -1 := by rw [jacobiSym.at_two (by decide)]; rfl
      omega
    · have hzm : (q : ℤ) % (5 : ℕ) = 3 := by omega
      rw [hzm] at hmr
      have hj35 : jacobiSym 3 5 = -1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl,
          jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (by decide),
          show ((5 : ℕ) : ℤ) = 5 by rfl,
          jacobiSym.mod_left 5 3]
        change jacobiSym 2 3 = -1
        rw [jacobiSym.at_two (by decide)]
        rfl
      omega
    · exact Or.inr h4
  · -- Lock 3: q % 8 = 7 ∧ Y % 3 = 2 → q % 3 = 2
    rintro ⟨hq8_7, hY3_2⟩
    have hq4 : q % 4 = 3 := by omega
    let N6Y := Y ^ 2 - Y + 1
    have hcast6 (x : ℕ) (_hx : 1 ≤ x) : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by
      zify [show x ≤ x ^ 2 by nlinarith]
    have hd3_N6Y : 3 ∣ N6Y := by
      apply Int.natCast_dvd_natCast.mp
      dsimp only [N6Y]
      rw [hcast6 Y hYo.pos]
      have hm : (Y : ℤ) ≡ 2 [ZMOD 3] := by
        rw [Int.modEq_iff_dvd]; refine ⟨-(Y / 3 : ℕ), ?_⟩
        have := Nat.mod_add_div Y 3; omega
      have hmeq : (Y : ℤ) ^ 2 - Y + 1 ≡ 2 ^ 2 - 2 + 1 [ZMOD 3] :=
        ((hm.pow 2).sub hm).add (Int.ModEq.refl 1)
      exact Int.dvd_of_emod_eq_zero hmeq
    have hc6Y_gcd : Nat.gcd N6Y 3 = 3 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ 3) (Nat.dvd_gcd hd3_N6Y dvd_rfl)
    have hmul3 : 3 * (N6Y / Nat.gcd N6Y 3) = N6Y := by
      rw [hc6Y_gcd]; exact Nat.mul_div_cancel' hd3_N6Y
    have hodd_phi6q : Odd (q ^ 2 - q + 1) := by
      obtain ⟨t, rfl⟩ := hqo
      refine ⟨2 * t ^ 2 + t, ?_⟩
      zify [show 2 * t + 1 ≤ (2 * t + 1) ^ 2 by nlinarith]; ring
    have hN6Y_pos : 0 < N6Y / Nat.gcd N6Y 3 := by
      rw [hc6Y_gcd]
      have hpos : 0 < N6Y := by dsimp [N6Y]; omega
      exact Nat.div_pos (Nat.le_of_dvd hpos hd3_N6Y) (by decide)
    have hj_c6Y : jacobiSym ((N6Y / Nat.gcd N6Y 3 : ℕ) : ℤ) q = 1 := by
      apply jacobiSym_eq_one_of_primeFactors q _ hN6Y_pos
      intro s hs
      dsimp [N6Y] at hs
      rw [← hc6_eq] at hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd := (Nat.dvd_of_mem_primeFactors hs).trans
        ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ 3)).symm⟩
      have hso := hsp.odd_of_ne_two
        (fun e => hodd_phi6q.not_two_dvd_nat (by rw [e] at hsd; exact hsd))
      have hd_q3 : s ∣ q ^ 3 + 1 := hsd.trans ⟨q + 1, by
        apply Int.natCast_inj.mp
        rw [Nat.cast_mul, hcast6 q (by omega)]
        push_cast
        ring⟩
      exact hj_minus hq4 ⟨1, by ring⟩ hsp hso hd_q3
    have hmod_q : (N6Y : ℤ) % q = (1 : ℤ) % q := by
      dsimp only [N6Y]; rw [hcast6 Y hYo.pos]
      exact ((hYm1.pow 2).sub hYm1).add rfl
    have hj_tot : jacobiSym (N6Y : ℤ) q = 1 := by
      rw [jacobiSym.mod_left' hmod_q, jacobiSym.one_left]
    have hmulz : (N6Y : ℤ) = 3 * ((N6Y / Nat.gcd N6Y 3 : ℕ) : ℤ) := by
      exact_mod_cast hmul3.symm
    rw [hmulz, jacobiSym.mul_left, hj_c6Y, mul_one] at hj_tot
    have hjq3 : jacobiSym (q : ℤ) 3 = -1 := by
      have hqr := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := q) (by decide) hq4
      change jacobiSym 3 q = -jacobiSym (q : ℤ) 3 at hqr
      rw [hj_tot] at hqr
      omega
    have hmr := jacobiSym.mod_left (q : ℤ) 3
    rw [hjq3] at hmr
    have hq3_cases : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq3_cases with h1 | h2
    · have hzm : (q : ℤ) % (3 : ℕ) = 1 := by omega
      rw [hzm, jacobiSym.one_left] at hmr
      omega
    · exact h2

end OMA.P_mo_134257_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_134257_R1_H1_R1.H1 := by
  intro q r b hqp hrp hro hq23 hb2 hr_dvd _hlt hq_dvd hq8 hr_even
    c hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  simp only [c] at hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  clear_value c; clear c
  have hqo : Odd q := hqp.odd_of_ne_two (by omega)
  have hr3 : 3 ≤ r := by have := hrp.two_le; have := hro.not_two_dvd_nat; omega
  have h2r_le : 2 * r + 1 ≤ q := by
    obtain ⟨k, hk⟩ := hr_dvd
    have hk0 : k ≠ 0 := by intro h0; simp [h0] at hk; omega
    have hke : Even k := by
      by_contra hko
      have hkodd := Nat.not_even_iff_odd.mp hko
      have : Odd (q - 1) := hk ▸ hro.mul hkodd
      obtain ⟨u, hu⟩ := hqo
      exact (Nat.not_odd_iff_even.mpr ⟨u, by omega⟩) this
    obtain ⟨u, rfl⟩ := hke
    have : r * 2 ≤ r * (u + u) := Nat.mul_le_mul_left r (by omega)
    omega
  have hv2 := OMA.P_mo_134257_R1_H1_R1_H1.two_adic_lock hqo hro hb2 hc8_eq
  have hv3 := OMA.P_mo_134257_R1_H1_R1_H1.three_adic_lock hqp hq23 hro hc3_eq hc6_eq
  have hv5 := OMA.P_mo_134257_R1_H1_R1_H1.five_adic_lock hqp hq23 hro hc5_eq hc10_eq
  have hv7 := OMA.P_mo_134257_R1_H1_R1_H1.seven_adic_lock hqp hq23 hro hc7_eq
  have ⟨hqr1, hqr5, hqr7⟩ :=
    OMA.P_mo_134257_R1_H1_R1_H1.qr_locks hqp hq23 hro hq8 hq_dvd hc3_eq hc5_eq hc6_eq hc10_eq
  -- Properties of d = orderOf (r : ZMod q)
  have : Fact q.Prime := ⟨hqp⟩
  let d := orderOf (r : ZMod q)
  have hr_nz : (r : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hz
    have := Nat.le_of_dvd hrp.pos hd
    omega
  have hrb_one : (r : ZMod q) ^ b = 1 := by
    have hd : ((r ^ b - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd
    have hp := pow_pos hrp.pos b
    have hadd : r ^ b - 1 + 1 = r ^ b := Nat.sub_add_cancel hp
    have h1 := congrArg (fun n : ℕ => (n : ZMod q)) hadd
    push_cast at h1
    rw [hd, zero_add] at h1
    exact h1.symm
  have hd_dvd_b : d ∣ b := orderOf_dvd_iff_pow_eq_one.mpr hrb_one
  have hd_dvd_qm1 : d ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hr_nz
  have hd_gcd : d ∣ Nat.gcd b (q - 1) := Nat.dvd_gcd hd_dvd_b hd_dvd_qm1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_b (by omega)
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have hr1 : (r : ZMod q) = 1 := by simpa [d, h1] using pow_orderOf_eq_one (r : ZMod q)
    have hdvd : q ∣ r - 1 := by
      have hz : ((r - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, hr1, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ q).mp hz
    have := Nat.le_of_dvd (by omega : 0 < r - 1) hdvd
    omega
  have hd_ne2 : d ≠ 2 := by
    intro h2
    have hr2 : (r : ZMod q) ^ 2 = 1 := by simpa [d, h2] using pow_orderOf_eq_one (r : ZMod q)
    have hdvd : q ∣ r ^ 2 - 1 := by
      have hz : ((r ^ 2 - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow 2 r (by omega)), Nat.cast_pow, Nat.cast_one, hr2, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ q).mp hz
    have hfac : r ^ 2 - 1 = (r - 1) * (r + 1) := by
      zify [show 1 ≤ r by omega, Nat.one_le_pow 2 r (by omega)]; ring
    rw [hfac] at hdvd
    rcases hqp.dvd_mul.mp hdvd with hd1 | hd2
    · have := Nat.le_of_dvd (by omega : 0 < r - 1) hd1; omega
    · have := Nat.le_of_dvd (by omega : 0 < r + 1) hd2; omega
  have hd3 : 3 ≤ d := by omega
  -- Helper: if q ∣ P with P % r = 1 and P ≤ r^2 + r + 1, then q = P
  have eq_of_dvd_quad {P : ℕ} (hP_pos : 0 < P) (hP_mod : P % r = 1)
      (hP_ub : P ≤ r ^ 2 + r + 1) (hdvdP : q ∣ P) : q = P := by
    obtain ⟨t, ht⟩ := hdvdP
    have ht_pos : 0 < t := by
      by_contra! h0
      have ht0 : t = 0 := by omega
      simp [ht0] at ht
      omega
    have hqm : q % r = 1 := by
      obtain ⟨k, hk⟩ := hr_dvd
      have hqk : q = r * k + 1 := by omega
      rw [hqk, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have htm : t % r = 1 := by
      have hm := hP_mod
      rw [ht, Nat.mul_mod, hqm, one_mul, Nat.mod_mod] at hm
      exact hm
    by_cases ht1 : t = 1
    · subst ht1; omega
    · exfalso
      have ht_ge : r + 1 ≤ t := by
        have hdiv : r * (t / r) + 1 = t := by
          have := Nat.mod_add_div t r
          rw [htm] at this
          omega
        obtain ⟨c, hc⟩ : r ∣ t - 1 := ⟨t / r, by omega⟩
        have hc_pos : 1 ≤ c := by
          by_contra! h0
          have hc0 : c = 0 := by omega
          simp [hc0] at hc
          omega
        have : r ≤ t - 1 := by rw [hc]; nlinarith
        omega
      have hmul_ge : (2 * r + 1) * (r + 1) ≤ q * t := Nat.mul_le_mul h2r_le ht_ge
      nlinarith
  -- Helper: if q = r^2 + r + 1 or q = r^2 - r + 1, then Odd b
  have odd_b_of_quad_q (hquad : q = r ^ 2 + r + 1 ∨ q = r ^ 2 - r + 1) : Odd b := by
    by_contra hno
    have hbe : Even b := Nat.not_odd_iff_even.mp hno
    obtain ⟨m, hm⟩ := hbe
    have hdiv_r2 : (r ^ 2 + 1) / 2 ∣ (q ^ 2 + 1) / 2 := by
      have hhr2 : 2 * ((r ^ 2 + 1) / 2) = r ^ 2 + 1 := by
        obtain ⟨t, rfl⟩ := hro
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        simp [h]
      have hhq2 : 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := by
        obtain ⟨t, ht⟩ := hqo
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        rw [ht]; simp [h]
      rcases hquad with hplus | hminus
      · refine ⟨(r + 1) ^ 2 + 1, ?_⟩
        have h2 : 2 * ((q ^ 2 + 1) / 2) = 2 * (((r ^ 2 + 1) / 2) * ((r + 1) ^ 2 + 1)) := by
          calc 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := hhq2
            _ = (r ^ 2 + r + 1) ^ 2 + 1 := by rw [hplus]
            _ = (r ^ 2 + 1) * ((r + 1) ^ 2 + 1) := by ring
            _ = 2 * (((r ^ 2 + 1) / 2) * ((r + 1) ^ 2 + 1)) := by
              rw [← mul_assoc, hhr2]
        omega
      · refine ⟨(r - 1) ^ 2 + 1, ?_⟩
        have hprod : q ^ 2 + 1 = (r ^ 2 + 1) * ((r - 1) ^ 2 + 1) := by
          have hr12 : r ≤ r ^ 2 := by nlinarith
          have hr1 : 1 ≤ r := by omega
          rw [hminus]
          zify [hr12, hr1]
          ring
        have h2 : 2 * ((q ^ 2 + 1) / 2) = 2 * (((r ^ 2 + 1) / 2) * ((r - 1) ^ 2 + 1)) := by
          calc 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := hhq2
            _ = (r ^ 2 + 1) * ((r - 1) ^ 2 + 1) := hprod
            _ = 2 * (((r ^ 2 + 1) / 2) * ((r - 1) ^ 2 + 1)) := by rw [← mul_assoc, hhr2]
        omega
    have hr2_gt1 : 1 < (r ^ 2 + 1) / 2 := by
      have hhr2 : 2 * ((r ^ 2 + 1) / 2) = r ^ 2 + 1 := by
        obtain ⟨t, ht⟩ := hro
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        rw [ht]; simp [h]
      have : 9 ≤ r ^ 2 := by nlinarith
      omega
    let s := ((r ^ 2 + 1) / 2).minFac
    have hsp : s.Prime := Nat.minFac_prime (by omega)
    have hsd_r : s ∣ (r ^ 2 + 1) / 2 := Nat.minFac_dvd _
    have hsm_q : s ∈ ((q ^ 2 + 1) / 2).primeFactors :=
      hsp.mem_primeFactors (hsd_r.trans hdiv_r2)
        (by have := Nat.pow_le_pow_left hq23 2; omega)
    have hsm_Y : s ∈ (((r ^ b) ^ 2 + 1) / 2).primeFactors := hc4_eq ▸ hsm_q
    have hhrY : 2 * (((r ^ b) ^ 2 + 1) / 2) = (r ^ b) ^ 2 + 1 ∧
        Odd (((r ^ b) ^ 2 + 1) / 2) := by
      obtain ⟨t, ht⟩ := hro.pow (n := b)
      have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
      rw [ht]; simp only [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact ⟨trivial, ⟨_, rfl⟩⟩
    have hsd_Y := Nat.dvd_of_mem_primeFactors hsm_Y
    have hso : Odd s := hsp.odd_of_ne_two
      (fun e => hhrY.2.not_two_dvd_nat (by rw [e] at hsd_Y; exact hsd_Y))
    have : Fact s.Prime := ⟨hsp⟩
    have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
    have : Fact (2 < s) := ⟨lt_of_le_of_ne hsp.two_le (Ne.symm hne2)⟩
    have hr_sq_neg1 : (r : ZMod s) ^ 2 = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      have hhr2 : 2 * ((r ^ 2 + 1) / 2) = r ^ 2 + 1 := by
        obtain ⟨t, rfl⟩ := hro
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        simp [h]
      have hdvd : s ∣ r ^ 2 + 1 := hsd_r.trans ⟨2, by rw [mul_comm, hhr2]⟩
      have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hdvd
      push_cast at hc; exact hc
    have hY_sq_neg1 : ((r ^ b : ℕ) : ZMod s) ^ 2 = -1 := by
      rw [Nat.cast_pow]
      apply eq_neg_iff_add_eq_zero.mpr
      have hdvd : s ∣ (r ^ b) ^ 2 + 1 :=
        (Nat.dvd_of_mem_primeFactors hsm_Y).trans ⟨2, by rw [mul_comm, hhrY.1]⟩
      have hc := (ZMod.natCast_eq_zero_iff _ s).mpr hdvd
      push_cast at hc; exact hc
    have hY_sq_pos1 : ((r ^ b : ℕ) : ZMod s) ^ 2 = 1 := by
      rw [Nat.cast_pow, hm, show ((r : ZMod s) ^ (m + m)) ^ 2 = (((r : ZMod s) ^ 2) ^ 2) ^ m by
        ring, hr_sq_neg1]
      norm_num
    exact ZMod.neg_one_ne_one (hY_sq_neg1.symm.trans hY_sq_pos1)
  have hd_ne4 : d ≠ 4 := by
    intro h4
    obtain ⟨hf4, hs4⟩ := (orderOf_eq_iff (by decide : 0 < 4)).mp h4
    have hne2 : (r : ZMod q) ^ 2 ≠ 1 := hs4 2 (by decide) (by decide)
    have hneg1 : (r : ZMod q) ^ 2 = -1 :=
      (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hf4)).resolve_left hne2
    have hdvd : q ∣ r ^ 2 + 1 := by
      have hz : ((r ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
        push_cast; exact eq_neg_iff_add_eq_zero.mp hneg1
      exact (ZMod.natCast_eq_zero_iff _ q).mp hz
    obtain ⟨t, ht⟩ := hdvd
    have hte : Even t := by
      by_contra hto
      have htodd := Nat.not_even_iff_odd.mp hto
      have hodd_prod : Odd (q * t) := hqo.mul htodd
      obtain ⟨k, rfl⟩ := hro
      have heven_lhs : Even ((2 * k + 1) ^ 2 + 1) := ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
      exact (Nat.not_odd_iff_even.mpr (ht ▸ heven_lhs)) hodd_prod
    have hqm : q % r = 1 := by
      obtain ⟨k, hk⟩ := hr_dvd
      have hqk : q = r * k + 1 := by omega
      rw [hqk, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have htm : t % r = 1 := by
      have hm : (r ^ 2 + 1) % r = 1 := by
        rw [sq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [ht, Nat.mul_mod, hqm, one_mul, Nat.mod_mod] at hm
      exact hm
    have ht_ne1 : t ≠ 1 := fun e => by subst e; exact (Nat.not_even_one) hte
    have ht_ge : r + 1 ≤ t := by
      have hdiv : r * (t / r) + 1 = t := by
        have := Nat.mod_add_div t r
        rw [htm] at this
        omega
      obtain ⟨c, hc⟩ : r ∣ t - 1 := ⟨t / r, by omega⟩
      have hc_pos : 1 ≤ c := by
        by_contra! h0
        have hc0 : c = 0 := by omega
        have : t ≤ 1 := by simp [hc0] at hc; omega
        have ht0 : t ≠ 0 := by intro hz; simp [hz] at ht
        omega
      have : r ≤ t - 1 := by rw [hc]; nlinarith
      omega
    have hmul_ge : (2 * r + 1) * (r + 1) ≤ q * t := Nat.mul_le_mul h2r_le ht_ge
    nlinarith
  have hd_ne6 : d ≠ 6 := by
    intro h6
    obtain ⟨hf6, hs6⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp h6
    have hn3 : (r : ZMod q) ^ 3 ≠ 1 := hs6 3 (by decide) (by decide)
    have hn2 : (r : ZMod q) ^ 2 ≠ 1 := hs6 2 (by decide) (by decide)
    have h3neg : (r : ZMod q) ^ 3 = -1 :=
      (sq_eq_one_iff.mp (by simpa only [← pow_mul] using hf6)).resolve_left hn3
    have hr_ne_neg1 : (r : ZMod q) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
    have hfac : ((r : ZMod q) + 1) * ((r : ZMod q) ^ 2 - r + 1) = 0 := by
      have : (r : ZMod q) ^ 3 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h3neg
      linear_combination this
    have h0 := (mul_eq_zero.mp hfac).resolve_left
      (fun h => hr_ne_neg1 (eq_neg_iff_add_eq_zero.mpr h))
    have hdvd6 : q ∣ r ^ 2 - r + 1 := by
      have hr12 : r ≤ r ^ 2 := by nlinarith
      have hcz : (((r ^ 2 - r + 1 : ℕ) : ℤ) : ZMod q) = 0 := by
        have : ((r ^ 2 - r + 1 : ℕ) : ℤ) = (r : ℤ) ^ 2 - r + 1 := by zify [hr12]
        rw [this]; push_cast; exact h0
      exact (ZMod.natCast_eq_zero_iff _ q).mp (by exact_mod_cast hcz)
    have hmod_r : (r ^ 2 - r + 1) % r = 1 := by
      have h : r ^ 2 - r + 1 = r * (r - 1) + 1 := by
        zify [show r ≤ r ^ 2 by nlinarith, show 1 ≤ r by omega]; ring
      rw [h, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hq_eq : q = r ^ 2 - r + 1 :=
      eq_of_dvd_quad (by omega) hmod_r (by omega) hdvd6
    have hbo : Odd b := odd_b_of_quad_q (Or.inr hq_eq)
    have h6_dvd_b : 6 ∣ b := h6 ▸ hd_dvd_b
    obtain ⟨m, hm⟩ := h6_dvd_b
    exact (Nat.not_odd_iff_even.mpr ⟨3 * m, by omega⟩) hbo
  have hd_eq3 : d = 3 → q = r ^ 2 + r + 1 ∧ Odd b ∧ r % 8 = 7 ∧ r % 9 = 8 := by
    intro h3
    obtain ⟨hf3, hs3⟩ := (orderOf_eq_iff (by decide : 0 < 3)).mp h3
    have hn1 : (r : ZMod q) ≠ 1 := by simpa using hs3 1 (by decide) (by decide)
    have hfac : ((r : ZMod q) - 1) * ((r : ZMod q) ^ 2 + r + 1) = 0 := by
      linear_combination hf3
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hn1)
    have hdvd3 : q ∣ r ^ 2 + r + 1 := by
      have hc : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := by push_cast; exact h0
      exact (ZMod.natCast_eq_zero_iff _ q).mp hc
    have hmod_r : (r ^ 2 + r + 1) % r = 1 := by
      have : r ^ 2 + r + 1 = r * (r + 1) + 1 := by ring
      rw [this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hq_eq : q = r ^ 2 + r + 1 := eq_of_dvd_quad (by positivity) hmod_r le_rfl hdvd3
    have hbo : Odd b := odd_b_of_quad_q (Or.inl hq_eq)
    have hr8 : r % 8 = 7 := by
      obtain ⟨t, ht⟩ := hro
      have hmod8 : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
      rcases hmod8 with hr1 | hr3' | hr5' | hr7
      · exfalso
        have hm8 : r ≡ 1 [MOD 8] := by rw [← hr1]; exact (Nat.mod_modEq r 8).symm
        have hmeq : r ^ 2 + r + 1 ≡ 1 ^ 2 + 1 + 1 [MOD 8] :=
          ((hm8.pow 2).add hm8).add (Nat.ModEq.refl 1)
        have hq8_3 : q % 8 = 3 := by rw [hq_eq]; exact hmeq
        omega
      · exact False.elim ((Nat.not_even_iff_odd.mpr hbo) (hr_even (Or.inl hr3')))
      · exact False.elim ((Nat.not_even_iff_odd.mpr hbo) (hr_even (Or.inr hr5')))
      · exact hr7
    have hr9 : r % 9 = 8 := by
      have h3_dvd_b : 3 ∣ b := h3 ▸ hd_dvd_b
      have hv3_ge1 : 1 ≤ padicValNat 3 b := by
        have := (padicValNat_dvd_iff 1 b).mp (by simpa using h3_dvd_b)
        omega
      have h9_dvd_q2 : 9 ∣ q ^ 2 - 1 :=
        (Nat.pow_dvd_pow 3 (show 2 ≤ padicValNat 3 b + 1 by omega)).trans hv3
      have hr3_ne0 : r % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hr3_ne1 : r % 3 ≠ 1 := fun h1 => by
        have hm3 : r ≡ 1 [MOD 3] := by rw [← h1]; exact (Nat.mod_modEq r 3).symm
        have hmeq : r ^ 2 + r + 1 ≡ 1 ^ 2 + 1 + 1 [MOD 3] :=
          ((hm3.pow 2).add hm3).add (Nat.ModEq.refl 1)
        have hq3_0 : q % 3 = 0 := by rw [hq_eq]; exact hmeq
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp (Nat.dvd_of_mod_eq_zero hq3_0)
        omega
      have hr3_2 : r % 3 = 2 := by omega
      have hqp1_not3 : ¬ 3 ∣ q + 1 := by
        have hm3 : r ≡ 2 [MOD 3] := by rw [← hr3_2]; exact (Nat.mod_modEq r 3).symm
        have hmeq : r ^ 2 + r + 1 ≡ 2 ^ 2 + 2 + 1 [MOD 3] :=
          ((hm3.pow 2).add hm3).add (Nat.ModEq.refl 1)
        have hq3_1 : q % 3 = 1 := by rw [hq_eq]; exact hmeq
        intro hd
        have := Nat.mod_eq_zero_of_dvd hd
        omega
      have hcop9 : Nat.Coprime 9 (q + 1) :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr hqp1_not3).pow_left 2
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by
        zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
      rw [hfac] at h9_dvd_q2
      have h9_qm1 : 9 ∣ q - 1 := hcop9.dvd_of_dvd_mul_right h9_dvd_q2
      have hqm1_eq : q - 1 = r * (r + 1) := by rw [hq_eq]; ring_nf; omega
      rw [hqm1_eq] at h9_qm1
      have hcop9r : Nat.Coprime 9 r :=
        (Nat.prime_three.coprime_iff_not_dvd.mpr
          (fun hd => hr3_ne0 (Nat.mod_eq_zero_of_dvd hd))).pow_left 2
      have h9_rp1 : 9 ∣ r + 1 := hcop9r.dvd_of_dvd_mul_left h9_qm1
      omega
    exact ⟨hq_eq, hbo, hr8, hr9⟩
  -- Eliminate b ∈ {2, 3, 4, 6}
  have hb_ne2 : b ≠ 2 := fun hb => by
    have : d ≤ 2 := Nat.le_of_dvd (by decide) (hb ▸ hd_dvd_b); omega
  have hb_ne4 : b ≠ 4 := fun hb => by
    have hd_le4 : d ≤ 4 := Nat.le_of_dvd (by decide) (hb ▸ hd_dvd_b)
    have hd_3 : d = 3 := by omega
    have : 3 ∣ 4 := hd_3 ▸ hb ▸ hd_dvd_b
    omega
  have hb_ne6 : b ≠ 6 := fun hb => by
    have hd_le6 : d ≤ 6 := Nat.le_of_dvd (by decide) (hb ▸ hd_dvd_b)
    have hd_cases : d = 3 ∨ d = 5 := by omega
    rcases hd_cases with hd3' | hd5'
    · have hbo := (hd_eq3 hd3').2.1
      rw [hb] at hbo
      exact absurd hbo (by decide)
    · have : 5 ∣ 6 := hd5' ▸ hb ▸ hd_dvd_b
      omega
  have hb_ne3 : b ≠ 3 := by
    intro hb3
    have hd_le3 : d ≤ 3 := Nat.le_of_dvd (by decide) (hb3 ▸ hd_dvd_b)
    have hd_is3 : d = 3 := by omega
    obtain ⟨hq_eq, _, hr8, hr9⟩ := hd_eq3 hd_is3
    let M := (r + 1) ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    have hM_dvd_c4q : M ∣ (q ^ 2 + 1) / 2 := by
      refine ⟨(r ^ 2 + 1) / 2, ?_⟩
      have hhq : 2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 := by
        obtain ⟨t, ht⟩ := hqo
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        rw [ht]; simp [h]
      have hhr : 2 * ((r ^ 2 + 1) / 2) = r ^ 2 + 1 := by
        obtain ⟨t, ht⟩ := hro
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        rw [ht]; simp [h]
      have h2 : 2 * ((q ^ 2 + 1) / 2) = 2 * (M * ((r ^ 2 + 1) / 2)) := by
        calc 2 * ((q ^ 2 + 1) / 2) = (r ^ 2 + r + 1) ^ 2 + 1 := by rw [hhq, hq_eq]
          _ = M * (r ^ 2 + 1) := by dsimp [M]; ring
          _ = M * (2 * ((r ^ 2 + 1) / 2)) := by rw [hhr]
          _ = 2 * (M * ((r ^ 2 + 1) / 2)) := by ring
      omega
    have hall_5_13 : ∀ s ∈ M.primeFactors, s = 5 ∨ s = 13 := by
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd_M := Nat.dvd_of_mem_primeFactors hs
      have hsm_q : s ∈ ((q ^ 2 + 1) / 2).primeFactors :=
        hsp.mem_primeFactors (hsd_M.trans hM_dvd_c4q)
          (by have := Nat.pow_le_pow_left hq23 2; omega)
      have hsm_Y : s ∈ (((r ^ 3) ^ 2 + 1) / 2).primeFactors := by
        rw [← hb3, ← hc4_eq]; exact hsm_q
      have hhr6 : 2 * (((r ^ 3) ^ 2 + 1) / 2) = r ^ 6 + 1 := by
        obtain ⟨t, ht⟩ := hro.pow (n := 3)
        have h : (2 * t + 1) ^ 2 + 1 = 2 * (2 * (t ^ 2 + t) + 1) := by ring
        have hp : (r ^ 3) ^ 2 = r ^ 6 := by ring
        rw [← hp, ht]; simp [h]
      have hsd_r6 : s ∣ r ^ 6 + 1 :=
        (Nat.dvd_of_mem_primeFactors hsm_Y).trans ⟨2, by rw [mul_comm, hhr6]⟩
      have hz_M : (s : ℤ) ∣ (r : ℤ) ^ 2 + 2 * r + 2 := by
        have : M = r ^ 2 + 2 * r + 2 := by dsimp [M]; ring
        exact_mod_cast (this ▸ hsd_M)
      have hz_r6 : (s : ℤ) ∣ (r : ℤ) ^ 6 + 1 := by exact_mod_cast hsd_r6
      have hz_65 : (s : ℤ) ∣ ((65 : ℕ) : ℤ) := by
        obtain ⟨u, hu⟩ := hz_M
        obtain ⟨v, hv⟩ := hz_r6
        refine ⟨(64 + (8 * (r : ℤ) + 7) * ((r : ℤ) ^ 4 - 2 * (r : ℤ) ^ 3 +
          2 * (r : ℤ) ^ 2 - 4)) * u - (8 * (r : ℤ) + 7) * v, ?_⟩
        push_cast
        linear_combination (64 + (8 * (r : ℤ) + 7) * ((r : ℤ) ^ 4 - 2 * (r : ℤ) ^ 3 +
          2 * (r : ℤ) ^ 2 - 4)) * hu - (8 * (r : ℤ) + 7) * hv
      have h65 : s ∣ 5 * 13 := Int.natCast_dvd_natCast.mp hz_65
      rcases hsp.dvd_mul.mp h65 with h5 | h13
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hsp (by decide)).mp h5)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hsp (by decide)).mp h13)
    obtain ⟨a, c, hac⟩ :=
      OMA.P_mo_134257_R1_H1_R1_H1.smooth_5_13_representation M hM_pos hall_5_13
    have hM_mod3 : M % 3 = 1 := by
      have : 3 ∣ r + 1 := ⟨(r + 1) / 3, by omega⟩
      obtain ⟨k, hk⟩ := this
      dsimp [M]; rw [hk]
      have : (3 * k) ^ 2 + 1 = 3 * (3 * k ^ 2) + 1 := by ring
      omega
    have hM_mod8 : M % 8 = 1 := by
      have : 8 ∣ r + 1 := ⟨(r + 1) / 8, by omega⟩
      obtain ⟨k, hk⟩ := this
      dsimp [M]; rw [hk]
      have : (8 * k) ^ 2 + 1 = 8 * (8 * k ^ 2) + 1 := by ring
      omega
    have h13_mod3 : ∀ n : ℕ, (13 ^ n) % 3 = 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have ha_even : Even a := by
      by_contra hao
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hao
      have h5_even_mod3 : ∀ j : ℕ, (5 ^ (2 * j)) % 3 = 1 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide
      have hbad : (5 ^ (2 * m + 1) * 13 ^ c) % 3 = 2 := by
        calc (5 ^ (2 * m + 1) * 13 ^ c) % 3
            = ((5 ^ (2 * m) * 5) % 3 * (13 ^ c % 3)) % 3 := by rw [pow_succ, Nat.mul_mod]
          _ = 2 := by rw [Nat.mul_mod (5 ^ (2 * m)), h5_even_mod3 m, h13_mod3 c]
      rw [hac] at hM_mod3
      omega
    obtain ⟨a0, rfl⟩ := ha_even
    have h25_mod8 : ∀ n : ℕ, (5 ^ (n + n)) % 8 = 1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        have : 5 ^ (n + 1 + (n + 1)) = 5 ^ (n + n) * 25 := by ring
        rw [this, Nat.mul_mod, ih]
    have hc_even : Even c := by
      by_contra hco
      obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hco
      have h13_even_mod8 : ∀ j : ℕ, (13 ^ (2 * j)) % 8 = 1 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide
      have hbad : (5 ^ (a0 + a0) * 13 ^ (2 * m + 1)) % 8 = 5 := by
        calc (5 ^ (a0 + a0) * 13 ^ (2 * m + 1)) % 8
            = ((5 ^ (a0 + a0) % 8) * ((13 ^ (2 * m) * 13) % 8)) % 8 := by
              rw [pow_succ, Nat.mul_mod]
          _ = 5 := by rw [h25_mod8 a0, Nat.mul_mod (13 ^ (2 * m)), h13_even_mod8 m]
      rw [hac] at hM_mod8
      omega
    obtain ⟨c0, rfl⟩ := hc_even
    let w := 5 ^ a0 * 13 ^ c0
    have hw_sq : M = w ^ 2 := by rw [hac]; dsimp [w]; ring
    have hw_gt : r + 1 < w := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      dsimp [M] at hw_sq
      omega
    have hw_ge : (r + 2) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by omega) 2
    dsimp [M] at hw_sq
    nlinarith
  have hb5 : 5 ≤ b := by omega
  exact ⟨hv2, hv3, hv5, hv7, hd_gcd, hd3, hd_ne4, hd_ne6, hd_eq3, hb5, hb_ne6,
    hqr1, hqr5, hqr7⟩
