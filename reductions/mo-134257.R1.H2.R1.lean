import OMAReductions.R_mo_134257_R1

/-!
# Structural Reduction of `mo-134257.R1.H2`

Decomposes proper odd prime powers `q = p ^ a` (`p = q.minFac`, `a ≥ 2`), eliminates `q < 25`
and `b ≤ 1`, and proves symmetric mod-`8` exclusions `(p ^ a) % 8 ∈ {1, 7}` and
`(r ^ b) % 8 ∈ {1, 7}` via `jacobiSym` quadratic reciprocity and `2`-adic order towers at index `4`.
Establishes exact primitive cyclotomic core factorizations `(Φ_m^*(x)).primeFactors = factors x m`
across `3 ≤ m ≤ 10` and non-squarefreeness at indices `4` and `8`, reducing `OMA.R_mo_134257_R1.H2`
to:
* `H1`: bidirectional `2 ^ (v_2 + 4)` Euler-reciprocity valuation locks, unconditional exclusion
  of mutual `p, r ≡ ±3 (mod 8)` bases across all `(a, b)`, bidirectional even-exponent mod-`24`
  locks, `{3, 5, 7}`-adic valuation locks, small-exponent exclusions (`a = 2 → 5 ≤ b ∧ b ≠ 6`,
  `b = 2 → Odd a ∧ 5 ≤ a`), and the sharp threshold `2209 ≤ p ^ a` (proved unconditionally in
  `proofs/mo-134257.R1.H2.R1.H1.lean`);
* `H2`: the even-exponent (`Even a`, `q = (p ^ (a / 2)) ^ 2 ≥ 2209`, `3 ≤ b`) cyclotomic core;
* `H3`: the odd-exponent (`Odd a`, `3 ≤ a`, `p ^ a ≥ 2209`, `p % 8 ∈ {1, 7}`) cyclotomic core.
-/

namespace OMA.R_mo_134257_R1_H2_R1

private lemma ppd_order {q n s : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ OMA.S_mo_134257.ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq), ← ZMod.natCast_eq_natCast_iff]
    simp [eq_comm]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private lemma indexFactors_spec {q m s : ℕ} (hq : 1 < q) (hm : 0 < m) :
    s ∈ (q ^ m - 1).primeFactors.filter (fun l => ∀ i ∈ Finset.Ico 1 m, ¬ l ∣ q ^ i - 1) ↔
      s ∈ OMA.S_mo_134257.ppd q m := by
  have hn := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq hm.ne')
  simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hn,
    Finset.mem_Ico, OMA.S_mo_134257.ppd, Set.mem_ofPred_eq]
  tauto

private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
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

private lemma order_two_pow {M : Type*} [Monoid M] (x : M) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ x ^ (2 ^ (k + 1)) = 1 ∧ x ^ (2 ^ k) ≠ 1 := by
  constructor
  · intro h
    obtain ⟨full, short⟩ := (orderOf_eq_iff (by positivity)).mp h
    exact ⟨full, short _ (by simp [pow_succ]) (by positivity)⟩
  · rintro ⟨full, short⟩
    exact orderOf_eq_prime_pow (p := 2) short full

private lemma ppd_four_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 4 ↔ s ∈ ((x ^ 2 + 1) / 2).primeFactors := by
  have ⟨hh, ho⟩ := half_spec hx
  rw [ppd_order hx.pos (by decide), Nat.mem_primeFactors_of_ne_zero ho.pos.ne']
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have criterion : orderOf (x : ZMod s) = 4 ↔
      (x : ZMod s) ^ 4 = 1 ∧ (x : ZMod s) ^ 2 ≠ 1 := order_two_pow _ 1
  rw [criterion]
  by_cases h2 : s = 2
  · subst s
    have hx1 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx1, ho.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm h2)⟩
    have hf : s ∣ (x ^ 2 + 1) / 2 ↔ s ∣ x ^ 2 + 1 := by
      conv_rhs => rw [← hh]
      rw [hs.dvd_mul, or_iff_right
        (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h))]
    rw [hf, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero]
    constructor
    · rintro ⟨h4, hsq⟩
      exact (sq_eq_one_iff.mp (by simpa only [← pow_mul] using h4)).resolve_left hsq
    · intro h
      have hf' : (x : ZMod s) ^ 4 = ((x : ZMod s) ^ 2) ^ 2 := by rw [← pow_mul]
      exact ⟨by rw [hf', h]; norm_num, h ▸ ZMod.neg_one_ne_one⟩

private lemma ppd_eight_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 8 ↔ s ∈ ((x ^ 4 + 1) / 2).primeFactors := by
  have hsq : OMA.S_mo_134257.ppd x 8 = OMA.S_mo_134257.ppd (x ^ 2) 4 := by
    ext t
    rw [ppd_order hx.pos (by decide), ppd_order (pow_pos hx.pos _) (by decide), Nat.cast_pow]
    refine and_congr_right fun _ => ?_
    change (orderOf (x : ZMod t) = 2 ^ (2 + 1)) ↔ orderOf ((x : ZMod t) ^ 2) = 2 ^ (1 + 1)
    rw [order_two_pow, order_two_pow]
    simp only [← pow_mul]
    rfl
  rw [hsq, ppd_four_iff hx.pow]
  have hp : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [hp]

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

private lemma orderOf_eq_prime_iff {G : Type*} [Monoid G] {a : G} {p : ℕ} (hp : p.Prime) :
    orderOf a = p ↔ a ^ p = 1 ∧ a ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro ho
    obtain ⟨hf, hs⟩ := (orderOf_eq_iff hp.pos).mp ho
    exact ⟨hf, by simpa using hs 1 hp.one_lt (by decide)⟩
  · rintro ⟨hf, hne⟩
    simpa using orderOf_eq_prime_pow (p := p) (n := 0) (by simpa using hne) (by simpa using hf)

private lemma ppd_three_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 3 ↔
      s ∈ ((x ^ 2 + x + 1) / Nat.gcd (x ^ 2 + x + 1) 3).primeFactors := by
  have h9 : ¬ 3 ^ 2 ∣ x ^ 2 + x + 1 := by
    have hfin : ∀ u : Fin 9, (u.1 ^ 2 + u.1 + 1) % 9 ≠ 0 := by decide
    intro hd
    have hmod : (x ^ 2 + x + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hm : x ≡ x % 9 [MOD 9] := (Nat.mod_modEq x 9).symm
    have heq : (x ^ 2 + x + 1) % 9 = ((x % 9) ^ 2 + (x % 9) + 1) % 9 :=
      ((hm.pow 2).add hm).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ hmod)
  rw [ppd_order hx (by decide), gcd_strip_primeFactors Nat.prime_three (by positivity) h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff Nat.prime_three, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h3, hne1⟩
    have hfac : ((x : ZMod s) - 1) * ((x : ZMod s) ^ 2 + x + 1) = 0 := by linear_combination h3
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
    exact hne1 (hf.symm.trans h3)
  · rintro ⟨h0, hne3⟩
    have h3 : (x : ZMod s) ^ 3 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h3, fun hx1 => ?_⟩
    rw [hx1] at h0; norm_num at h0
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 s).mp h0))

private lemma ppd_five_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 5 ↔
      s ∈ ((x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        Nat.gcd (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) 5).primeFactors := by
  have h25 : ¬ 5 ^ 2 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
    intro hd
    have hd5 : 5 ∣ x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := dvd_trans ⟨5, by ring⟩ hd
    have hfin : ∀ u : Fin 5, (u.1 ^ 4 + u.1 ^ 3 + u.1 ^ 2 + u.1 + 1) % 5 = 0 → u.1 = 1 := by
      decide
    have hm : x ≡ x % 5 [MOD 5] := (Nat.mod_modEq x 5).symm
    have heq : (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 5 =
        ((x % 5) ^ 4 + (x % 5) ^ 3 + (x % 5) ^ 2 + (x % 5) + 1) % 5 :=
      ((((hm.pow 4).add (hm.pow 3)).add (hm.pow 2)).add hm).add rfl
    have hx5 : x % 5 = 1 :=
      hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd5)
    obtain ⟨k, hk⟩ : ∃ k, x = 5 * k + 1 := ⟨x / 5, by omega⟩
    have hexp : x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
        25 * (25 * k ^ 4 + 25 * k ^ 3 + 10 * k ^ 2 + 2 * k) + 5 := by rw [hk]; ring
    omega
  rw [ppd_order hx (by decide), gcd_strip_primeFactors (by decide) (by positivity) h25]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff (by decide : Nat.Prime 5), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h5, hne1⟩
    have hfac : ((x : ZMod s) - 1) *
        ((x : ZMod s) ^ 4 + (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h5
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 5) ^ 5 = x := ZMod.pow_card (x : ZMod 5)
    exact hne1 (hf.symm.trans h5)
  · rintro ⟨h0, hne5⟩
    have h5 : (x : ZMod s) ^ 5 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h5, fun hx1 => ?_⟩
    rw [hx1] at h0; norm_num at h0
    exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 5 s).mp h0))

private lemma ppd_seven_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 7 ↔
      s ∈ ((x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        Nat.gcd (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) 7).primeFactors := by
  have h49 : ¬ 7 ^ 2 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
    intro hd
    have hd7 : 7 ∣ x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := dvd_trans ⟨7, by ring⟩ hd
    have hfin : ∀ u : Fin 7,
        (u.1 ^ 6 + u.1 ^ 5 + u.1 ^ 4 + u.1 ^ 3 + u.1 ^ 2 + u.1 + 1) % 7 = 0 → u.1 = 1 := by decide
    have hm : x ≡ x % 7 [MOD 7] := (Nat.mod_modEq x 7).symm
    have heq : (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) % 7 =
        ((x % 7) ^ 6 + (x % 7) ^ 5 + (x % 7) ^ 4 + (x % 7) ^ 3 +
          (x % 7) ^ 2 + (x % 7) + 1) % 7 :=
      ((((((hm.pow 6).add (hm.pow 5)).add (hm.pow 4)).add (hm.pow 3)).add
        (hm.pow 2)).add hm).add rfl
    have hx7 : x % 7 = 1 :=
      hfin ⟨x % 7, Nat.mod_lt x (by decide)⟩ (heq ▸ Nat.mod_eq_zero_of_dvd hd7)
    obtain ⟨k, hk⟩ : ∃ k, x = 7 * k + 1 := ⟨x / 7, by omega⟩
    have hexp : x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 =
        49 * (2401 * k ^ 6 + 2401 * k ^ 5 + 1029 * k ^ 4 + 245 * k ^ 3 +
          35 * k ^ 2 + 3 * k) + 7 := by rw [hk]; ring
    omega
  rw [ppd_order hx (by decide), gcd_strip_primeFactors (by decide) (by positivity) h49]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [orderOf_eq_prime_iff (by decide : Nat.Prime 7), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨h7, hne1⟩
    have hfac : ((x : ZMod s) - 1) * ((x : ZMod s) ^ 6 + (x : ZMod s) ^ 5 +
        (x : ZMod s) ^ 4 + (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h7
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 7) ^ 7 = x := ZMod.pow_card (x : ZMod 7)
    exact hne1 (hf.symm.trans h7)
  · rintro ⟨h0, hne7⟩
    have h7 : (x : ZMod s) ^ 7 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h7, fun hx1 => ?_⟩
    rw [hx1] at h0; norm_num at h0
    exact hne7 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 7 s).mp h0))

private lemma ppd_nine_iff {x s : ℕ} (hx : 0 < x) :
    s ∈ OMA.S_mo_134257.ppd x 9 ↔
      s ∈ ((x ^ 6 + x ^ 3 + 1) / Nat.gcd (x ^ 6 + x ^ 3 + 1) 3).primeFactors := by
  have h9 : ¬ 3 ^ 2 ∣ x ^ 6 + x ^ 3 + 1 := by
    have hfin : ∀ u : Fin 9, (u.1 ^ 6 + u.1 ^ 3 + 1) % 9 ≠ 0 := by decide
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have hm : x ≡ x % 9 [MOD 9] := (Nat.mod_modEq x 9).symm
    have heq : (x ^ 6 + x ^ 3 + 1) % 9 = ((x % 9) ^ 6 + (x % 9) ^ 3 + 1) % 9 :=
      ((hm.pow 6).add (hm.pow 3)).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ hmod)
  rw [ppd_order hx (by decide), gcd_strip_primeFactors Nat.prime_three (by positivity) h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  have hpow9 : orderOf (x : ZMod s) = 9 ↔ (x : ZMod s) ^ 9 = 1 ∧ (x : ZMod s) ^ 3 ≠ 1 := by
    constructor
    · intro ho
      obtain ⟨hfull, hshort⟩ := (orderOf_eq_iff (by decide : 0 < 9)).mp ho
      exact ⟨hfull, hshort 3 (by decide) (by decide)⟩
    · rintro ⟨hfull, hshort⟩
      exact orderOf_eq_prime_pow (p := 3) (n := 1) hshort hfull
  rw [hpow9, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨hfull, hne⟩
    have hfac : ((x : ZMod s) ^ 3 - 1) * ((x : ZMod s) ^ 6 + (x : ZMod s) ^ 3 + 1) = 0 := by
      linear_combination hfull
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf3 : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
    have hf9 : (x : ZMod 3) ^ 9 = (x : ZMod 3) ^ 3 := by
      have : (x : ZMod 3) ^ 9 = ((x : ZMod 3) ^ 3) ^ 3 := by ring
      rw [this, hf3, hf3]
    exact hne (hf9.symm.trans hfull)
  · rintro ⟨h0, hne3⟩
    have hfull : (x : ZMod s) ^ 9 = 1 := by linear_combination ((x : ZMod s) ^ 3 - 1) * h0
    refine ⟨hfull, fun hx3 => ?_⟩
    have h3zero : (3 : ZMod s) = 0 := by
      have h6 : (x : ZMod s) ^ 6 = ((x : ZMod s) ^ 3) ^ 2 := by ring
      rw [h6, hx3] at h0; norm_num at h0; exact h0
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 s).mp h3zero))

private lemma orderOf_eq_two_mul_prime {G : Type*} [Monoid G] {a : G} {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    orderOf a = 2 * p ↔ a ^ (2 * p) = 1 ∧ a ^ p ≠ 1 ∧ a ^ 2 ≠ 1 := by
  constructor
  · intro ho
    obtain ⟨hf, hs⟩ := (orderOf_eq_iff (by positivity)).mp ho
    exact ⟨hf, hs p (by omega) (by omega), hs 2 (by omega) (by omega)⟩
  · rintro ⟨hf, hnp, hn2⟩
    have hdvd : orderOf a ∣ 2 * p := orderOf_dvd_iff_pow_eq_one.mpr hf
    have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd (by positivity)
    by_cases hcop : Nat.Coprime (orderOf a) p
    · exact False.elim (hn2 (orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right hdvd)))
    · obtain ⟨k, hk⟩ := hp.dvd_iff_not_coprime.mpr (fun hc => hcop hc.symm)
      have hk_dvd : k ∣ 2 :=
        Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [hk, mul_comm] using hdvd)
      have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk_dvd
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp at hk
        omega
      · interval_cases k
        · rw [mul_one] at hk
          exact False.elim (hnp (hk ▸ pow_orderOf_eq_one a))
        · rw [hk, mul_comm]

private lemma ppd_six_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 6 ↔
      s ∈ ((x ^ 2 - x + 1) / Nat.gcd (x ^ 2 - x + 1) 3).primeFactors := by
  have hx2 : x ≤ x ^ 2 := by nlinarith [hx.pos]
  have hc6_odd : Odd (x ^ 2 - x + 1) := by
    obtain ⟨k, rfl⟩ := hx
    refine ⟨2 * k ^ 2 + k, ?_⟩
    zify [show 2 * k + 1 ≤ (2 * k + 1) ^ 2 by nlinarith]; ring
  have h9 : ¬ 3 ^ 2 ∣ x ^ 2 - x + 1 := by
    intro hd
    have hzdvd : (9 : ℤ) ∣ (x : ℤ) ^ 2 - x + 1 := by
      have : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      exact this ▸ Int.natCast_dvd_natCast.mpr hd
    have hfin : ∀ u : Fin 9, ((u.1 : ℤ) ^ 2 - u.1 + 1) % 9 ≠ 0 := by decide
    have hm : (x : ℤ) ≡ ((x % 9 : ℕ) : ℤ) [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-(x / 9 : ℕ), ?_⟩
      have := Nat.mod_add_div x 9; omega
    have heq : ((x : ℤ) ^ 2 - x + 1) % 9 =
        (((x % 9 : ℕ) : ℤ) ^ 2 - (x % 9 : ℕ) + 1) % 9 := ((hm.pow 2).sub hm).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hzdvd)
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors Nat.prime_three hc6_odd.pos h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (6 : ℕ) = 2 * 3 by rfl, orderOf_eq_two_mul_prime Nat.prime_three (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx; push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc6_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 2 - x + 1 ↔ ((x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast]
      have hcast : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      rw [hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
    rw [hdvd_iff]
    constructor
    · rintro ⟨h6, hn3, hn2⟩
      have h3neg : (x : ZMod s) ^ 3 = -1 :=
        (sq_eq_one_iff.mp (by simpa only [← pow_mul, mul_comm 2 3] using h6)).resolve_left hn3
      have hxn1 : (x : ZMod s) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
      have hfac : ((x : ZMod s) + 1) * ((x : ZMod s) ^ 2 - x + 1) = 0 := by
        have : (x : ZMod s) ^ 3 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h3neg
        linear_combination this
      have h0 := (mul_eq_zero.mp hfac).resolve_left (fun h => hxn1 (eq_neg_iff_add_eq_zero.mpr h))
      refine ⟨h0, ?_⟩
      rintro rfl
      have hf : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
      exact hxn1 (hf.symm.trans h3neg)
    · rintro ⟨h0, hne3⟩
      have h3neg : (x : ZMod s) ^ 3 = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        linear_combination ((x : ZMod s) + 1) * h0
      have h6 : (x : ZMod s) ^ (2 * 3) = 1 := by rw [mul_comm, pow_mul, h3neg]; norm_num
      have hn3 : (x : ZMod s) ^ 3 ≠ 1 := h3neg ▸ ZMod.neg_one_ne_one
      refine ⟨h6, hn3, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn3; exact hn3 rfl
      · rw [hxn1] at h0; norm_num at h0
        exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
          ((ZMod.natCast_eq_zero_iff 3 s).mp h0))

private lemma ppd_ten_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 10 ↔
      s ∈ ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) /
        Nat.gcd (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) 5).primeFactors := by
  have hx2 : x ≤ x ^ 2 := by nlinarith [hx.pos]
  have hx4 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx.pos (by decide)
  have hcast10 : ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1 : ℕ) : ℤ) =
      (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 := by
    have hsub2 : x ≤ x ^ 4 - x ^ 3 + x ^ 2 := by omega
    zify [hx4, hsub2]
  have hc10_odd : Odd (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) := by
    obtain ⟨k, rfl⟩ := hx
    have hsub_a : (2 * k + 1) ^ 3 ≤ (2 * k + 1) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    have hsub_b : 2 * k + 1 ≤ (2 * k + 1) ^ 4 - (2 * k + 1) ^ 3 + (2 * k + 1) ^ 2 := by
      have : 2 * k + 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
      omega
    refine ⟨8 * k ^ 4 + 12 * k ^ 3 + 8 * k ^ 2 + 2 * k, ?_⟩
    zify [hsub_a, hsub_b]; ring
  have h25 : ¬ 5 ^ 2 ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    intro hd
    have hd5 : (5 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      dvd_trans ⟨5, by ring⟩ (hcast10 ▸ Int.natCast_dvd_natCast.mpr hd)
    have hfin : ∀ u : Fin 5,
        ((u.1 : ℤ) ^ 4 - (u.1 : ℤ) ^ 3 + (u.1 : ℤ) ^ 2 - u.1 + 1) % 5 = 0 → u.1 = 4 := by decide
    have hm : (x : ℤ) ≡ ((x % 5 : ℕ) : ℤ) [ZMOD 5] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-(x / 5 : ℕ), ?_⟩
      have := Nat.mod_add_div x 5; omega
    have heq := ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
    have hx5 : x % 5 = 4 :=
      hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hd5)
    obtain ⟨k, hk⟩ : ∃ k, x = 5 * k + 4 := ⟨x / 5, by omega⟩
    have hexp : (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 =
        25 * (25 * (k : ℤ) ^ 4 + 75 * (k : ℤ) ^ 3 + 85 * (k : ℤ) ^ 2 + 43 * k + 8) + 5 := by
      rw [hk]; push_cast; ring
    have hzdvd : (25 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      hcast10 ▸ Int.natCast_dvd_natCast.mpr hd
    rw [hexp] at hzdvd; omega
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors (by decide) hc10_odd.pos h25]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (10 : ℕ) = 2 * 5 by rfl, orderOf_eq_two_mul_prime (by decide) (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx; push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc10_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ↔
        ((x : ZMod s) ^ 4 - (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast, hcast10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rfl
    rw [hdvd_iff]
    constructor
    · rintro ⟨h10, hn5, hn2⟩
      have h5neg : (x : ZMod s) ^ 5 = -1 :=
        (sq_eq_one_iff.mp (by simpa only [← pow_mul, mul_comm 2 5] using h10)).resolve_left hn5
      have hxn1 : (x : ZMod s) ≠ -1 := fun h => hn2 (by rw [h]; norm_num)
      have hfac : ((x : ZMod s) + 1) *
          ((x : ZMod s) ^ 4 - (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 - x + 1) = 0 := by
        have : (x : ZMod s) ^ 5 + 1 = 0 := eq_neg_iff_add_eq_zero.mp h5neg
        linear_combination this
      have h0 := (mul_eq_zero.mp hfac).resolve_left (fun h => hxn1 (eq_neg_iff_add_eq_zero.mpr h))
      refine ⟨h0, ?_⟩
      rintro rfl
      have hf : (x : ZMod 5) ^ 5 = x := ZMod.pow_card (x : ZMod 5)
      exact hxn1 (hf.symm.trans h5neg)
    · rintro ⟨h0, hne5⟩
      have h5neg : (x : ZMod s) ^ 5 = -1 := by
        apply eq_neg_iff_add_eq_zero.mpr
        linear_combination ((x : ZMod s) + 1) * h0
      have h10 : (x : ZMod s) ^ (2 * 5) = 1 := by rw [mul_comm, pow_mul, h5neg]; norm_num
      have hn5 : (x : ZMod s) ^ 5 ≠ 1 := h5neg ▸ ZMod.neg_one_ne_one
      refine ⟨h10, hn5, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn5; exact hn5 rfl
      · rw [hxn1] at h0; norm_num at h0
        exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp
          ((ZMod.natCast_eq_zero_iff 5 s).mp h0))

private lemma jacobiSym_eq_two_of_dvd_sq_add_one {x s : ℕ} (hs : s.Prime) (hso : Odd s)
    (hdvd : s ∣ x ^ 2 + 1) : jacobiSym (x : ℤ) s = jacobiSym 2 s := by
  have hzdvd : (s : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hdvd
  have hmod : ((x + 1 : ℤ) ^ 2) % s = (2 * (x : ℤ)) % s := by
    apply Int.ModEq.eq; rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hzdvd
    refine ⟨-k, ?_⟩; linear_combination -hk
  have hcop : Int.gcd (x + 1 : ℤ) s = 1 := by
    have hnc : ¬ s ∣ x + 1 := fun h1 => by
      have hz1 : (s : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast h1
      have hz2 : (s : ℤ) ∣ ((2 : ℕ) : ℤ) := by
        obtain ⟨a, ha⟩ := hzdvd; obtain ⟨c, hc⟩ := hz1
        refine ⟨a - c * ((x : ℤ) - 1), ?_⟩
        push_cast; linear_combination ha - ((x : ℤ) - 1) * hc
      have hd2 : s ∣ 2 := Int.natCast_dvd_natCast.mp hz2
      have hs_eq2 : s = 2 := by have := Nat.le_of_dvd (by decide) hd2; have := hs.two_le; omega
      exact hso.not_two_dvd_nat (hs_eq2 ▸ dvd_rfl)
    change Int.gcd ((x + 1 : ℕ) : ℤ) (s : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact (hs.coprime_iff_not_dvd.mpr hnc).symm
  have hmul : jacobiSym 2 s * jacobiSym (x : ℤ) s = 1 := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mod_left' hmod]
    exact jacobiSym.sq_one' hcop
  have hcop2 : Int.gcd 2 s = 1 := by
    change Int.gcd ((2 : ℕ) : ℤ) (s : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hso.not_two_dvd_nat
  rcases jacobiSym.eq_one_or_neg_one (b := s) hcop2 with h2 | h2 <;> (rw [h2] at hmul; omega)

private lemma prime_mod_four_of_dvd_sq_add_one {x s : ℕ} (hs : s.Prime) (hso : Odd s)
    (hdvd : s ∣ x ^ 2 + 1) : s % 4 = 1 := by
  have : Fact s.Prime := ⟨hs⟩
  have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
  have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hne2)⟩
  have hz : (x : ZMod s) ^ 2 = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    have : ((x ^ 2 + 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ s).mpr hdvd
    push_cast at this; exact this
  have ho4 : orderOf (x : ZMod s) = 4 := by
    have crit : orderOf (x : ZMod s) = 4 ↔ (x : ZMod s) ^ 4 = 1 ∧ (x : ZMod s) ^ 2 ≠ 1 :=
      order_two_pow _ 1
    rw [crit]
    have h4 : (x : ZMod s) ^ 4 = ((x : ZMod s) ^ 2) ^ 2 := by ring
    exact ⟨by rw [h4, hz]; norm_num, hz ▸ ZMod.neg_one_ne_one⟩
  have hx0 : (x : ZMod s) ≠ 0 := fun h => by simp [h] at hz
  have hdvd4 : 4 ∣ s - 1 := ho4 ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have := hs.two_le
  omega

private lemma jacobiSym_eq_jacobiSym_two_of_primeFactors (m : ℕ) :
    ∀ N : ℕ, Odd N → (∀ s ∈ N.primeFactors, jacobiSym (s : ℤ) m = jacobiSym 2 s) →
      jacobiSym (N : ℤ) m = jacobiSym 2 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNo hall
    by_cases h1 : N = 1
    · subst h1; simp
    · let s := N.minFac
      have hs_prime : s.Prime := Nat.minFac_prime h1
      have hs_dvd : s ∣ N := Nat.minFac_dvd N
      have hk_mul : s * (N / s) = N := Nat.mul_div_cancel' hs_dvd
      have hs_mem : s ∈ N.primeFactors := hs_prime.mem_primeFactors hs_dvd hNo.pos.ne'
      let k := N / s
      have hk_odd : Odd k := by
        by_contra hno
        obtain ⟨u, hu⟩ := Nat.not_odd_iff_even.mp hno
        apply hNo.not_two_dvd_nat
        refine ⟨s * u, ?_⟩
        calc N = s * k := hk_mul.symm
          _ = s * (u + u) := by rw [hu]
          _ = 2 * (s * u) := by ring
      have hk_lt : k < N := Nat.div_lt_self hNo.pos hs_prime.one_lt
      have hk_all : ∀ t ∈ k.primeFactors, jacobiSym (t : ℤ) m = jacobiSym 2 t := fun t ht =>
        hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
          ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hk_mul]⟩) hNo.pos.ne')
      conv_lhs => rw [← hk_mul, Nat.cast_mul, jacobiSym.mul_left, hall s hs_mem,
        ih k hk_lt hk_odd hk_all]
      rw [← jacobiSym.mul_right' 2 hs_prime.pos.ne' hk_odd.pos.ne', hk_mul]

private lemma mod_eight_of_partner {p a Y : ℕ} (hp : Odd p) (hY : Odd Y) (ha : 0 < a)
    (hp_dvd : p ∣ Y - 1)
    (hsame4 : (((p ^ a) ^ 2 + 1) / 2).primeFactors = ((Y ^ 2 + 1) / 2).primeFactors) :
    Y % 8 = 1 ∨ Y % 8 = 7 := by
  have ⟨hhX, hoX⟩ := half_spec (hp.pow (n := a))
  have ⟨hhY, hoY⟩ := half_spec hY
  have hAY_mod8 : ((Y ^ 2 + 1) / 2) % 8 = 1 := by
    by_cases hae : Even a
    · obtain ⟨k, rfl⟩ := hae
      have hs8 : ∀ s ∈ ((Y ^ 2 + 1) / 2).primeFactors, s % 8 = 1 := by
        intro s hs
        rw [← hsame4] at hs
        have hsp := Nat.prime_of_mem_primeFactors hs
        have hsd_half := Nat.dvd_of_mem_primeFactors hs
        have : Fact s.Prime := ⟨hsp⟩
        have hso : Odd s := hsp.odd_of_ne_two
          (fun e => hoX.not_two_dvd_nat (by rw [e] at hsd_half; exact hsd_half))
        have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
        have : Fact (2 < s) := ⟨lt_of_le_of_ne hsp.two_le (Ne.symm hne2)⟩
        have hsd : s ∣ (p ^ k) ^ 4 + 1 := by
          have hp4 : (p ^ (k + k)) ^ 2 + 1 = (p ^ k) ^ 4 + 1 := by ring
          exact hp4 ▸ hsd_half.trans ⟨2, by rw [mul_comm, hhX]⟩
        have hz : ((p : ZMod s) ^ k) ^ 4 = -1 := by
          apply eq_neg_iff_add_eq_zero.mpr
          have h0 : (((p ^ k) ^ 4 + 1 : ℕ) : ZMod s) = 0 :=
            (ZMod.natCast_eq_zero_iff _ s).mpr hsd
          push_cast at h0; exact h0
        have ho8 : orderOf ((p : ZMod s) ^ k) = 8 := by
          have crit : orderOf ((p : ZMod s) ^ k) = 8 ↔
              ((p : ZMod s) ^ k) ^ 8 = 1 ∧ ((p : ZMod s) ^ k) ^ 4 ≠ 1 := order_two_pow _ 2
          rw [crit]
          have h8 : ((p : ZMod s) ^ k) ^ 8 = (((p : ZMod s) ^ k) ^ 4) ^ 2 := by ring
          exact ⟨by rw [h8, hz]; norm_num, hz ▸ ZMod.neg_one_ne_one⟩
        have hx0 : ((p : ZMod s) ^ k) ≠ 0 := fun h => by simp [h] at hz
        have hd8 : 8 ∣ s - 1 := ho8 ▸ ZMod.orderOf_dvd_card_sub_one hx0
        have := hsp.two_le; omega
      have hmod1 : ∀ N : ℕ, 0 < N → (∀ s ∈ N.primeFactors, s % 8 = 1) → N % 8 = 1 := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ih =>
          intro hNp hall
          by_cases h1 : N = 1
          · simp [h1]
          · let s := N.minFac
            have hsp := Nat.minFac_prime h1
            have hsd := Nat.minFac_dvd N
            have hmul := Nat.mul_div_cancel' hsd
            have hsm := hsp.mem_primeFactors hsd hNp.ne'
            have hkp : 0 < N / s := Nat.div_pos (Nat.le_of_dvd hNp hsd) hsp.pos
            have hlt : N / s < N := Nat.div_lt_self hNp hsp.one_lt
            have hkall : ∀ t ∈ (N / s).primeFactors, t % 8 = 1 := fun t ht =>
              hall t ((Nat.prime_of_mem_primeFactors ht).mem_primeFactors
                ((Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hmul]⟩) hNp.ne')
            rw [← hmul, Nat.mul_mod, hall s hsm, ih (N / s) hlt hkp hkall]
      exact hmod1 _ hoY.pos hs8
    · have hao : Odd a := Nat.not_even_iff_odd.mp hae
      have hAY_j : jacobiSym (((Y ^ 2 + 1) / 2 : ℕ) : ℤ) p = jacobiSym 2 ((Y ^ 2 + 1) / 2) := by
        apply jacobiSym_eq_jacobiSym_two_of_primeFactors p ((Y ^ 2 + 1) / 2) hoY
        intro s hs
        rw [← hsame4] at hs
        have hsp := Nat.prime_of_mem_primeFactors hs
        have hsd_half := Nat.dvd_of_mem_primeFactors hs
        have hso : Odd s := hsp.odd_of_ne_two
          (fun e => hoX.not_two_dvd_nat (by rw [e] at hsd_half; exact hsd_half))
        have hsdX : s ∣ (p ^ a) ^ 2 + 1 := hsd_half.trans ⟨2, by rw [mul_comm, hhX]⟩
        have hs4 : s % 4 = 1 := prime_mod_four_of_dvd_sq_add_one hsp hso hsdX
        have hjp_pow : jacobiSym ((p ^ a : ℕ) : ℤ) s = jacobiSym 2 s :=
          jacobiSym_eq_two_of_dvd_sq_add_one hsp hso hsdX
        rw [Nat.cast_pow, jacobiSym.pow_left] at hjp_pow
        have hcop_ps : Int.gcd (p : ℤ) s = 1 := by
          have hnd : ¬ s ∣ p := fun hd => by
            have hpa_dvd : s ∣ (p ^ a) ^ 2 := by
              have : (p ^ a) ^ 2 = p ^ (a * 2) := by rw [← pow_mul]
              rw [this]
              exact hd.trans (dvd_pow_self p (by omega))
            exact hsp.not_dvd_one ((Nat.dvd_add_iff_right hpa_dvd).mpr hsdX)
          rw [Int.gcd_natCast_natCast]
          exact (hsp.coprime_iff_not_dvd.mpr hnd).symm
        have hjp : jacobiSym (p : ℤ) s = jacobiSym 2 s := by
          rcases jacobiSym.eq_one_or_neg_one (b := s) hcop_ps with h1 | hn1
          · rw [h1, one_pow] at hjp_pow; exact h1.trans hjp_pow
          · rw [hn1, hao.neg_one_pow] at hjp_pow; exact hn1.trans hjp_pow
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hs4 hp, hjp]
      have hAY_mod_p : (((Y ^ 2 + 1) / 2 : ℕ) : ℤ) % p = 1 % p := by
        obtain ⟨k, hk⟩ := hp_dvd
        have hYk : Y = p * k + 1 := by have := hY.pos; omega
        have hkeven : Even k := by
          by_contra hko
          have hkodd := Nat.not_even_iff_odd.mp hko
          have : Even (p * k + 1) := (hp.mul hkodd).add_odd odd_one
          exact hY.not_two_dvd_nat (even_iff_two_dvd.mp (hYk ▸ this))
        obtain ⟨u, rfl⟩ := hkeven
        have hcalc : (Y ^ 2 + 1) / 2 = p * (p * (2 * u ^ 2) + 2 * u) + 1 := by
          have h2 : 2 * ((Y ^ 2 + 1) / 2) = 2 * (p * (p * (2 * u ^ 2) + 2 * u) + 1) := by
            rw [hhY, hYk]; ring
          omega
        rw [hcalc]; push_cast; rw [add_comm, Int.add_mul_emod_self_left]
      have hAY_one : jacobiSym 2 ((Y ^ 2 + 1) / 2) = 1 := by
        rw [← hAY_j, jacobiSym.mod_left' hAY_mod_p, jacobiSym.one_left]
      have hmr := jacobiSym.mod_right 2 hoY
      change jacobiSym 2 ((Y ^ 2 + 1) / 2) = jacobiSym 2 (((Y ^ 2 + 1) / 2) % 8) at hmr
      rw [hAY_one] at hmr
      have hsq4 : ((Y ^ 2 + 1) / 2) % 4 = 1 := by
        obtain ⟨t, ht⟩ := hY
        have h2 : 2 * ((Y ^ 2 + 1) / 2) = 4 * (t * (t + 1)) + 2 := by rw [hhY, ht]; ring
        obtain ⟨m, hm⟩ := Nat.even_mul_succ_self t
        omega
      have h15 : ((Y ^ 2 + 1) / 2) % 8 = 1 ∨ ((Y ^ 2 + 1) / 2) % 8 = 5 := by omega
      rcases h15 with h1 | h5
      · exact h1
      · rw [h5] at hmr
        have hbad : jacobiSym 2 5 = -1 := by rw [jacobiSym.at_two (by decide)]; rfl
        omega
  obtain ⟨t, rfl⟩ := hY
  have h2 : 2 * (((2 * t + 1) ^ 2 + 1) / 2) = 4 * t * (t + 1) + 2 := by rw [hhY]; ring
  have ht4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases ht4 with ht | ht | ht | ht
  · left; omega
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, t = 4 * c + 1 := ⟨t / 4, by omega⟩
    have hsub : 4 * (4 * c + 1) * (4 * c + 1 + 1) + 2 = 16 * (4 * c ^ 2 + 3 * c) + 10 := by ring
    omega
  · exfalso
    obtain ⟨c, rfl⟩ : ∃ c, t = 4 * c + 2 := ⟨t / 4, by omega⟩
    have hsub : 4 * (4 * c + 2) * (4 * c + 2 + 1) + 2 = 16 * (4 * c ^ 2 + 5 * c + 1) + 10 := by
      ring
    omega
  · right; omega

private lemma not_squarefree_of_primeFactors_eq_of_lt {A B : ℕ} (hA : 0 < A) (hlt : A < B)
    (hsame : A.primeFactors = B.primeFactors) : ¬ Squarefree B := by
  intro hsq
  have hprod : ∏ p ∈ B.primeFactors, p = B := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hsame] at hprod
  have hdvd : B ∣ A := hprod ▸ Nat.prod_primeFactors_dvd A
  exact absurd (Nat.le_of_dvd hA hdvd) (by omega)

/-- Bidirectional `2 ^ (v_2 + 4)` Euler-reciprocity valuation locks, exclusion of mutual
`p, r ≡ ±3 (mod 8)` bases, even-exponent mod-`24` locks, `{3, 5, 7}`-adic valuation locks,
small-exponent exclusions (`a = 2`, `b = 2`), and sharp threshold `2209 ≤ p ^ a`. -/
def H1 : Prop := ∀ p a r b : ℕ, p.Prime → r.Prime → Odd p → Odd r →
  2 ≤ a → 2 ≤ b → 25 ≤ p ^ a → r ∣ p ^ a - 1 → p ^ a < r ^ b → p ∣ r ^ b - 1 →
  ((p ^ a) % 8 = 1 ∨ (p ^ a) % 8 = 7) → ((r ^ b) % 8 = 1 ∨ (r ^ b) % 8 = 7) →
  let c (m x : ℕ) := match m with
    | 3 => (x ^ 2 + x + 1) / (x ^ 2 + x + 1).gcd 3
    | 4 => (x ^ 2 + 1) / 2
    | 5 => (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / (x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 5
    | 6 => (x ^ 2 - x + 1) / (x ^ 2 - x + 1).gcd 3
    | 7 => (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 7
    | 8 => (x ^ 4 + 1) / 2
    | _ => (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1).gcd 5
  (c 3 (p ^ a)).primeFactors = (c 3 (r ^ b)).primeFactors →
  (c 4 (p ^ a)).primeFactors = (c 4 (r ^ b)).primeFactors →
  (c 5 (p ^ a)).primeFactors = (c 5 (r ^ b)).primeFactors →
  (c 6 (p ^ a)).primeFactors = (c 6 (r ^ b)).primeFactors →
  (c 7 (p ^ a)).primeFactors = (c 7 (r ^ b)).primeFactors →
  (c 8 (p ^ a)).primeFactors = (c 8 (r ^ b)).primeFactors →
  (c 10 (p ^ a)).primeFactors = (c 10 (r ^ b)).primeFactors →
  2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1 ∧
    2 ^ (padicValNat 2 a + 4) ∣ (r ^ b) ^ 2 - 1 ∧
    ¬ ((p % 8 = 3 ∨ p % 8 = 5) ∧ (r % 8 = 3 ∨ r % 8 = 5)) ∧
    (Even a → (r ^ b) % 24 = 1 ∨ (r ^ b) % 24 = 9 ∨ (r ^ b) % 24 = 23) ∧
    (Even b → (p ^ a) % 24 = 1 ∨ (p ^ a) % 24 = 9 ∨ (p ^ a) % 24 = 23) ∧
    (p ≠ 3 → 3 ^ (padicValNat 3 b + 1) ∣ (p ^ a) ^ 2 - 1) ∧
    (r ≠ 3 → 3 ^ (padicValNat 3 a + 1) ∣ (r ^ b) ^ 2 - 1) ∧
    (p ≠ 5 → 5 ^ (padicValNat 5 b + 1) ∣ (p ^ a) ^ 4 - 1) ∧
    (r ≠ 5 → 5 ^ (padicValNat 5 a + 1) ∣ (r ^ b) ^ 4 - 1) ∧
    (p ≠ 7 → 7 ^ (padicValNat 7 b + 1) ∣ (p ^ a) ^ 6 - 1) ∧
    (r ≠ 7 → 7 ^ (padicValNat 7 a + 1) ∣ (r ^ b) ^ 6 - 1) ∧
    (a = 2 → r < p ∧ 3 ≤ orderOf (r : ZMod p) ∧ 5 ≤ b ∧ b ≠ 6) ∧
    (b = 2 → p < r ∧ Odd a ∧ 5 ≤ a ∧ 5 ≤ orderOf (p : ZMod r)) ∧
    2209 ≤ p ^ a

/-- Simultaneous cyclotomic radical core for even-exponent proper prime powers `Even a`
(`q = (p ^ (a / 2)) ^ 2 ≥ 2209`, `3 ≤ b`, `(r ^ b) % 24 ∈ {1, 9, 23}`). -/
def H2 : Prop := ∀ p a r b : ℕ, p.Prime → r.Prime → Odd p → Odd r →
  Even a → 2 ≤ a → 3 ≤ b → 2209 ≤ p ^ a →
  r ∣ p ^ a - 1 → p ^ a < r ^ b → p ∣ r ^ b - 1 →
  ¬ ((p % 8 = 3 ∨ p % 8 = 5) ∧ (r % 8 = 3 ∨ r % 8 = 5)) →
  ((r ^ b) % 24 = 1 ∨ (r ^ b) % 24 = 9 ∨ (r ^ b) % 24 = 23) →
  (a = 2 → r < p ∧ 3 ≤ orderOf (r : ZMod p) ∧ 5 ≤ b ∧ b ≠ 6) →
  2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1 →
  2 ^ (padicValNat 2 a + 4) ∣ (r ^ b) ^ 2 - 1 →
  (p ≠ 3 → 3 ^ (padicValNat 3 b + 1) ∣ (p ^ a) ^ 2 - 1) →
  (r ≠ 3 → 3 ^ (padicValNat 3 a + 1) ∣ (r ^ b) ^ 2 - 1) →
  (p ≠ 5 → 5 ^ (padicValNat 5 b + 1) ∣ (p ^ a) ^ 4 - 1) →
  (r ≠ 5 → 5 ^ (padicValNat 5 a + 1) ∣ (r ^ b) ^ 4 - 1) →
  (p ≠ 7 → 7 ^ (padicValNat 7 b + 1) ∣ (p ^ a) ^ 6 - 1) →
  (r ≠ 7 → 7 ^ (padicValNat 7 a + 1) ∣ (r ^ b) ^ 6 - 1) →
  let c (m x : ℕ) := match m with
    | 3 => (x ^ 2 + x + 1) / (x ^ 2 + x + 1).gcd 3
    | 4 => (x ^ 2 + 1) / 2
    | 5 => (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / (x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 5
    | 6 => (x ^ 2 - x + 1) / (x ^ 2 - x + 1).gcd 3
    | 7 => (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 7
    | 8 => (x ^ 4 + 1) / 2
    | 9 => (x ^ 6 + x ^ 3 + 1) / (x ^ 6 + x ^ 3 + 1).gcd 3
    | _ => (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1).gcd 5
  ¬ Squarefree (c 4 (r ^ b)) → ¬ Squarefree (c 8 (r ^ b)) →
  ¬ ((c 3 (p ^ a)).primeFactors = (c 3 (r ^ b)).primeFactors ∧
    (c 4 (p ^ a)).primeFactors = (c 4 (r ^ b)).primeFactors ∧
    (c 5 (p ^ a)).primeFactors = (c 5 (r ^ b)).primeFactors ∧
    (c 6 (p ^ a)).primeFactors = (c 6 (r ^ b)).primeFactors ∧
    (c 7 (p ^ a)).primeFactors = (c 7 (r ^ b)).primeFactors ∧
    (c 8 (p ^ a)).primeFactors = (c 8 (r ^ b)).primeFactors ∧
    (c 9 (p ^ a)).primeFactors = (c 9 (r ^ b)).primeFactors ∧
    (c 10 (p ^ a)).primeFactors = (c 10 (r ^ b)).primeFactors)

/-- Simultaneous cyclotomic radical core for odd-exponent proper prime powers `Odd a`
(`3 ≤ a`, `p ^ a ≥ 2209`, `p % 8 ∈ {1, 7}`, `(r ^ b) % 8 ∈ {1, 7}`). -/
def H3 : Prop := ∀ p a r b : ℕ, p.Prime → r.Prime → Odd p → Odd r →
  Odd a → 3 ≤ a → 2 ≤ b → 2209 ≤ p ^ a →
  (p % 8 = 1 ∨ p % 8 = 7) → ((r ^ b) % 8 = 1 ∨ (r ^ b) % 8 = 7) →
  r ∣ p ^ a - 1 → p ^ a < r ^ b → p ∣ r ^ b - 1 →
  (Even b → (p ^ a) % 24 = 1 ∨ (p ^ a) % 24 = 9 ∨ (p ^ a) % 24 = 23) →
  (b = 2 → p < r ∧ 5 ≤ a ∧ 5 ≤ orderOf (p : ZMod r)) →
  2 ^ (padicValNat 2 b + 4) ∣ (p ^ a) ^ 2 - 1 →
  16 ∣ (r ^ b) ^ 2 - 1 →
  (p ≠ 3 → 3 ^ (padicValNat 3 b + 1) ∣ (p ^ a) ^ 2 - 1) →
  (r ≠ 3 → 3 ^ (padicValNat 3 a + 1) ∣ (r ^ b) ^ 2 - 1) →
  (p ≠ 5 → 5 ^ (padicValNat 5 b + 1) ∣ (p ^ a) ^ 4 - 1) →
  (r ≠ 5 → 5 ^ (padicValNat 5 a + 1) ∣ (r ^ b) ^ 4 - 1) →
  (p ≠ 7 → 7 ^ (padicValNat 7 b + 1) ∣ (p ^ a) ^ 6 - 1) →
  (r ≠ 7 → 7 ^ (padicValNat 7 a + 1) ∣ (r ^ b) ^ 6 - 1) →
  let c (m x : ℕ) := match m with
    | 3 => (x ^ 2 + x + 1) / (x ^ 2 + x + 1).gcd 3
    | 4 => (x ^ 2 + 1) / 2
    | 5 => (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / (x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 5
    | 6 => (x ^ 2 - x + 1) / (x ^ 2 - x + 1).gcd 3
    | 7 => (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
        (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 7
    | 8 => (x ^ 4 + 1) / 2
    | 9 => (x ^ 6 + x ^ 3 + 1) / (x ^ 6 + x ^ 3 + 1).gcd 3
    | _ => (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1).gcd 5
  ¬ Squarefree (c 4 (r ^ b)) → ¬ Squarefree (c 8 (r ^ b)) →
  ¬ ((c 3 (p ^ a)).primeFactors = (c 3 (r ^ b)).primeFactors ∧
    (c 4 (p ^ a)).primeFactors = (c 4 (r ^ b)).primeFactors ∧
    (c 5 (p ^ a)).primeFactors = (c 5 (r ^ b)).primeFactors ∧
    (c 6 (p ^ a)).primeFactors = (c 6 (r ^ b)).primeFactors ∧
    (c 7 (p ^ a)).primeFactors = (c 7 (r ^ b)).primeFactors ∧
    (c 8 (p ^ a)).primeFactors = (c 8 (r ^ b)).primeFactors ∧
    (c 9 (p ^ a)).primeFactors = (c 9 (r ^ b)).primeFactors ∧
    (c 10 (p ^ a)).primeFactors = (c 10 (r ^ b)).primeFactors)

theorem main : H1 → H2 → H3 → OMA.R_mo_134257_R1.H2 := by
  intro h1 h2 h3 q hq_pp hq_np hqo r hrm hro ord L b factors _hL2 hlt hmin_dvd
  have hfac_def : ∀ x m,
      factors x m =
        (x ^ m - 1).primeFactors.filter (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ x ^ i - 1) :=
    fun _ _ => rfl
  clear_value ord L b factors
  by_contra! hsame_all
  -- Decompose proper odd prime power q = p ^ a with p = q.minFac and 2 ≤ a
  obtain ⟨p, a, hp_prime', ha_pos, hq_eq_rev⟩ := hq_pp
  have hpp : p.Prime := hp_prime'.nat_prime
  have hmin_eq : q.minFac = p := by
    rw [← hq_eq_rev]
    exact hpp.pow_minFac ha_pos.ne'
  have ha2 : 2 ≤ a := by
    by_contra! h1
    have ha1 : a = 1 := by omega
    rw [ha1, pow_one] at hq_eq_rev
    exact hq_np (hq_eq_rev ▸ hpp)
  have hp_dvd_rb : p ∣ r ^ b - 1 := hmin_eq ▸ hmin_dvd
  have hq_eq : q = p ^ a := hq_eq_rev.symm
  subst hq_eq
  have hpo : Odd p := by
    rcases hpp.eq_two_or_odd' with rfl | hpo'
    · exact False.elim (hqo.not_two_dvd_nat (dvd_pow_self 2 ha_pos.ne'))
    · exact hpo'
  have hp3 : 3 ≤ p := by have := hpp.two_le; have := hpo.not_two_dvd_nat; omega
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
  have hr_dvd : r ∣ p ^ a - 1 := Nat.dvd_of_mem_primeFactors hrm
  have hr3 : 3 ≤ r := by have := hrp.two_le; have := hro.not_two_dvd_nat; omega
  have hq9_le : 9 ≤ p ^ a := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ a := Nat.pow_le_pow_right hpp.pos ha2
  have h2r_le : 2 * r + 1 ≤ p ^ a := by
    obtain ⟨k, hk⟩ := hr_dvd
    have hk0 : k ≠ 0 := by intro h0; simp [h0] at hk; omega
    have hke : Even k := by
      by_contra hko
      have hkodd := Nat.not_even_iff_odd.mp hko
      have : Odd (p ^ a - 1) := hk ▸ hro.mul hkodd
      obtain ⟨u, hu⟩ := hqo
      exact (Nat.not_odd_iff_even.mpr ⟨u, by omega⟩) this
    obtain ⟨u, rfl⟩ := hke
    have : r * 2 ≤ r * (u + u) := Nat.mul_le_mul_left r (by omega)
    omega
  have hq25 : 25 ≤ p ^ a := by
    by_contra! hlt25
    have hcases : p = 3 ∧ a = 2 := by
      have hp_lt5 : p < 5 := by
        by_contra! hp5
        have : 25 ≤ p ^ 2 := by nlinarith
        have : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hpp.pos ha2
        omega
      have hp_eq3 : p = 3 := by obtain ⟨k, hk⟩ := hpo; omega
      subst hp_eq3
      have ha_lt3 : a < 3 := by
        by_contra! ha3
        have h27 : 27 ≤ 3 ^ a := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha3
        omega
      exact ⟨rfl, by omega⟩
    rcases hcases with ⟨rfl, rfl⟩
    have hd8 : r ∣ 2 ^ 3 := by simpa using hr_dvd
    have hd2 : r ∣ 2 := hrp.dvd_of_dvd_pow hd8
    exact hro.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd2 ▸ dvd_rfl)
  have hb_pos : 0 < b := by
    by_contra! hb0
    have hz : b = 0 := Nat.eq_zero_of_le_zero hb0
    have : p ^ a < 1 := by simpa [hz] using hlt
    omega
  have hb2 : 2 ≤ b := by
    by_contra! hb1
    have hb_eq1 : b = 1 := by omega
    have : p ^ a < r := by simpa [hb_eq1] using hlt
    omega
  have hppd (m : ℕ) (hm3 : 3 ≤ m) (hm10 : m ≤ 10) :
      OMA.S_mo_134257.ppd (p ^ a) m = OMA.S_mo_134257.ppd (r ^ b) m := by
    have hmem : m ∈ Finset.Icc 3 10 := Finset.mem_Icc.mpr ⟨hm3, hm10⟩
    have hf := hsame_all m hmem
    rw [hfac_def (p ^ a) m, hfac_def (r ^ b) m] at hf
    ext s
    rw [← indexFactors_spec (by omega : 1 < p ^ a) (by omega),
      ← indexFactors_spec (by omega : 1 < r ^ b) (by omega), hf]
  have hc3_eq : (((p ^ a) ^ 2 + p ^ a + 1) / Nat.gcd ((p ^ a) ^ 2 + p ^ a + 1) 3).primeFactors =
      (((r ^ b) ^ 2 + r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 + r ^ b + 1) 3).primeFactors := by
    ext s; rw [← ppd_three_iff hqo.pos, ← ppd_three_iff (pow_pos hro.pos b),
      hppd 3 (by decide) (by decide)]
  have hc4_eq : (((p ^ a) ^ 2 + 1) / 2).primeFactors = (((r ^ b) ^ 2 + 1) / 2).primeFactors := by
    ext s; rw [← ppd_four_iff hqo, ← ppd_four_iff (hro.pow (n := b)),
      hppd 4 (by decide) (by decide)]
  have hc5_eq : (((p ^ a) ^ 4 + (p ^ a) ^ 3 + (p ^ a) ^ 2 + p ^ a + 1) /
        Nat.gcd ((p ^ a) ^ 4 + (p ^ a) ^ 3 + (p ^ a) ^ 2 + p ^ a + 1) 5).primeFactors =
      (((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) 5).primeFactors := by
    ext s; rw [← ppd_five_iff hqo.pos, ← ppd_five_iff (pow_pos hro.pos b),
      hppd 5 (by decide) (by decide)]
  have hc6_eq : (((p ^ a) ^ 2 - p ^ a + 1) / Nat.gcd ((p ^ a) ^ 2 - p ^ a + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors := by
    ext s; rw [← ppd_six_iff hqo, ← ppd_six_iff (hro.pow (n := b)),
      hppd 6 (by decide) (by decide)]
  have hc7_eq : (((p ^ a) ^ 6 + (p ^ a) ^ 5 + (p ^ a) ^ 4 +
          (p ^ a) ^ 3 + (p ^ a) ^ 2 + p ^ a + 1) /
        Nat.gcd ((p ^ a) ^ 6 + (p ^ a) ^ 5 + (p ^ a) ^ 4 +
          (p ^ a) ^ 3 + (p ^ a) ^ 2 + p ^ a + 1) 7).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 +
          (r ^ b) ^ 2 + r ^ b + 1) 7).primeFactors := by
    ext s; rw [← ppd_seven_iff hqo.pos, ← ppd_seven_iff (pow_pos hro.pos b),
      hppd 7 (by decide) (by decide)]
  have hc8_eq : (((p ^ a) ^ 4 + 1) / 2).primeFactors = (((r ^ b) ^ 4 + 1) / 2).primeFactors := by
    ext s; rw [← ppd_eight_iff hqo, ← ppd_eight_iff (hro.pow (n := b)),
      hppd 8 (by decide) (by decide)]
  have hc9_eq : (((p ^ a) ^ 6 + (p ^ a) ^ 3 + 1) /
        Nat.gcd ((p ^ a) ^ 6 + (p ^ a) ^ 3 + 1) 3).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 3 + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 3 + 1) 3).primeFactors := by
    ext s; rw [← ppd_nine_iff hqo.pos, ← ppd_nine_iff (pow_pos hro.pos b),
      hppd 9 (by decide) (by decide)]
  have hc10_eq : (((p ^ a) ^ 4 - (p ^ a) ^ 3 + (p ^ a) ^ 2 - p ^ a + 1) /
        Nat.gcd ((p ^ a) ^ 4 - (p ^ a) ^ 3 + (p ^ a) ^ 2 - p ^ a + 1) 5).primeFactors =
      (((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) 5).primeFactors := by
    ext s; rw [← ppd_ten_iff hqo, ← ppd_ten_iff (hro.pow (n := b)),
      hppd 10 (by decide) (by decide)]
  -- Symmetric mod-8 exclusions on both p^a and r^b
  have hY8 : (r ^ b) % 8 = 1 ∨ (r ^ b) % 8 = 7 :=
    mod_eight_of_partner hpo (hro.pow (n := b)) ha_pos hp_dvd_rb hc4_eq
  have hX8 : (p ^ a) % 8 = 1 ∨ (p ^ a) % 8 = 7 :=
    mod_eight_of_partner hro hqo hb_pos hr_dvd hc4_eq.symm
  -- Non-squarefreeness at indices 4 and 8
  have hlt4 : ((p ^ a) ^ 2 + 1) / 2 < ((r ^ b) ^ 2 + 1) / 2 := by
    have ⟨hhX, _⟩ := half_spec hqo
    have ⟨hhY, _⟩ := half_spec (hro.pow (n := b))
    have hsq_lt : (p ^ a) ^ 2 < (r ^ b) ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hlt8 : ((p ^ a) ^ 4 + 1) / 2 < ((r ^ b) ^ 4 + 1) / 2 := by
    have ⟨hhX, _⟩ := half_four_spec hqo
    have ⟨hhY, _⟩ := half_four_spec (hro.pow (n := b))
    have h4_lt : (p ^ a) ^ 4 < (r ^ b) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  have hns4 := not_squarefree_of_primeFactors_eq_of_lt (half_spec hqo).2.pos hlt4 hc4_eq
  have hns8 := not_squarefree_of_primeFactors_eq_of_lt (half_four_spec hqo).2.pos hlt8 hc8_eq
  -- Invoke H1 for bidirectional valuation, mod-24, order, small-exponent, and q ≥ 2209 locks
  obtain ⟨hv2_p, hv2_r, hmut8, hmod24_r, hmod24_p, hv3_p, hv3_r, hv5_p, hv5_r, hv7_p, hv7_r,
      ha2_excl, hb2_excl, hq2209⟩ :=
    h1 p a r b hpp hrp hpo hro ha2 hb2 hq25 hr_dvd hlt hp_dvd_rb hX8 hY8
      hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  by_cases hae : Even a
  · have hb3 : 3 ≤ b := by
      have hb_ne2 : b ≠ 2 := fun he2 =>
        (Nat.not_odd_iff_even.mpr hae) (hb2_excl he2).2.1
      omega
    exact h2 p a r b hpp hrp hpo hro hae ha2 hb3 hq2209 hr_dvd hlt hp_dvd_rb hmut8
      (hmod24_r hae) ha2_excl hv2_p hv2_r hv3_p hv3_r hv5_p hv5_r hv7_p hv7_r hns4 hns8
      ⟨hc3_eq, hc4_eq, hc5_eq, hc6_eq, hc7_eq, hc8_eq, hc9_eq, hc10_eq⟩
  · have hao : Odd a := Nat.not_even_iff_odd.mp hae
    have ha3 : 3 ≤ a := by obtain ⟨k, hk⟩ := hao; omega
    have hp8 : p % 8 = 1 ∨ p % 8 = 7 := by
      obtain ⟨m, rfl⟩ := hao
      have hp2_mod8 : ∀ k : ℕ, ((p ^ 2) ^ k) % 8 = 1 := by
        have hp_sq8 : (p ^ 2) % 8 = 1 := by
          obtain ⟨t, rfl⟩ := hpo
          have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
          obtain ⟨c, hc⟩ := Nat.even_mul_succ_self t
          omega
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_sq8]
      have hpa_mod8 : (p ^ (2 * m + 1)) % 8 = p % 8 := by
        have hp_split : p ^ (2 * m + 1) = (p ^ 2) ^ m * p := by ring
        rw [hp_split, Nat.mul_mod, hp2_mod8 m, one_mul, Nat.mod_mod]
      rwa [hpa_mod8] at hX8
    have h16_r : 16 ∣ (r ^ b) ^ 2 - 1 :=
      (Nat.pow_dvd_pow 2 (show 4 ≤ padicValNat 2 a + 4 by omega)).trans hv2_r
    have hb2_odd : b = 2 → p < r ∧ 5 ≤ a ∧ 5 ≤ orderOf (p : ZMod r) := fun he2 => by
      obtain ⟨hpr, _, ha5, ho5⟩ := hb2_excl he2
      exact ⟨hpr, ha5, ho5⟩
    exact h3 p a r b hpp hrp hpo hro hao ha3 hb2 hq2209 hp8 hY8 hr_dvd hlt hp_dvd_rb
      hmod24_p hb2_odd hv2_p h16_r hv3_p hv3_r hv5_p hv5_r hv7_p hv7_r hns4 hns8
      ⟨hc3_eq, hc4_eq, hc5_eq, hc6_eq, hc7_eq, hc8_eq, hc9_eq, hc10_eq⟩

end OMA.R_mo_134257_R1_H2_R1
