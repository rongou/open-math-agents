import OMAReductions.R_mo_134257_R1

/-!
# Structural Reduction of `mo-134257.R1.H1`

Unconditionally eliminates `¬ 4 ∣ L q`, `q < 23`, all primes `q ≡ 3, 5 (mod 8)` (half of all
primes by Dirichlet density), and odd exponents `b` whenever `r ≡ 3, 5 (mod 8)` via `jacobiSym 2`
and quadratic reciprocity at index `4`. Establishes exact primitive cyclotomic core
Factorizations `(Φ_m^*(x)).primeFactors = factors x m` and simultaneous non-squarefreeness
`¬ Squarefree (Φ_m^*(r ^ b))` across all eight indices `3 ≤ m ≤ 10` reduce `OMA.R_mo_134257_R1.H1`
to:
* `H1`: `{2, 3, 5, 7}`-adic valuation locks on `b`, multiplicative order exclusions at `q`,
  elimination of small exponents `b ≤ 6` (`b ≠ 5`), and quadratic reciprocity congruence locks
  (proved unconditionally in `proofs/mo-134257.R1.H1.R1.H1.lean`);
* `H2`: the odd-exponent `b ≥ 5` simultaneous cyclotomic radical core (`q, r ≡ ±1 (mod 8)`);
* `H3`: the even-exponent `b ≥ 8` simultaneous cyclotomic radical core (`5 ≤ ord_q(r) ≠ 6`).
-/

namespace OMA.R_mo_134257_R1_H1_R1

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

private lemma orderAt_eq (r : ℕ) {s : ℕ} (hs : s.Prime) :
    (let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
     if h : D.Nonempty then D.min' h else 0) = orderOf (r : ZMod s) := by
  have : Fact s.Prime := ⟨hs⟩
  let D := (s - 1).divisors.filter (fun d => (r : ZMod s) ^ d = 1)
  change (if h : D.Nonempty then D.min' h else 0) = _
  by_cases hz : (r : ZMod s) = 0
  · have he : ¬ D.Nonempty := by
      rintro ⟨d, hd⟩
      obtain ⟨hdvd, hone⟩ := Finset.mem_filter.mp hd
      simp [hz, zero_pow (Nat.pos_of_mem_divisors hdvd).ne'] at hone
    rw [dif_neg he, hz, orderOf_zero]
  · have hm : orderOf (r : ZMod s) ∈ D := Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨ZMod.orderOf_dvd_card_sub_one hz, Nat.sub_ne_zero_of_lt hs.one_lt⟩,
          pow_orderOf_eq_one _⟩
    have hD : D.Nonempty := ⟨_, hm⟩
    rw [dif_pos hD]
    obtain ⟨hd, hone⟩ := Finset.mem_filter.mp (Finset.min'_mem D hD)
    exact le_antisymm (Finset.min'_le _ _ hm)
      (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) (orderOf_dvd_iff_pow_eq_one.mpr hone))

private lemma half_spec {q : ℕ} (hq : Odd q) :
    2 * ((q ^ 2 + 1) / 2) = q ^ 2 + 1 ∧ Odd ((q ^ 2 + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hq
  have h : (2 * k + 1) ^ 2 + 1 = 2 * (2 * (k ^ 2 + k) + 1) := by ring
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
    have hnp : ¬ p ∣ N := fun h => by
      have : p ∣ Nat.gcd N p := Nat.dvd_gcd h dvd_rfl
      rw [hg1] at this
      exact hp.not_dvd_one this
    exact ⟨fun hd => ⟨hd, fun e => hnp (e ▸ hd)⟩, fun ⟨hd, _⟩ => hd⟩
  · rw [hgp]
    have hmul : p * (N / p) = N := Nat.mul_div_cancel' (hgp ▸ hg_dvd)
    have hnp_q : ¬ p ∣ N / p := fun hd => by
      obtain ⟨k, hk⟩ := hd
      apply hnot_sq
      refine ⟨k, ?_⟩
      calc N = p * (N / p) := hmul.symm
        _ = p * (p * k) := by rw [hk]
        _ = p ^ 2 * k := by ring
    constructor
    · intro hd
      exact ⟨hd.trans ⟨p, by rw [mul_comm, hmul]⟩, fun e => hnp_q (e ▸ hd)⟩
    · rintro ⟨hd, hne⟩
      have hcop : Nat.Coprime s p :=
        (hs.coprime_iff_not_dvd).mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hs hp).mp h))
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
    have hfac : ((x : ZMod s) - 1) * ((x : ZMod s) ^ 2 + x + 1) = 0 := by
      linear_combination h3
    have h0 : (x : ZMod s) ^ 2 + x + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    refine ⟨h0, ?_⟩
    rintro rfl
    have hf : (x : ZMod 3) ^ 3 = x := ZMod.pow_card (x : ZMod 3)
    exact hne1 (hf.symm.trans h3)
  · rintro ⟨h0, hne3⟩
    have h3 : (x : ZMod s) ^ 3 = 1 := by linear_combination ((x : ZMod s) - 1) * h0
    refine ⟨h3, fun hx1 => ?_⟩
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h0
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd)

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
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 5 := (ZMod.natCast_eq_zero_iff 5 s).mp h0
    exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd)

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
          35 * k ^ 2 + 3 * k) + 7 := by
      rw [hk]; ring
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
    rw [hx1] at h0
    norm_num at h0
    have hdvd : s ∣ 7 := (ZMod.natCast_eq_zero_iff 7 s).mp h0
    exact hne7 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd)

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
      rw [h6, hx3] at h0
      norm_num at h0
      exact h0
    have hdvd : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h3zero
    exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd)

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
    · have hd2 : orderOf a ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
      exact False.elim (hn2 (orderOf_dvd_iff_pow_eq_one.mp hd2))
    · have hp_dvd : p ∣ orderOf a := hp.dvd_iff_not_coprime.mpr (fun hc => hcop hc.symm)
      obtain ⟨k, hk⟩ := hp_dvd
      have hk_dvd : k ∣ 2 := by
        have : p * k ∣ p * 2 := by simpa [hk, mul_comm] using hdvd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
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
  have hx1 : 1 ≤ x := hx.pos
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hc6_odd : Odd (x ^ 2 - x + 1) := by
    obtain ⟨k, rfl⟩ := hx
    have heq : (2 * k + 1) ^ 2 - (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + k) + 1 := by
      zify [show 2 * k + 1 ≤ (2 * k + 1) ^ 2 by nlinarith]
      ring
    exact ⟨2 * k ^ 2 + k, heq⟩
  have h9 : ¬ 3 ^ 2 ∣ x ^ 2 - x + 1 := by
    intro hd
    have hzdvd : (9 : ℤ) ∣ (x : ℤ) ^ 2 - x + 1 := by
      have : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      exact this ▸ Int.natCast_dvd_natCast.mpr hd
    have hfin : ∀ u : Fin 9, ((u.1 : ℤ) ^ 2 - u.1 + 1) % 9 ≠ 0 := by decide
    have hm : (x : ℤ) ≡ ((x % 9 : ℕ) : ℤ) [ZMOD 9] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(x / 9 : ℕ), ?_⟩
      have := Nat.mod_add_div x 9
      omega
    have heq : ((x : ℤ) ^ 2 - x + 1) % 9 =
        (((x % 9 : ℕ) : ℤ) ^ 2 - (x % 9 : ℕ) + 1) % 9 :=
      ((hm.pow 2).sub hm).add rfl
    exact hfin ⟨x % 9, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hzdvd)
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors Nat.prime_three hc6_odd.pos h9]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (6 : ℕ) = 2 * 3 by rfl, orderOf_eq_two_mul_prime Nat.prime_three (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc6_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 2 - x + 1 ↔ ((x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast]
      have hcast : ((x ^ 2 - x + 1 : ℕ) : ℤ) = (x : ℤ) ^ 2 - x + 1 := by zify [hx2]
      rw [hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rfl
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
      have h6 : (x : ZMod s) ^ (2 * 3) = 1 := by
        rw [mul_comm, pow_mul, h3neg]
        norm_num
      have hn3 : (x : ZMod s) ^ 3 ≠ 1 := h3neg ▸ ZMod.neg_one_ne_one
      refine ⟨h6, hn3, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn3
        exact hn3 rfl
      · rw [hxn1] at h0
        norm_num at h0
        have hdvd3 : s ∣ 3 := (ZMod.natCast_eq_zero_iff 3 s).mp h0
        exact hne3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp hdvd3)

private lemma ppd_ten_iff {x s : ℕ} (hx : Odd x) :
    s ∈ OMA.S_mo_134257.ppd x 10 ↔
      s ∈ ((x ^ 4 - x ^ 3 + x ^ 2 - x + 1) /
        Nat.gcd (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) 5).primeFactors := by
  have hx2 : x ≤ x ^ 2 := by nlinarith [hx.pos]
  have hx4 : x ^ 3 ≤ x ^ 4 := by
    have : 1 ≤ x := hx.pos
    exact Nat.pow_le_pow_right hx.pos (by decide)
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
    zify [hsub_a, hsub_b]
    ring
  have h25 : ¬ 5 ^ 2 ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    intro hd
    have hd5 : (5 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      dvd_trans ⟨5, by ring⟩ (hcast10 ▸ Int.natCast_dvd_natCast.mpr hd)
    have hfin : ∀ u : Fin 5,
        ((u.1 : ℤ) ^ 4 - (u.1 : ℤ) ^ 3 + (u.1 : ℤ) ^ 2 - u.1 + 1) % 5 = 0 → u.1 = 4 := by decide
    have hm : (x : ℤ) ≡ ((x % 5 : ℕ) : ℤ) [ZMOD 5] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(x / 5 : ℕ), ?_⟩
      have := Nat.mod_add_div x 5
      omega
    have heq : ((x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1) % 5 =
        (((x % 5 : ℕ) : ℤ) ^ 4 - ((x % 5 : ℕ) : ℤ) ^ 3 +
          ((x % 5 : ℕ) : ℤ) ^ 2 - (x % 5 : ℕ) + 1) % 5 :=
      ((((hm.pow 4).sub (hm.pow 3)).add (hm.pow 2)).sub hm).add (Int.ModEq.refl 1)
    have hx5 : x % 5 = 4 :=
      hfin ⟨x % 5, Nat.mod_lt x (by decide)⟩ (heq ▸ Int.emod_eq_zero_of_dvd hd5)
    obtain ⟨k, hk⟩ : ∃ k, x = 5 * k + 4 := ⟨x / 5, by omega⟩
    have hexp : (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 =
        25 * (25 * (k : ℤ) ^ 4 + 75 * (k : ℤ) ^ 3 + 85 * (k : ℤ) ^ 2 + 43 * k + 8) + 5 := by
      rw [hk]; push_cast; ring
    have hzdvd : (25 : ℤ) ∣ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - x + 1 :=
      hcast10 ▸ Int.natCast_dvd_natCast.mpr hd
    rw [hexp] at hzdvd
    omega
  rw [ppd_order hx.pos (by decide), gcd_strip_primeFactors (by decide) hc10_odd.pos h25]
  refine and_congr_right fun hs => ?_
  have : Fact s.Prime := ⟨hs⟩
  rw [show (10 : ℕ) = 2 * 5 by rfl, orderOf_eq_two_mul_prime (by decide) (by decide)]
  by_cases hs2 : s = 2
  · subst hs2
    have hx_z2 : (x : ZMod 2) = 1 := by
      obtain ⟨k, rfl⟩ := hx
      push_cast
      have hz : (2 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 2 2).mpr dvd_rfl
      rw [hz, zero_mul, zero_add]
    simp [hx_z2, hc10_odd.not_two_dvd_nat]
  · have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hs2)⟩
    have hdvd_iff : s ∣ x ^ 4 - x ^ 3 + x ^ 2 - x + 1 ↔
        ((x : ZMod s) ^ 4 - (x : ZMod s) ^ 3 + (x : ZMod s) ^ 2 - x + 1) = 0 := by
      rw [← Int.natCast_dvd_natCast, hcast10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rfl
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
      have h10 : (x : ZMod s) ^ (2 * 5) = 1 := by
        rw [mul_comm, pow_mul, h5neg]
        norm_num
      have hn5 : (x : ZMod s) ^ 5 ≠ 1 := h5neg ▸ ZMod.neg_one_ne_one
      refine ⟨h10, hn5, fun h2 => ?_⟩
      rcases sq_eq_one_iff.mp h2 with hx1 | hxn1
      · rw [hx1, one_pow] at hn5
        exact hn5 rfl
      · rw [hxn1] at h0
        norm_num at h0
        have hdvd5 : s ∣ 5 := (ZMod.natCast_eq_zero_iff 5 s).mp h0
        exact hne5 ((Nat.prime_dvd_prime_iff_eq hs (by decide)).mp hdvd5)

private lemma jacobiSym_eq_two_of_dvd_sq_add_one {x s : ℕ} (hs : s.Prime) (hso : Odd s)
    (hdvd : s ∣ x ^ 2 + 1) : jacobiSym (x : ℤ) s = jacobiSym 2 s := by
  have hzdvd : (s : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hdvd
  have hmod : ((x + 1 : ℤ) ^ 2) % s = (2 * (x : ℤ)) % s := by
    apply Int.ModEq.eq
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hzdvd
    refine ⟨-k, ?_⟩
    linear_combination -hk
  have hcop : Int.gcd (x + 1 : ℤ) s = 1 := by
    have hnc : ¬ s ∣ x + 1 := by
      intro h1
      have hz1 : (s : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast h1
      have hz2 : (s : ℤ) ∣ ((2 : ℕ) : ℤ) := by
        obtain ⟨a, ha⟩ := hzdvd
        obtain ⟨c, hc⟩ := hz1
        refine ⟨a - c * ((x : ℤ) - 1), ?_⟩
        push_cast
        linear_combination ha - ((x : ℤ) - 1) * hc
      have hd2 : s ∣ 2 := Int.natCast_dvd_natCast.mp hz2
      have hs_le2 : s ≤ 2 := Nat.le_of_dvd (by decide) hd2
      have hs_ge2 := hs.two_le
      have hs_eq2 : s = 2 := by omega
      exact hso.not_two_dvd_nat (hs_eq2 ▸ dvd_rfl)
    change Int.gcd ((x + 1 : ℕ) : ℤ) (s : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact (hs.coprime_iff_not_dvd.mpr hnc).symm
  have hsq1 : jacobiSym ((x + 1 : ℤ) ^ 2) s = 1 := jacobiSym.sq_one' hcop
  have hmul : jacobiSym 2 s * jacobiSym (x : ℤ) s = 1 := by
    rw [← jacobiSym.mul_left, ← jacobiSym.mod_left' hmod]
    exact hsq1
  have hcop2 : Int.gcd 2 s = 1 := by
    change Int.gcd ((2 : ℕ) : ℤ) (s : ℤ) = 1
    rw [Int.gcd_natCast_natCast]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hso.not_two_dvd_nat
  rcases jacobiSym.eq_one_or_neg_one (b := s) hcop2 with h2 | h2
  · rw [h2] at hmul; omega
  · rw [h2] at hmul; omega

private lemma prime_mod_four_of_dvd_sq_add_one {x s : ℕ} (hs : s.Prime) (hso : Odd s)
    (hdvd : s ∣ x ^ 2 + 1) : s % 4 = 1 := by
  have : Fact s.Prime := ⟨hs⟩
  have hne2 : s ≠ 2 := fun e => hso.not_two_dvd_nat (e ▸ dvd_rfl)
  have : Fact (2 < s) := ⟨lt_of_le_of_ne hs.two_le (Ne.symm hne2)⟩
  have hz : (x : ZMod s) ^ 2 = -1 := by
    apply eq_neg_iff_add_eq_zero.mpr
    have : ((x ^ 2 + 1 : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ s).mpr hdvd
    push_cast at this
    exact this
  have ho4 : orderOf (x : ZMod s) = 4 := by
    have crit : orderOf (x : ZMod s) = 4 ↔ (x : ZMod s) ^ 4 = 1 ∧ (x : ZMod s) ^ 2 ≠ 1 :=
      order_two_pow _ 1
    rw [crit]
    have h4 : (x : ZMod s) ^ 4 = ((x : ZMod s) ^ 2) ^ 2 := by ring
    exact ⟨by rw [h4, hz]; norm_num, hz ▸ ZMod.neg_one_ne_one⟩
  have hx0 : (x : ZMod s) ≠ 0 := fun h => by simp [h] at hz
  have hdvd4 : 4 ∣ s - 1 := ho4 ▸ ZMod.orderOf_dvd_card_sub_one hx0
  have hs1 := hs.two_le
  omega

private lemma jacobiSym_eq_jacobiSym_two_of_primeFactors (m : ℕ) :
    ∀ N : ℕ, Odd N → (∀ s ∈ N.primeFactors, jacobiSym (s : ℤ) m = jacobiSym 2 s) →
      jacobiSym (N : ℤ) m = jacobiSym 2 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNo hall
    by_cases h1 : N = 1
    · subst h1
      simp
    · have hgt1 : 1 < N := by have := hNo.pos; omega
      let s := N.minFac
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
      have hk_all : ∀ t ∈ k.primeFactors, jacobiSym (t : ℤ) m = jacobiSym 2 t := by
        intro t ht
        have ht_prime := Nat.prime_of_mem_primeFactors ht
        have ht_dvd := (Nat.dvd_of_mem_primeFactors ht).trans ⟨s, by rw [mul_comm, hk_mul]⟩
        exact hall t (ht_prime.mem_primeFactors ht_dvd hNo.pos.ne')
      have ihk := ih k hk_lt hk_odd hk_all
      conv_lhs => rw [← hk_mul, Nat.cast_mul, jacobiSym.mul_left, hall s hs_mem, ihk]
      rw [← jacobiSym.mul_right' 2 hs_prime.pos.ne' hk_odd.pos.ne', hk_mul]

private lemma q_mod_eight_and_r_parity {q r b : ℕ} (hq : Odd q) (hr : Odd r) (hb : 0 < b)
    (hr_dvd : r ∣ q - 1) (hq_dvd : q ∣ r ^ b - 1)
    (hsame4 : ((q ^ 2 + 1) / 2).primeFactors = (((r ^ b) ^ 2 + 1) / 2).primeFactors) :
    (q % 8 = 1 ∨ q % 8 = 7) ∧ ((r % 8 = 3 ∨ r % 8 = 5) → Even b) := by
  have ⟨hhq, hoq⟩ := half_spec hq
  have ⟨hhr, hor⟩ := half_spec (hr.pow (n := b))
  -- First show A_Y ≡ 1 (mod 8) using jacobiSym over q
  have hAY_j : jacobiSym ((((r ^ b) ^ 2 + 1) / 2 : ℕ) : ℤ) q =
      jacobiSym 2 (((r ^ b) ^ 2 + 1) / 2) := by
    apply jacobiSym_eq_jacobiSym_two_of_primeFactors q (((r ^ b) ^ 2 + 1) / 2) hor
    intro s hs
    rw [← hsame4] at hs
    have hs_prime := Nat.prime_of_mem_primeFactors hs
    have hs_dvd_half := Nat.dvd_of_mem_primeFactors hs
    have hs_dvd2 : s ∣ q ^ 2 + 1 := hs_dvd_half.trans ⟨2, by rw [mul_comm, hhq]⟩
    have hs_odd : Odd s := hs_prime.odd_of_ne_two
      (fun e => hoq.not_two_dvd_nat (by rw [e] at hs_dvd_half; exact hs_dvd_half))
    have hs4 : s % 4 = 1 := prime_mod_four_of_dvd_sq_add_one hs_prime hs_odd hs_dvd2
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hs4 hq]
    exact jacobiSym_eq_two_of_dvd_sq_add_one hs_prime hs_odd hs_dvd2
  have hAY_mod_q : ((((r ^ b) ^ 2 + 1) / 2 : ℕ) : ℤ) % q = 1 % q := by
    obtain ⟨k, hk⟩ := hq_dvd
    have hrb : r ^ b = q * k + 1 := by
      have hp := pow_pos hr.pos b
      omega
    have hkeven : Even k := by
      by_contra hko
      have hkodd := Nat.not_even_iff_odd.mp hko
      have : Even (q * k + 1) := (hq.mul hkodd).add_odd odd_one
      exact (hr.pow (n := b)).not_two_dvd_nat (even_iff_two_dvd.mp (hrb ▸ this))
    obtain ⟨u, rfl⟩ := hkeven
    have hcalc : ((r ^ b) ^ 2 + 1) / 2 = q * (q * (2 * u ^ 2) + 2 * u) + 1 := by
      have h2 : 2 * (((r ^ b) ^ 2 + 1) / 2) = 2 * (q * (q * (2 * u ^ 2) + 2 * u) + 1) := by
        rw [hhr, hrb]
        ring
      omega
    rw [hcalc]
    push_cast
    rw [add_comm, Int.add_mul_emod_self_left]
  have hAY_one : jacobiSym 2 (((r ^ b) ^ 2 + 1) / 2) = 1 := by
    rw [← hAY_j, jacobiSym.mod_left' hAY_mod_q, jacobiSym.one_left]
  have hAY_mod8 : (((r ^ b) ^ 2 + 1) / 2) % 8 = 1 := by
    have hmr := jacobiSym.mod_right 2 hor
    change jacobiSym 2 (((r ^ b) ^ 2 + 1) / 2) =
      jacobiSym 2 ((((r ^ b) ^ 2 + 1) / 2) % 8) at hmr
    rw [hAY_one] at hmr
    have hsq4 : (((r ^ b) ^ 2 + 1) / 2) % 4 = 1 := by
      obtain ⟨t, ht⟩ := hr.pow (n := b)
      have h2 : 2 * (((r ^ b) ^ 2 + 1) / 2) = 4 * (t * (t + 1)) + 2 := by rw [hhr, ht]; ring
      obtain ⟨m, hm⟩ := Nat.even_mul_succ_self t
      omega
    have h15 : (((r ^ b) ^ 2 + 1) / 2) % 8 = 1 ∨ (((r ^ b) ^ 2 + 1) / 2) % 8 = 5 := by omega
    rcases h15 with h1 | h5
    · exact h1
    · rw [h5] at hmr
      have hbad : jacobiSym 2 5 = -1 := by rw [jacobiSym.at_two (by decide)]; rfl
      omega
  have hr_even : (r % 8 = 3 ∨ r % 8 = 5) → Even b := by
    intro hr35
    by_contra hbo
    have hbo' : Odd b := Nat.not_even_iff_odd.mp hbo
    obtain ⟨m, rfl⟩ := hbo'
    have hr2_mod16 : (r ^ 2) % 16 = 9 := by
      have hm : r ≡ r % 16 [MOD 16] := (Nat.mod_modEq r 16).symm
      have hsq : (r ^ 2) % 16 = ((r % 16) ^ 2) % 16 := hm.pow 2
      have h16 : r % 16 = 3 ∨ r % 16 = 5 ∨ r % 16 = 11 ∨ r % 16 = 13 := by omega
      rcases h16 with h | h | h | h <;> simp [hsq, h]
    have hr4_mod16 : ∀ k : ℕ, ((r ^ 2) ^ (2 * k)) % 16 = 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih, show (r ^ 2) ^ 2 % 16 = 1 by
          rw [sq, Nat.mul_mod, hr2_mod16]]
    have hrb2_mod16 : ((r ^ (2 * m + 1)) ^ 2) % 16 = 9 := by
      have hp : (r ^ (2 * m + 1)) ^ 2 = (r ^ 2) ^ (2 * m) * r ^ 2 := by ring
      rw [hp, Nat.mul_mod, hr4_mod16 m, hr2_mod16]
    omega
  -- Second, prove q % 8 = 1 ∨ q % 8 = 7 in both even-b and odd-b cases
  have hAq_mod8 : ((q ^ 2 + 1) / 2) % 8 = 1 := by
    by_cases hbe : Even b
    · obtain ⟨k, rfl⟩ := hbe
      have hk_pos : 0 < k := by omega
      -- Every prime s of A_Y divides (r^k)^4 + 1, so s % 8 = 1
      have hs8 : ∀ s ∈ ((q ^ 2 + 1) / 2).primeFactors, s % 8 = 1 := by
        intro s hs
        rw [hsame4] at hs
        have hs_prime := Nat.prime_of_mem_primeFactors hs
        have hs_dvd_half := Nat.dvd_of_mem_primeFactors hs
        have : Fact s.Prime := ⟨hs_prime⟩
        have hs_odd : Odd s := hs_prime.odd_of_ne_two
          (fun e => hor.not_two_dvd_nat (by rw [e] at hs_dvd_half; exact hs_dvd_half))
        have hne2 : s ≠ 2 := fun e => hs_odd.not_two_dvd_nat (e ▸ dvd_rfl)
        have : Fact (2 < s) := ⟨lt_of_le_of_ne hs_prime.two_le (Ne.symm hne2)⟩
        have hs_dvd : s ∣ (r ^ k) ^ 4 + 1 := by
          have hp4 : (r ^ (k + k)) ^ 2 + 1 = (r ^ k) ^ 4 + 1 := by ring
          exact hp4 ▸ (Nat.dvd_of_mem_primeFactors hs).trans ⟨2, by rw [mul_comm, hhr]⟩
        have hz : ((r : ZMod s) ^ k) ^ 4 = -1 := by
          apply eq_neg_iff_add_eq_zero.mpr
          have h0 : (((r ^ k) ^ 4 + 1 : ℕ) : ZMod s) = 0 :=
            (ZMod.natCast_eq_zero_iff _ s).mpr hs_dvd
          push_cast at h0
          exact h0
        have ho8 : orderOf ((r : ZMod s) ^ k) = 8 := by
          have crit : orderOf ((r : ZMod s) ^ k) = 8 ↔
              ((r : ZMod s) ^ k) ^ 8 = 1 ∧ ((r : ZMod s) ^ k) ^ 4 ≠ 1 := order_two_pow _ 2
          rw [crit]
          have h8 : ((r : ZMod s) ^ k) ^ 8 = (((r : ZMod s) ^ k) ^ 4) ^ 2 := by ring
          exact ⟨by rw [h8, hz]; norm_num, hz ▸ ZMod.neg_one_ne_one⟩
        have hx0 : ((r : ZMod s) ^ k) ≠ 0 := fun h => by simp [h] at hz
        have hd8 : 8 ∣ s - 1 := ho8 ▸ ZMod.orderOf_dvd_card_sub_one hx0
        have hs2 := hs_prime.two_le
        omega
      -- Product of primes ≡ 1 (mod 8) is ≡ 1 (mod 8)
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
      exact hmod1 _ hoq.pos hs8
    · have hbo : Odd b := Nat.not_even_iff_odd.mp hbe
      have hAq_j : jacobiSym (((q ^ 2 + 1) / 2 : ℕ) : ℤ) r =
          jacobiSym 2 ((q ^ 2 + 1) / 2) := by
        apply jacobiSym_eq_jacobiSym_two_of_primeFactors r ((q ^ 2 + 1) / 2) hoq
        intro s hs
        have hs_prime := Nat.prime_of_mem_primeFactors hs
        have hs_dvd_half := Nat.dvd_of_mem_primeFactors hs
        have hs_odd : Odd s := hs_prime.odd_of_ne_two
          (fun e => hoq.not_two_dvd_nat (by rw [e] at hs_dvd_half; exact hs_dvd_half))
        have hs_dvdq : s ∣ q ^ 2 + 1 :=
          (Nat.dvd_of_mem_primeFactors hs).trans ⟨2, by rw [mul_comm, hhq]⟩
        have hs4 : s % 4 = 1 := prime_mod_four_of_dvd_sq_add_one hs_prime hs_odd hs_dvdq
        rw [hsame4] at hs
        have hs_dvdr : s ∣ (r ^ b) ^ 2 + 1 :=
          (Nat.dvd_of_mem_primeFactors hs).trans ⟨2, by rw [mul_comm, hhr]⟩
        have hjrb : jacobiSym ((r ^ b : ℕ) : ℤ) s = jacobiSym 2 s :=
          jacobiSym_eq_two_of_dvd_sq_add_one hs_prime hs_odd hs_dvdr
        rw [Nat.cast_pow, jacobiSym.pow_left] at hjrb
        have hcop_rs : Int.gcd (r : ℤ) s = 1 := by
          have hnd : ¬ s ∣ r := fun hd => by
            have hrb_dvd : s ∣ (r ^ b) ^ 2 := by
              have : (r ^ b) ^ 2 = r ^ (b * 2) := by rw [← pow_mul]
              rw [this]
              exact hd.trans (dvd_pow_self r (by omega))
            exact hs_prime.not_dvd_one ((Nat.dvd_add_iff_right hrb_dvd).mpr hs_dvdr)
          rw [Int.gcd_natCast_natCast]
          exact (hs_prime.coprime_iff_not_dvd.mpr hnd).symm
        have hjr : jacobiSym (r : ℤ) s = jacobiSym 2 s := by
          obtain ⟨m, rfl⟩ := hbo
          rcases jacobiSym.eq_one_or_neg_one (b := s) hcop_rs with h1 | hn1
          · rw [h1, one_pow] at hjrb
            exact h1.trans hjrb
          · rw [hn1, Odd.neg_one_pow ⟨m, rfl⟩] at hjrb
            exact hn1.trans hjrb
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hs4 hr, hjr]
      have hAq_mod_r : ((((q ^ 2 + 1) / 2 : ℕ) : ℤ) % r) = 1 % r := by
        obtain ⟨k, hk⟩ := hr_dvd
        have hqk : q = r * k + 1 := by have := hq.pos; omega
        have hkeven : Even k := by
          by_contra hko
          have hkodd := Nat.not_even_iff_odd.mp hko
          have : Even (r * k + 1) := (hr.mul hkodd).add_odd odd_one
          exact hq.not_two_dvd_nat (even_iff_two_dvd.mp (hqk ▸ this))
        obtain ⟨u, rfl⟩ := hkeven
        have hcalc : (q ^ 2 + 1) / 2 = r * (r * (2 * u ^ 2) + 2 * u) + 1 := by
          have h2 : 2 * ((q ^ 2 + 1) / 2) = 2 * (r * (r * (2 * u ^ 2) + 2 * u) + 1) := by
            rw [hhq, hqk]
            ring
          omega
        rw [hcalc]
        push_cast
        rw [add_comm, Int.add_mul_emod_self_left]
      have hAq_one : jacobiSym 2 ((q ^ 2 + 1) / 2) = 1 := by
        rw [← hAq_j, jacobiSym.mod_left' hAq_mod_r, jacobiSym.one_left]
      have hmr := jacobiSym.mod_right 2 hoq
      change jacobiSym 2 ((q ^ 2 + 1) / 2) = jacobiSym 2 (((q ^ 2 + 1) / 2) % 8) at hmr
      rw [hAq_one] at hmr
      have hsq4 : ((q ^ 2 + 1) / 2) % 4 = 1 := by
        obtain ⟨t, rfl⟩ := hq
        have h2 : 2 * (((2 * t + 1) ^ 2 + 1) / 2) = 4 * (t * (t + 1)) + 2 := by rw [hhq]; ring
        obtain ⟨m, hm⟩ := Nat.even_mul_succ_self t
        omega
      have h15 : ((q ^ 2 + 1) / 2) % 8 = 1 ∨ ((q ^ 2 + 1) / 2) % 8 = 5 := by omega
      rcases h15 with h1 | h5
      · exact h1
      · rw [h5] at hmr
        have hbad : jacobiSym 2 5 = -1 := by rw [jacobiSym.at_two (by decide)]; rfl
        omega
  have hq8 : q % 8 = 1 ∨ q % 8 = 7 := by
    obtain ⟨t, rfl⟩ := hq
    have h2 : 2 * (((2 * t + 1) ^ 2 + 1) / 2) = 4 * t * (t + 1) + 2 := by rw [hhq]; ring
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
  exact ⟨hq8, hr_even⟩

private lemma not_squarefree_of_primeFactors_eq_of_lt {A B : ℕ} (hA : 0 < A) (hlt : A < B)
    (hsame : A.primeFactors = B.primeFactors) : ¬ Squarefree B := by
  intro hsq
  have hprod : ∏ p ∈ B.primeFactors, p = B := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hsame] at hprod
  have hdvd : B ∣ A := hprod ▸ Nat.prod_primeFactors_dvd A
  exact absurd (Nat.le_of_dvd hA hdvd) (by omega)

private lemma cyclotomic_cores_lt {q Y : ℕ} (hq : 7 ≤ q) (hY : 2 * q + 1 ≤ Y) :
    (q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3 <
        (Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 2 + Y + 1) 3 ∧
      (q ^ 2 + 1) / 2 < (Y ^ 2 + 1) / 2 ∧
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) / Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5 <
        (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) / Nat.gcd (Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 5 ∧
      (q ^ 2 - q + 1) / Nat.gcd (q ^ 2 - q + 1) 3 <
        (Y ^ 2 - Y + 1) / Nat.gcd (Y ^ 2 - Y + 1) 3 ∧
      (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
          Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7 <
        (Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) /
          Nat.gcd (Y ^ 6 + Y ^ 5 + Y ^ 4 + Y ^ 3 + Y ^ 2 + Y + 1) 7 ∧
      (q ^ 4 + 1) / 2 < (Y ^ 4 + 1) / 2 ∧
      (q ^ 6 + q ^ 3 + 1) / Nat.gcd (q ^ 6 + q ^ 3 + 1) 3 <
        (Y ^ 6 + Y ^ 3 + 1) / Nat.gcd (Y ^ 6 + Y ^ 3 + 1) 3 ∧
      (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) / Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5 <
        (Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) / Nat.gcd (Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1) 5 := by
  have div_lt_of_mul_lt {a b g1 g2 c : ℕ} (_hc : 0 < c) (hg1 : 0 < g1)
      (hg2 : g2 ∣ b) (hg2_le : g2 ≤ c) (h : c * a < b) : a / g1 < b / g2 := by
    by_contra! hle
    have hm1 : c * (b / g2) ≤ c * (a / g1) := Nat.mul_le_mul_left c hle
    have ha_le : c * (a / g1) ≤ c * a := Nat.mul_le_mul_left c (Nat.div_le_self a g1)
    have hm2 : g2 * (b / g2) ≤ c * (b / g2) := Nat.mul_le_mul_right _ hg2_le
    have hmul : g2 * (b / g2) = b := Nat.mul_div_cancel' hg2
    have _ := hg1
    omega
  have hq2_le : 4 * q ^ 2 + 4 * q + 1 ≤ Y ^ 2 := by
    have : (2 * q + 1) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 2
    omega
  have hq3_le : (2 * q + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hY 3
  have hq4_le : 16 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 8 * q + 1 ≤ Y ^ 4 := by
    have : (2 * q + 1) ^ 4 = 16 * q ^ 4 + 32 * q ^ 3 + 24 * q ^ 2 + 8 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 4
    omega
  have hq6_le : 64 * q ^ 6 + 192 * q ^ 5 + 240 * q ^ 4 + 160 * q ^ 3 +
      60 * q ^ 2 + 12 * q + 1 ≤ Y ^ 6 := by
    have : (2 * q + 1) ^ 6 = 64 * q ^ 6 + 192 * q ^ 5 + 240 * q ^ 4 +
        160 * q ^ 3 + 60 * q ^ 2 + 12 * q + 1 := by ring
    have := Nat.pow_le_pow_left hY 6
    omega
  have hq1_pos : 1 ≤ q := by omega
  have hY1_pos : 1 ≤ Y := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have : 7 ≤ q ^ 2 := le_self_pow hq1_pos (by decide) |> hq.trans
    omega
  · omega
  · refine div_lt_of_mul_lt (c := 5) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hq3 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    have hq2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    have hq1 : q ≤ q ^ 4 := le_self_pow hq1_pos (by decide)
    omega
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hY12 : Y ≤ Y ^ 2 := le_self_pow hY1_pos (by decide)
    have hsubY : Y ^ 2 - Y = Y * (Y - 1) := by zify [hY12, hY1_pos]; ring
    have hYm : (2 * q + 1) * (2 * q) ≤ Y * (Y - 1) := Nat.mul_le_mul hY (by omega)
    have hexp : (2 * q + 1) * (2 * q) = 4 * q ^ 2 + 2 * q := by ring
    have hsubq : q ^ 2 - q ≤ q ^ 2 := Nat.sub_le _ _
    omega
  · refine div_lt_of_mul_lt (c := 7) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have h5 : q ^ 5 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h4 : q ^ 4 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h3 : q ^ 3 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h2 : q ^ 2 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    have h1 : q ≤ q ^ 6 := le_self_pow hq1_pos (by decide)
    omega
  · omega
  · refine div_lt_of_mul_lt (c := 3) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have h3 : q ^ 3 ≤ q ^ 6 := Nat.pow_le_pow_right hq1_pos (by decide)
    omega
  · refine div_lt_of_mul_lt (c := 5) (by decide) (Nat.gcd_pos_of_pos_right _ (by decide))
      (Nat.gcd_dvd_left _ _) (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)) ?_
    have hY4_sub : Y ^ 3 * (Y - 1) ≤ Y ^ 4 - Y ^ 3 + Y ^ 2 - Y + 1 := by
      have hY34 : Y ^ 3 ≤ Y ^ 4 := Nat.pow_le_pow_right hY1_pos (by decide)
      have hY12 : Y ≤ Y ^ 2 := le_self_pow hY1_pos (by decide)
      have hEq : Y ^ 4 - Y ^ 3 = Y ^ 3 * (Y - 1) := by zify [hY34, hY1_pos]; ring
      omega
    have hmulY : (2 * q + 1) ^ 3 * (2 * q) ≤ Y ^ 3 * (Y - 1) := Nat.mul_le_mul hq3_le (by omega)
    have hexp : (2 * q + 1) ^ 3 * (2 * q) = 16 * q ^ 4 + 24 * q ^ 3 + 12 * q ^ 2 + 2 * q := by
      ring
    have hq_ub : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ≤ q ^ 4 + q ^ 2 + 1 := by omega
    have hq24 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq1_pos (by decide)
    omega

/-- Exponent `{2, 3, 5, 7}`-adic valuation locks, multiplicative order exclusions
at `q`, complete elimination of small exponents `b ≤ 6` (`b ≠ 5`), and cyclotomic
quadratic reciprocity congruence laws across `3 ≤ m ≤ 10`. -/
def H1 : Prop := ∀ q r b : ℕ, q.Prime → r.Prime → Odd r → 23 ≤ q → 2 ≤ b →
    r ∣ q - 1 → q < r ^ b → q ∣ r ^ b - 1 →
    (q % 8 = 1 ∨ q % 8 = 7) →
    ((r % 8 = 3 ∨ r % 8 = 5) → Even b) →
    let c (m x : ℕ) := match m with
      | 3 => (x ^ 2 + x + 1) / (x ^ 2 + x + 1).gcd 3
      | 4 => (x ^ 2 + 1) / 2
      | 5 => (x ^ 4 + x ^ 3 + x ^ 2 + x + 1) / (x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 5
      | 6 => (x ^ 2 - x + 1) / (x ^ 2 - x + 1).gcd 3
      | 7 => (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1) /
          (x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1).gcd 7
      | 8 => (x ^ 4 + 1) / 2
      | _ => (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) / (x ^ 4 - x ^ 3 + x ^ 2 - x + 1).gcd 5
    (c 3 q).primeFactors = (c 3 (r ^ b)).primeFactors →
    (c 4 q).primeFactors = (c 4 (r ^ b)).primeFactors →
    (c 5 q).primeFactors = (c 5 (r ^ b)).primeFactors →
    (c 6 q).primeFactors = (c 6 (r ^ b)).primeFactors →
    (c 7 q).primeFactors = (c 7 (r ^ b)).primeFactors →
    (c 8 q).primeFactors = (c 8 (r ^ b)).primeFactors →
    (c 10 q).primeFactors = (c 10 (r ^ b)).primeFactors →
    2 ^ (padicValNat 2 b + 3) ∣ q ^ 2 - 1 ∧
      3 ^ (padicValNat 3 b + 1) ∣ q ^ 2 - 1 ∧
      5 ^ (padicValNat 5 b + 1) ∣ q ^ 4 - 1 ∧
      7 ^ (padicValNat 7 b + 1) ∣ q ^ 6 - 1 ∧
      orderOf (r : ZMod q) ∣ Nat.gcd b (q - 1) ∧
      3 ≤ orderOf (r : ZMod q) ∧ orderOf (r : ZMod q) ≠ 4 ∧ orderOf (r : ZMod q) ≠ 6 ∧
      (orderOf (r : ZMod q) = 3 → q = r ^ 2 + r + 1 ∧ Odd b ∧ r % 8 = 7 ∧ r % 9 = 8) ∧
      5 ≤ b ∧ b ≠ 6 ∧
      (q % 8 = 1 ∧ (r ^ b) % 3 ≠ 1 → q % 3 = 1) ∧
      ((r ^ b) % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4) ∧
      (q % 8 = 7 ∧ (r ^ b) % 3 = 2 → q % 3 = 2)

/-- Simultaneous cyclotomic radical core for odd exponents `b ≥ 5` with `q, r ≡ ±1 (mod 8)`
and `{3, 5, 7}`-adic valuation and reciprocity locks. -/
def H2 : Prop := ∀ q r b : ℕ, q.Prime → r.Prime → Odd r → 23 ≤ q → Odd b → 5 ≤ b →
    (q % 8 = 1 ∨ q % 8 = 7) → (r % 8 = 1 ∨ r % 8 = 7) →
    r ∣ q - 1 → 2 * q + 1 ≤ r ^ b → q ∣ r ^ b - 1 →
    16 ∣ q ^ 2 - 1 →
    3 ^ (padicValNat 3 b + 1) ∣ q ^ 2 - 1 →
    5 ^ (padicValNat 5 b + 1) ∣ q ^ 4 - 1 →
    7 ^ (padicValNat 7 b + 1) ∣ q ^ 6 - 1 →
    (q % 8 = 1 ∧ (r ^ b) % 3 ≠ 1 → q % 3 = 1) →
    ((r ^ b) % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4) →
    (q % 8 = 7 ∧ (r ^ b) % 3 = 2 → q % 3 = 2) →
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
    ¬ Squarefree (c 3 (r ^ b)) → ¬ Squarefree (c 4 (r ^ b)) →
    ¬ Squarefree (c 5 (r ^ b)) → ¬ Squarefree (c 6 (r ^ b)) →
    ¬ Squarefree (c 7 (r ^ b)) → ¬ Squarefree (c 8 (r ^ b)) →
    ¬ Squarefree (c 9 (r ^ b)) → ¬ Squarefree (c 10 (r ^ b)) →
    ¬ ((c 3 q).primeFactors = (c 3 (r ^ b)).primeFactors ∧
      (c 4 q).primeFactors = (c 4 (r ^ b)).primeFactors ∧
      (c 5 q).primeFactors = (c 5 (r ^ b)).primeFactors ∧
      (c 6 q).primeFactors = (c 6 (r ^ b)).primeFactors ∧
      (c 7 q).primeFactors = (c 7 (r ^ b)).primeFactors ∧
      (c 8 q).primeFactors = (c 8 (r ^ b)).primeFactors ∧
      (c 9 q).primeFactors = (c 9 (r ^ b)).primeFactors ∧
      (c 10 q).primeFactors = (c 10 (r ^ b)).primeFactors)

/-- Simultaneous cyclotomic radical core for even exponents `b ≥ 8` with `5 ≤ ord_q(r) ≠ 6`
and `{2, 3, 5, 7}`-adic valuation and reciprocity locks. -/
def H3 : Prop := ∀ q r b : ℕ, q.Prime → r.Prime → Odd r → 23 ≤ q → Even b → 8 ≤ b →
    (q % 8 = 1 ∨ q % 8 = 7) →
    r ∣ q - 1 → 2 * q + 1 ≤ r ^ b → q ∣ r ^ b - 1 →
    5 ≤ orderOf (r : ZMod q) → orderOf (r : ZMod q) ≠ 6 →
    2 ^ (padicValNat 2 b + 3) ∣ q ^ 2 - 1 →
    3 ^ (padicValNat 3 b + 1) ∣ q ^ 2 - 1 →
    5 ^ (padicValNat 5 b + 1) ∣ q ^ 4 - 1 →
    7 ^ (padicValNat 7 b + 1) ∣ q ^ 6 - 1 →
    ((r ^ b) % 5 = 4 → q % 5 = 1 ∨ q % 5 = 4) →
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
    ¬ Squarefree (c 3 (r ^ b)) → ¬ Squarefree (c 4 (r ^ b)) →
    ¬ Squarefree (c 5 (r ^ b)) → ¬ Squarefree (c 6 (r ^ b)) →
    ¬ Squarefree (c 7 (r ^ b)) → ¬ Squarefree (c 8 (r ^ b)) →
    ¬ Squarefree (c 9 (r ^ b)) → ¬ Squarefree (c 10 (r ^ b)) →
    ¬ ((c 3 q).primeFactors = (c 3 (r ^ b)).primeFactors ∧
      (c 4 q).primeFactors = (c 4 (r ^ b)).primeFactors ∧
      (c 5 q).primeFactors = (c 5 (r ^ b)).primeFactors ∧
      (c 6 q).primeFactors = (c 6 (r ^ b)).primeFactors ∧
      (c 7 q).primeFactors = (c 7 (r ^ b)).primeFactors ∧
      (c 8 q).primeFactors = (c 8 (r ^ b)).primeFactors ∧
      (c 9 q).primeFactors = (c 9 (r ^ b)).primeFactors ∧
      (c 10 q).primeFactors = (c 10 (r ^ b)).primeFactors)

theorem main : H1 → H2 → H3 → OMA.R_mo_134257_R1.H1 := by
  intro h1 h2 h3 q hqp hqo r hrm hro ord L b factors _hL2 hlt hqdvd
  have hord_eq : ∀ {s : ℕ}, s.Prime → ord s = orderOf (r : ZMod s) :=
    fun hs => orderAt_eq r hs
  have hL_def : ∀ x, L x = ((x ^ 2 + 1) / 2).primeFactors.lcm ord := fun _ => rfl
  have hb_def : b = L q / 4 := rfl
  have hfac_def : ∀ x m,
      factors x m =
        (x ^ m - 1).primeFactors.filter (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ x ^ i - 1) :=
    fun _ _ => rfl
  clear_value ord L b factors
  by_contra! hsame_all
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrm
  have hr_dvd : r ∣ q - 1 := Nat.dvd_of_mem_primeFactors hrm
  have hr3 : 3 ≤ r := by have := hrp.two_le; have := hro.not_two_dvd_nat; omega
  have h2r_le : 2 * r + 1 ≤ q := by
    obtain ⟨k, hk⟩ := hr_dvd
    have hk0 : k ≠ 0 := by intro h0; simp [h0] at hk; have := hqp.two_le; omega
    have hke : Even k := by
      by_contra hko
      have hkodd := Nat.not_even_iff_odd.mp hko
      have : Odd (q - 1) := hk ▸ hro.mul hkodd
      obtain ⟨u, rfl⟩ := hqo
      simp at this
      exact Nat.not_odd_iff_even.mpr ⟨u, by ring⟩ this
    obtain ⟨u, rfl⟩ := hke
    have hu1 : 1 ≤ u := by omega
    have hrmul : r * 2 ≤ r * (u + u) := Nat.mul_le_mul_left r (by omega)
    omega
  have hq7 : 7 ≤ q := by omega
  have hq_ne7 : q ≠ 7 := by
    rintro rfl
    have hr_eq3 : r = 3 := by
      have hd6 : r ∣ 2 * 3 := hr_dvd
      rcases hrp.dvd_mul.mp hd6 with hd2 | hd3
      · exfalso
        exact hro.not_two_dvd_nat
          ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd2 ▸ dvd_rfl)
      · exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp hd3
    subst hr_eq3
    have hsub5 : ((7 ^ 2 + 1) / 2 : ℕ).primeFactors ⊆ {5} := by
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors hs
      have hsd : s ∣ 5 * 5 := Nat.dvd_of_mem_primeFactors hs
      rcases hsp.dvd_mul.mp hsd with h5 | h5 <;>
        exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hsp (by decide)).mp h5)
    have hL_dvd : L 7 ∣ ord 5 := by
      rw [hL_def 7]
      have : ((7 ^ 2 + 1) / 2 : ℕ).primeFactors.lcm ord ∣ Finset.lcm ({5} : Finset ℕ) ord :=
        Finset.lcm_mono hsub5
      simpa using this
    have hord5_eq : ord 5 = orderOf (3 : ZMod 5) := hord_eq (by decide : Nat.Prime 5)
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hnz : (3 : ZMod 5) ≠ 0 := fun h30 => by
      have hd5 : 5 ∣ 3 := (ZMod.natCast_eq_zero_iff 3 5).mp h30
      omega
    have hord5_dvd4 : ord 5 ∣ 4 := hord5_eq ▸ ZMod.orderOf_dvd_card_sub_one hnz
    have hord5_le : ord 5 ≤ 4 := Nat.le_of_dvd (by decide) hord5_dvd4
    have hord5_pos : 0 < ord 5 := Nat.pos_of_dvd_of_pos hord5_dvd4 (by decide)
    have hL_le : L 7 ≤ 4 := (Nat.le_of_dvd hord5_pos hL_dvd).trans hord5_le
    have hb_le1 : b ≤ 1 := by omega
    have h3b_le : 3 ^ b ≤ 3 := by
      have hcases : b = 0 ∨ b = 1 := by omega
      rcases hcases with hb0 | hb1
      · simp [hb0]
      · simp [hb1]
    omega
  have hb_pos : 0 < b := by
    by_contra! hb0
    have hz : b = 0 := Nat.eq_zero_of_le_zero hb0
    have : q < 1 := by simpa [hz] using hlt
    omega
  have hb2 : 2 ≤ b := by
    by_contra! hb1
    have hb_eq1 : b = 1 := by omega
    have : q < r := by simpa [hb_eq1] using hlt
    omega
  have h2q_le : 2 * q + 1 ≤ r ^ b := by
    obtain ⟨k, hk⟩ := hqdvd
    have hk0 : k ≠ 0 := by
      intro hz; simp [hz] at hk
      have := pow_pos hrp.pos b
      omega
    have hke : Even k := by
      by_contra hko
      have hkodd := Nat.not_even_iff_odd.mp hko
      have hodd_sub : Odd (r ^ b - 1) := hk ▸ hqo.mul hkodd
      obtain ⟨u, hu⟩ := hro.pow (n := b)
      have : r ^ b - 1 = 2 * u := by omega
      exact (Nat.not_odd_iff_even.mpr ⟨u, by omega⟩) hodd_sub
    obtain ⟨u, rfl⟩ := hke
    have hu1 : 1 ≤ u := by omega
    have hpos := pow_pos hrp.pos b
    have hqmul : q * 2 ≤ q * (u + u) := Nat.mul_le_mul_left q (by omega)
    omega
  have hppd (m : ℕ) (hm3 : 3 ≤ m) (hm10 : m ≤ 10) :
      OMA.S_mo_134257.ppd q m = OMA.S_mo_134257.ppd (r ^ b) m := by
    have hmem : m ∈ Finset.Icc 3 10 := Finset.mem_Icc.mpr ⟨hm3, hm10⟩
    have hf := hsame_all m hmem
    rw [hfac_def q m, hfac_def (r ^ b) m] at hf
    ext s
    rw [← indexFactors_spec (by omega : 1 < q) (by omega),
      ← indexFactors_spec (by omega : 1 < r ^ b) (by omega), hf]
  -- Core primeFactors agreements across m ∈ {3..10}
  have hc3_eq : ((q ^ 2 + q + 1) / Nat.gcd (q ^ 2 + q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 + r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 + r ^ b + 1) 3).primeFactors := by
    ext s; rw [← ppd_three_iff hqo.pos, ← ppd_three_iff (pow_pos hro.pos b),
      hppd 3 (by decide) (by decide)]
  have hc4_eq : ((q ^ 2 + 1) / 2).primeFactors = (((r ^ b) ^ 2 + 1) / 2).primeFactors := by
    ext s; rw [← ppd_four_iff hqo, ← ppd_four_iff (hro.pow (n := b)),
      hppd 4 (by decide) (by decide)]
  have hc5_eq : ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
        Nat.gcd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) 5).primeFactors := by
    ext s; rw [← ppd_five_iff hqo.pos, ← ppd_five_iff (pow_pos hro.pos b),
      hppd 5 (by decide) (by decide)]
  have hc6_eq : ((q ^ 2 - q + 1) / Nat.gcd (q ^ 2 - q + 1) 3).primeFactors =
      (((r ^ b) ^ 2 - r ^ b + 1) / Nat.gcd ((r ^ b) ^ 2 - r ^ b + 1) 3).primeFactors := by
    ext s; rw [← ppd_six_iff hqo, ← ppd_six_iff (hro.pow (n := b)),
      hppd 6 (by decide) (by decide)]
  have hc7_eq : ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) /
        Nat.gcd (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) 7).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 + (r ^ b) ^ 2 + r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 5 + (r ^ b) ^ 4 + (r ^ b) ^ 3 +
          (r ^ b) ^ 2 + r ^ b + 1) 7).primeFactors := by
    ext s; rw [← ppd_seven_iff hqo.pos, ← ppd_seven_iff (pow_pos hro.pos b),
      hppd 7 (by decide) (by decide)]
  have hc8_eq : ((q ^ 4 + 1) / 2).primeFactors = (((r ^ b) ^ 4 + 1) / 2).primeFactors := by
    ext s; rw [← ppd_eight_iff hqo, ← ppd_eight_iff (hro.pow (n := b)),
      hppd 8 (by decide) (by decide)]
  have hc9_eq : ((q ^ 6 + q ^ 3 + 1) / Nat.gcd (q ^ 6 + q ^ 3 + 1) 3).primeFactors =
      (((r ^ b) ^ 6 + (r ^ b) ^ 3 + 1) /
        Nat.gcd ((r ^ b) ^ 6 + (r ^ b) ^ 3 + 1) 3).primeFactors := by
    ext s; rw [← ppd_nine_iff hqo.pos, ← ppd_nine_iff (pow_pos hro.pos b),
      hppd 9 (by decide) (by decide)]
  have hc10_eq : ((q ^ 4 - q ^ 3 + q ^ 2 - q + 1) /
        Nat.gcd (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) 5).primeFactors =
      (((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) /
        Nat.gcd ((r ^ b) ^ 4 - (r ^ b) ^ 3 + (r ^ b) ^ 2 - r ^ b + 1) 5).primeFactors := by
    ext s; rw [← ppd_ten_iff hqo, ← ppd_ten_iff (hro.pow (n := b)),
      hppd 10 (by decide) (by decide)]
  -- Mod-8 exclusion of q ≡ 3, 5 (mod 8) and r-mod-8 parity lock
  obtain ⟨hq8, hr_even⟩ := q_mod_eight_and_r_parity hqo hro hb_pos hr_dvd hqdvd hc4_eq
  have hq23 : 23 ≤ q := by
    by_contra! hlt23
    have hcases : q = 1 ∨ q = 9 ∨ q = 15 ∨ q = 17 := by omega
    rcases hcases with hq1 | hq9 | hq15 | hq17
    · exact Nat.not_prime_one (hq1 ▸ hqp)
    · exact absurd (hq9 ▸ hqp) (by decide)
    · exact absurd (hq15 ▸ hqp) (by decide)
    · have hd16 : r ∣ 2 ^ 4 := by simpa [hq17] using hr_dvd
      have hd2 : r ∣ 2 := hrp.dvd_of_dvd_pow hd16
      exact hro.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd2 ▸ dvd_rfl)
  -- Non-squarefreeness across all eight indices m ∈ {3..10}
  obtain ⟨hlt3, hlt4, hlt5, hlt6, hlt7, hlt8, hlt9, hlt10⟩ := cyclotomic_cores_lt hq7 h2q_le
  have hpos_div {N p : ℕ} (hN : p ≤ N) (hp : 0 < p) : 0 < N / Nat.gcd N p :=
    Nat.div_pos (hN.trans' (Nat.le_of_dvd hp (Nat.gcd_dvd_right N p)))
      (Nat.gcd_pos_of_pos_right N hp)
  have hns3 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by omega) (by decide)) hlt3 hc3_eq
  have hns4 := not_squarefree_of_primeFactors_eq_of_lt
    (by have : 1 ≤ q ^ 2 := pow_pos hqp.pos 2; omega) hlt4 hc4_eq
  have hns5 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by omega) (by decide)) hlt5 hc5_eq
  have hns6 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by
      have : q * 7 ≤ q * q := Nat.mul_le_mul_left q hq7
      have : q ^ 2 = q * q := sq q
      omega) (by decide)) hlt6 hc6_eq
  have hns7 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by omega) (by decide)) hlt7 hc7_eq
  have hns8 := not_squarefree_of_primeFactors_eq_of_lt
    (by have : 1 ≤ q ^ 4 := pow_pos hqp.pos 4; omega) hlt8 hc8_eq
  have hns9 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by have : 7 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq7 3; omega) (by decide))
    hlt9 hc9_eq
  have hns10 := not_squarefree_of_primeFactors_eq_of_lt
    (hpos_div (by
      have hle : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hqp.pos (by decide)
      have h12 : q ≤ q ^ 2 := le_self_pow hqp.pos (by decide)
      have hq34 : q ^ 4 - q ^ 3 = q ^ 3 * (q - 1) := by
        zify [hle, show 1 ≤ q by omega]; ring
      have hmul6 : 7 ^ 3 * 6 ≤ q ^ 3 * (q - 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hq7 3) (by omega)
      omega) (by decide)) hlt10 hc10_eq
  -- Invoke H1 for valuation locks, order exclusions, 5 ≤ b ∧ b ≠ 6, and reciprocity locks
  obtain ⟨hv2, hv3, hv5, hv7, _hd_gcd, hd3, hd_ne4, hd_ne6, hd_eq3, hb5, hb_ne6,
      hqr1, hqr5, hqr7⟩ :=
    h1 q r b hqp hrp hro hq23 hb2 hr_dvd hlt hqdvd hq8 hr_even
      hc3_eq hc4_eq hc5_eq hc6_eq hc7_eq hc8_eq hc10_eq
  by_cases hbe : Even b
  · have hb8 : 8 ≤ b := by
      obtain ⟨k, hk⟩ := hbe
      omega
    have hd5 : 5 ≤ orderOf (r : ZMod q) := by
      have hd_ne3 : orderOf (r : ZMod q) ≠ 3 := by
        intro he3
        exact (Nat.not_odd_iff_even.mpr hbe) (hd_eq3 he3).2.1
      omega
    exact h3 q r b hqp hrp hro hq23 hbe hb8 hq8 hr_dvd h2q_le hqdvd hd5 hd_ne6
      hv2 hv3 hv5 hv7 hqr5 hns3 hns4 hns5 hns6 hns7 hns8 hns9 hns10
      ⟨hc3_eq, hc4_eq, hc5_eq, hc6_eq, hc7_eq, hc8_eq, hc9_eq, hc10_eq⟩
  · have hbo : Odd b := Nat.not_even_iff_odd.mp hbe
    have hr8 : r % 8 = 1 ∨ r % 8 = 7 := by
      obtain ⟨t, ht⟩ := hro
      have hmod : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
      rcases hmod with h1' | h3' | h5' | h7'
      · exact Or.inl h1'
      · exact False.elim (hbe (hr_even (Or.inl h3')))
      · exact False.elim (hbe (hr_even (Or.inr h5')))
      · exact Or.inr h7'
    have h16 : 16 ∣ q ^ 2 - 1 := by
      rcases hq8 with h1' | h7'
      · obtain ⟨k, hk⟩ : ∃ k, q = 8 * k + 1 := ⟨q / 8, by omega⟩
        rw [hk]
        refine ⟨4 * k ^ 2 + k, ?_⟩
        have : (8 * k + 1) ^ 2 = 16 * (4 * k ^ 2 + k) + 1 := by ring
        omega
      · obtain ⟨k, hk⟩ : ∃ k, q = 8 * k + 7 := ⟨q / 8, by omega⟩
        rw [hk]
        refine ⟨4 * k ^ 2 + 7 * k + 3, ?_⟩
        have : (8 * k + 7) ^ 2 = 16 * (4 * k ^ 2 + 7 * k + 3) + 1 := by ring
        omega
    exact h2 q r b hqp hrp hro hq23 hbo hb5 hq8 hr8 hr_dvd h2q_le hqdvd h16 hv3 hv5 hv7
      hqr1 hqr5 hqr7 hns3 hns4 hns5 hns6 hns7 hns8 hns9 hns10
      ⟨hc3_eq, hc4_eq, hc5_eq, hc6_eq, hc7_eq, hc8_eq, hc9_eq, hc10_eq⟩

end OMA.R_mo_134257_R1_H1_R1
