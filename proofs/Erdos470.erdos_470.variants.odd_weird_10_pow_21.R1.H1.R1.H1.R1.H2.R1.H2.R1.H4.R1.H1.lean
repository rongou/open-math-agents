import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.R1
-- Credit: @tic-top

/-! If neither eleven nor thirteen divides b, then n = 3 * N with every prime of N at least 17
and N < 10^21 / 3. Removing the least prime one at a time gives
prod p/(p-1) <= prod_{17 <= p <= 67} p/(p-1) < 3/2, so 2 * sigma N <= 3 * N and n is not abundant. -/

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.lean
private lemma sigma_prime_pow_mul_pred_lt {p a : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ a) * (p - 1) < p ^ (a + 1) := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp0 := hp.pos
  induction a with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ p (k + 1)]
    have hmul : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : p ^ (k + 1) ≤ p ^ (k + 1) * p := Nat.le_mul_of_pos_right _ hp.pos
      omega
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.lean
private lemma sigma_mul_prod_pred_le :
    ∀ k : ℕ, 0 < k →
      sigma 1 k * (∏ p ∈ k.primeFactors, (p - 1)) ≤ k * (∏ p ∈ k.primeFactors, p) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk0
    by_cases hk1 : k = 1
    · subst hk1; simp
    · set p := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      set a := k.factorization p
      have ha : 0 < a := (Nat.Prime.dvd_iff_one_le_factorization hp hk0.ne').mp hpk
      rcases Nat.ordProj_dvd k p with ⟨r, hk_eq⟩
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · simp at hk_eq; omega
        · exact h
      have hnotp : ¬ p ∣ r := by
        intro h
        have hpa1 : p ^ (a + 1) ∣ k := by
          rcases h with ⟨t, rfl⟩; exact ⟨t, by rw [hk_eq, pow_succ]; ring⟩
        have hv := (Nat.Prime.pow_dvd_iff_le_factorization hp hk0.ne').mp hpa1
        omega
      have hcop : Nat.Coprime (p ^ a) r := (hp.coprime_iff_not_dvd.mpr hnotp).pow_left a
      have hr_lt : r < k := by
        have hpa2 : 2 ≤ p ^ a := le_trans hp.two_le (by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha)
        nlinarith
      have ihr := ih r hr_lt hr0
      have hpf : k.primeFactors = insert p r.primeFactors := by
        rw [hk_eq, Nat.primeFactors_mul (by have := hp.pos; positivity) hr0.ne',
            Nat.primeFactors_pow p ha.ne', hp.primeFactors]
        simp
      have hp_not_r : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]; intro ⟨_, h, _⟩; exact hnotp h
      rw [hk_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, ← hk_eq, hpf,
          prod_insert hp_not_r, prod_insert hp_not_r]
      have hstep : sigma 1 (p ^ a) * (p - 1) ≤ p ^ a * p := by
        have := sigma_prime_pow_mul_pred_lt (a := a) hp
        rw [pow_succ] at this; omega
      calc sigma 1 (p ^ a) * sigma 1 r * ((p - 1) * ∏ x ∈ r.primeFactors, (x - 1))
          = (sigma 1 (p ^ a) * (p - 1)) * (sigma 1 r * ∏ x ∈ r.primeFactors, (x - 1)) := by ring
        _ ≤ (p ^ a * p) * (r * ∏ x ∈ r.primeFactors, x) := Nat.mul_le_mul hstep ihr
        _ = p ^ a * r * (p * ∏ x ∈ r.primeFactors, x) := by ring
        _ = k * (p * ∏ x ∈ r.primeFactors, x) := by rw [← hk_eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.lean
private lemma mul_pred_le_pred_mul {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

/-- Remove the least prime: it is at least `r`, the rest are at least the next prime `r'`
and their product is at most `Y / r`. -/
private lemma chain_step (r r' Y A B : ℕ) (hr : 2 ≤ r) (hBA : B ≤ A)
    (hnext : ∀ p : ℕ, p.Prime → r < p → r' ≤ p)
    (IH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ r' ≤ p) → ∏ p ∈ S, p ≤ Y / r →
      (∏ p ∈ S, p) * B ≤ (∏ p ∈ S, (p - 1)) * A) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ r ≤ p) → ∏ p ∈ S, p ≤ Y →
      (∏ p ∈ S, p) * ((r - 1) * B) ≤ (∏ p ∈ S, (p - 1)) * (r * A) := by
  intro S hS hY
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [prod_empty, one_mul]
    exact Nat.mul_le_mul (Nat.sub_le r 1) hBA
  · have hpS : S.min' hne ∈ S := S.min'_mem hne
    have hrp : r ≤ S.min' hne := (hS _ hpS).2
    have hS' : ∀ x ∈ S.erase (S.min' hne), x.Prime ∧ r' ≤ x := by
      intro x hx
      have hxS := mem_of_mem_erase hx
      have hxp : x ≠ S.min' hne := ne_of_mem_erase hx
      have hle : S.min' hne ≤ x := S.min'_le x hxS
      exact ⟨(hS x hxS).1, hnext x (hS x hxS).1 (by omega)⟩
    have hprod : S.min' hne * ∏ x ∈ S.erase (S.min' hne), x = ∏ x ∈ S, x :=
      Finset.mul_prod_erase S (fun x => x) hpS
    have hprod1 : (S.min' hne - 1) * ∏ x ∈ S.erase (S.min' hne), (x - 1) = ∏ x ∈ S, (x - 1) :=
      Finset.mul_prod_erase S (fun x => x - 1) hpS
    have hY' : ∏ x ∈ S.erase (S.min' hne), x ≤ Y / r := by
      have h1 : S.min' hne * ∏ x ∈ S.erase (S.min' hne), x ≤ Y := by rw [hprod]; exact hY
      have h2 : (∏ x ∈ S.erase (S.min' hne), x) * r ≤ Y := by
        rw [mul_comm]; exact le_trans (Nat.mul_le_mul_right _ hrp) h1
      exact (Nat.le_div_iff_mul_le (by omega)).2 h2
    have ih := IH (S.erase (S.min' hne)) hS' hY'
    have hstep : S.min' hne * (r - 1) ≤ (S.min' hne - 1) * r := mul_pred_le_pred_mul (by omega) hrp
    rw [← hprod, ← hprod1]
    calc S.min' hne * (∏ x ∈ S.erase (S.min' hne), x) * ((r - 1) * B)
        = (S.min' hne * (r - 1)) * ((∏ x ∈ S.erase (S.min' hne), x) * B) := by ring
      _ ≤ ((S.min' hne - 1) * r) * ((∏ x ∈ S.erase (S.min' hne), (x - 1)) * A) :=
          Nat.mul_le_mul hstep ih
      _ = (S.min' hne - 1) * (∏ x ∈ S.erase (S.min' hne), (x - 1)) * (r * A) := by ring

/-- No prime at least `71` fits below a bound smaller than `71`. -/
private lemma chain_base (Y : ℕ) (hY : Y < 71) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 71 ≤ p) → ∏ p ∈ S, p ≤ Y →
      (∏ p ∈ S, p) * 1 ≤ (∏ p ∈ S, (p - 1)) * 1 := by
  intro S hS hprod
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  · exfalso
    have h1 : p ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem _ hp
    have h2 : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => (hS x hx).1.pos)
    have h3 := Nat.le_of_dvd h2 h1
    have h4 := (hS p hp).2
    omega

/-- Distinct primes at least `17` with product below `10^21 / 3` have
`∏ p/(p-1) ≤ ∏_{17 ≤ p ≤ 67} p/(p-1) < 3/2`. -/
private lemma prod_bound17 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 17 ≤ p)
    (hY : ∏ p ∈ S, p ≤ 333333333333333333333) :
    2 * ∏ p ∈ S, p ≤ 3 * ∏ p ∈ S, (p - 1) := by
  have c13 := chain_base
    (333333333333333333333 / 17 / 19 / 23 / 29 / 31 / 37 / 41 / 43 / 47 / 53 / 59 / 61 / 67)
    (by norm_num)
  have c12 := chain_step 67 71 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c13
  have c11 := chain_step 61 67 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c12
  have c10 := chain_step 59 61 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c11
  have c9 := chain_step 53 59 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c10
  have c8 := chain_step 47 53 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c9
  have c7 := chain_step 43 47 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c8
  have c6 := chain_step 41 43 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c7
  have c5 := chain_step 37 41 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c6
  have c4 := chain_step 31 37 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c5
  have c3 := chain_step 29 31 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c4
  have c2 := chain_step 23 29 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c3
  have c1 := chain_step 19 23 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c2
  have c0 := chain_step 17 19 _ _ _ (by norm_num) (by norm_num)
    (by intro p hp h; by_contra hc; push_neg at hc; interval_cases p <;> norm_num at hp) c1
  obtain ⟨A0, B0, hAB, hB0, h⟩ : ∃ A0 B0 : ℕ, 2 * A0 ≤ 3 * B0 ∧ 0 < B0 ∧
      (∏ p ∈ S, p) * B0 ≤ (∏ p ∈ S, (p - 1)) * A0 :=
    ⟨_, _, by norm_num, by norm_num, c0 S hS hY⟩
  have h2 : (2 * ∏ p ∈ S, p) * B0 ≤ (3 * ∏ p ∈ S, (p - 1)) * B0 := by
    calc (2 * ∏ p ∈ S, p) * B0 = 2 * ((∏ p ∈ S, p) * B0) := by ring
      _ ≤ 2 * ((∏ p ∈ S, (p - 1)) * A0) := Nat.mul_le_mul_left 2 h
      _ = (∏ p ∈ S, (p - 1)) * (2 * A0) := by ring
      _ ≤ (∏ p ∈ S, (p - 1)) * (3 * B0) := Nat.mul_le_mul_left _ hAB
      _ = (3 * ∏ p ∈ S, (p - 1)) * B0 := by ring
  exact Nat.le_of_mul_le_mul_right h2 hB0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro b q hb3 h5 h7 h11 h13 hb1 hq hq3 hcop hlt
  dsimp only
  intro hn hodd hab _ h3n hcard _ _ _ _
  exfalso
  have hb0 : b ≠ 0 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hbodd : Odd b := (Nat.odd_mul.mp hodd).1
  -- every prime of b is three or at least seventeen
  have hbig : ∀ p ∈ b.primeFactors, p = 3 ∨ 17 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpb := Nat.dvd_of_mem_primeFactors hp
    by_contra hc
    push_neg at hc
    obtain ⟨hc3, hc17⟩ := hc
    interval_cases p <;> first
      | exact hc3 rfl
      | exact h5 hpb
      | exact h7 hpb
      | exact h11 hpb
      | exact h13 hpb
      | exact absurd (even_iff_two_dvd.mpr hpb) (Nat.not_even_iff_odd.mpr hbodd)
      | (norm_num at hpp)
  -- b has a prime other than three, so q > 17
  have hcard5 : 5 ≤ (b * q).primeFactors.card := by
    by_contra hc
    exact hcard (Or.inl (by omega))
  have hcardb : 1 < b.primeFactors.card := by
    have h1 := Finset.card_union_le b.primeFactors q.primeFactors
    rw [hq.primeFactors, Finset.card_singleton] at h1
    rw [Nat.primeFactors_mul hb0 hq0, hq.primeFactors] at hcard5
    omega
  obtain ⟨p, hp, hp3⟩ := Finset.exists_mem_ne hcardb 3
  have hp17 : 17 ≤ p := (hbig p hp).resolve_left hp3
  have hq17 : 17 < q := lt_of_le_of_lt hp17 (hlt p hp)
  -- three divides b exactly once
  have h3b : 3 ∣ b := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3n with h | h
    · exact h
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
      omega
  obtain ⟨m, rfl⟩ := h3b
  have hm3 : ¬ 3 ∣ m := by
    rintro ⟨k, rfl⟩
    have h9 : 3 ^ 2 ∣ 3 * (3 * k) := ⟨k, by ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hb0).mp h9
    omega
  have hm0 : m ≠ 0 := by omega
  obtain ⟨N, hN⟩ : ∃ N, N = m * q := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hnN : 3 * m * q = 3 * N := by rw [hN]; ring
  have hcop3 : Nat.Coprime 3 N := by
    rw [hN]
    apply Nat.Coprime.mul_right
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hm3
    · exact (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have hsig3 : sigma 1 3 = 4 := by
    rw [sigma_one_apply, Nat.prime_three.divisors, sum_pair (by norm_num)]
  have hsig : sigma 1 (3 * m * q) = 4 * sigma 1 N := by
    rw [hnN, isMultiplicative_sigma.map_mul_of_coprime hcop3, hsig3]
  have habN : 2 * (3 * N) < 4 * sigma 1 N := by
    have h := Nat.abundant_iff_sum_divisors.mp hab
    rw [← sigma_one_apply, hsig, hnN] at h
    exact h
  have hNle : N ≤ 333333333333333333333 := by
    rw [hnN] at hn
    norm_num at hn
    omega
  -- every prime of N is at least seventeen
  have hNpf : ∀ p ∈ N.primeFactors, p.Prime ∧ 17 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    have hpN := Nat.dvd_of_mem_primeFactors hp
    rw [hN] at hpN
    rcases (Nat.Prime.dvd_mul hpp).mp hpN with h | h
    · have hpb : p ∈ (3 * m).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, dvd_mul_of_dvd_right h 3, hb0⟩
      rcases hbig p hpb with h3 | h17
      · exact absurd (h3 ▸ h) hm3
      · exact h17
    · have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp h
      omega
  have hprodle : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd hN0 (Nat.prod_primeFactors_dvd N)
  have hratio := prod_bound17 N.primeFactors hNpf (le_trans hprodle hNle)
  have hsN := sigma_mul_prod_pred_le N hN0
  have hpos : 0 < ∏ p ∈ N.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => by have := (hNpf p hp).2; omega)
  have hfin : (2 * sigma 1 N) * ∏ p ∈ N.primeFactors, (p - 1) ≤
      (3 * N) * ∏ p ∈ N.primeFactors, (p - 1) := by
    calc (2 * sigma 1 N) * ∏ p ∈ N.primeFactors, (p - 1)
        = 2 * (sigma 1 N * ∏ p ∈ N.primeFactors, (p - 1)) := by ring
      _ ≤ 2 * (N * ∏ p ∈ N.primeFactors, p) := Nat.mul_le_mul_left 2 hsN
      _ = N * (2 * ∏ p ∈ N.primeFactors, p) := by ring
      _ ≤ N * (3 * ∏ p ∈ N.primeFactors, (p - 1)) := Nat.mul_le_mul_left N hratio
      _ = (3 * N) * ∏ p ∈ N.primeFactors, (p - 1) := by ring
  have := Nat.le_of_mul_le_mul_right hfin hpos
  omega
