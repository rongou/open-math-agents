import OMAReductions.R_oeis_a164901_R1

-- Step oeis-a164901.R1.H1: hypothesis H1 of reduction oeis-a164901.R1.
-- Credit: @MBimrose
--
-- A composite term is a square of a prime: if `t` were a composite term with
-- a smaller prime factor `p`, then `p^2 < t`, and every prime divisor of `p^2`
-- divides `t`, so the crossing argument would make `p^2` a term.  The two
-- terms `p` and `p^2` would then reject `t` itself.  Hence `t = p^2`, and
-- `p ≠ 3` gives `3 ∣ p^2 + 2`, contradicting primality of `t + 2`.


/-!
# Structural lemmas for composite terms of A164901

Main result: every proper divisor `m > 1` of a term is again a term.
Consequently a composite term is a product of two (not necessarily distinct)
primes, both of which are terms.  These are unconditional structural facts,
not the open Wilson observation.
-/

namespace OMA.R_oeis_a164901_R1

open OMA.S_oeis_a164901

theorem one_le_of_isTerm {a : ℕ → ℕ} (ha : IsA164901 a) {x : ℕ} (hx : IsTerm a x) : 1 ≤ x := by
  obtain ⟨n, hn, rfl⟩ := hx
  exact le_trans hn (ge_self ha n hn)

/-- If `t` is a term, every divisor `m` with `1 < m < t` is also a term. -/
theorem isTerm_of_dvd {a : ℕ → ℕ} (ha : IsA164901 a) {t m : ℕ}
    (ht : IsTerm a t) (hm : m ∣ t) (hm1 : 1 < m) (hmt : m < t) : IsTerm a m := by
  obtain ⟨N, hN1, hNt⟩ := ht
  have ht2 : 2 < t := by omega
  have hN3 : 3 ≤ N := by
    by_contra h
    have hN : N = 1 ∨ N = 2 := by omega
    rcases hN with rfl | rfl
    · rw [ha.1] at hNt
      omega
    · rw [ha.2.1] at hNt
      omega
  by_contra hnot
  have hne : ∀ k, 1 ≤ k → a k ≠ m := by
    intro k hk heq
    exact hnot ⟨k, hk, heq⟩
  have hex : ∃ n, 1 ≤ n ∧ m < a n := ⟨N, hN1, by rwa [hNt]⟩
  let n := Nat.find hex
  have hn : 1 ≤ n ∧ m < a n := Nat.find_spec hex
  have hn1 : 1 ≤ n := hn.1
  have hmn : m < a n := hn.2
  have hmin : ∀ k, 1 ≤ k → k < n → a k ≤ m := by
    intro k hk hkn
    have h := Nat.find_min hex hkn
    simp only [not_and, not_lt] at h
    exact h hk
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1, ha.1] at hmn
      omega
    · exact h
  have hprev : a (n - 1) < m := by
    have hle := hmin (n - 1) (by omega) (by omega)
    have hne' := hne (n - 1) (by omega)
    omega
  have hn3 : 3 ≤ n := by
    by_contra h
    have h2 : n = 2 := by omega
    rw [h2, ha.2.1] at hmn
    omega
  have hl := ha.2.2 n hn3
  have hfail : ¬ ∀ i j : ℕ, 1 ≤ i → i < j → j < n → Nat.Coprime m (a i + a j) := by
    intro hc
    have hmem : m ∈ {m : ℕ | a (n - 1) < m ∧
        ∀ i j : ℕ, 1 ≤ i → i < j → j < n → Nat.Coprime m (a i + a j)} :=
      ⟨hprev, hc⟩
    have hle := hl.2 hmem
    omega
  push_neg at hfail
  obtain ⟨i, j, hi, hij, hjn, hcop⟩ := hfail
  have hj1 : 1 ≤ j := by omega
  have hjle : a j ≤ m := hmin j hj1 hjn
  have hjne : a j ≠ m := hne j hj1
  have hjm : a j < m := by omega
  have him : a i < m := lt_trans (lt_of_idx_lt ha hi hij) hjm
  have hjt : a j < t := by omega
  have hjN : j < N := by
    by_contra h
    have hNj : N ≤ j := by omega
    have hle := le_of_idx_le ha hN1 hNj
    rw [hNt] at hle
    omega
  have hgcd : Nat.gcd m (a i + a j) ≠ 1 := hcop
  have hgcdpos : 0 < Nat.gcd m (a i + a j) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgcd1 : 1 < Nat.gcd m (a i + a j) := by omega
  obtain ⟨q, hqprime, hqgcd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd m (a i + a j) ≠ 1)
  have hqm : q ∣ m := hqgcd.trans (Nat.gcd_dvd_left _ _)
  have hqs : q ∣ a i + a j := hqgcd.trans (Nat.gcd_dvd_right _ _)
  have hqt : q ∣ t := hqm.trans hm
  have hcopT : Nat.Coprime t (a i + a j) := by
    simpa only [hNt] using (cop ha hN3 hi hij hjN)
  have hqgcdT : q ∣ Nat.gcd t (a i + a j) := Nat.dvd_gcd hqt hqs
  rw [hcopT.gcd_eq_one] at hqgcdT
  exact hqprime.not_dvd_one hqgcdT

/-- The coprimality condition for a term, expressed through two smaller terms. -/
theorem cop_of_terms_lt {a : ℕ → ℕ} (ha : IsA164901 a) {t x y : ℕ}
    (ht : IsTerm a t) (hx : IsTerm a x) (hy : IsTerm a y)
    (hxy : x < y) (hyt : y < t) : Nat.Coprime t (x + y) := by
  have hx1 : 1 ≤ x := one_le_of_isTerm ha hx
  have ht2 : 2 < t := by omega
  obtain ⟨i, hi1, hix⟩ := hx
  obtain ⟨j, hj1, hjy⟩ := hy
  obtain ⟨N, hN1, hNt⟩ := ht
  have hij : i < j := by
    by_contra h
    rcases Nat.lt_or_ge j i with h' | h'
    · have hlt := lt_of_idx_lt ha hj1 h'
      omega
    · have heq : j = i := by omega
      subst heq
      omega
  have hjN : j < N := by
    by_contra h
    have hNj : N ≤ j := by omega
    have hle := le_of_idx_le ha hN1 hNj
    omega
  have hN3 : 3 ≤ N := by
    by_contra h
    have hN : N = 1 ∨ N = 2 := by omega
    rcases hN with rfl | rfl
    · rw [ha.1] at hNt
      omega
    · rw [ha.2.1] at hNt
      omega
  rw [← hNt, ← hix, ← hjy]
  exact cop ha hN3 hi1 hij hjN

/-- A prime dividing a term cannot divide a second, smaller term. -/
theorem false_of_prime_dvd_two_terms {a : ℕ → ℕ} (ha : IsA164901 a) {t p s : ℕ}
    (ht : IsTerm a t) (hp : p.Prime) (hpt : p ∣ t)
    (hpterm : IsTerm a p) (hs : IsTerm a s) (hps : p ∣ s)
    (hst : s < t) (hsp : s ≠ p) : False := by
  have hs1 : 1 ≤ s := one_le_of_isTerm ha hs
  have hple : p ≤ s := Nat.le_of_dvd (by omega) hps
  have hplt : p < s := by omega
  have hc := cop_of_terms_lt ha ht hpterm hs hplt hst
  have hpd : p ∣ p + s := dvd_add (dvd_refl p) hps
  have hgd : p ∣ Nat.gcd t (p + s) := Nat.dvd_gcd hpt hpd
  rw [hc.gcd_eq_one] at hgd
  exact hp.not_dvd_one hgd

/-- A composite term is a product of two primes, both of which are terms. -/
theorem composite_term_eq_mul_prime {a : ℕ → ℕ} (ha : IsA164901 a) {t : ℕ}
    (ht : IsTerm a t) (ht1 : 1 < t) (htnp : ¬ t.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ t = p * q ∧ IsTerm a p ∧ IsTerm a q := by
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hpt_lt : p < t := by
    rcases Nat.lt_or_ge p t with h | h
    · exact h
    · have hle : p ≤ t := Nat.le_of_dvd (by omega) hpt
      have hpe : p = t := by omega
      subst hpe
      exact absurd hp htnp
  have hpterm : IsTerm a p := isTerm_of_dvd ha ht hpt hp.one_lt hpt_lt
  have hpt0 := hpt
  obtain ⟨m, htm⟩ := hpt0
  have hm1 : 1 < m := by
    have h : p * 1 < p * m := by
      rw [← htm]
      simpa using hpt_lt
    exact (Nat.mul_lt_mul_left hp.pos).mp h
  have hmnp : m.Prime := by
    by_contra hmp
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqm_lt : q < m := by
      rcases Nat.lt_or_ge q m with h | h
      · exact h
      · have hle : q ≤ m := Nat.le_of_dvd (by omega) hqm
        have hqe : q = m := by omega
        exact absurd (hqe ▸ hq) hmp
    obtain ⟨k, hk⟩ := hqm
    have hk1 : 1 < k := by
      have h : q * 1 < q * k := by
        rw [← hk]
        simpa using hqm_lt
      exact (Nat.mul_lt_mul_left hq.pos).mp h
    have hpq_dvd : p * q ∣ t := by
      rw [htm, hk]
      exact ⟨k, by ring⟩
    have hpq_lt : p * q < t := by
      rw [htm, hk]
      have hqpos : 0 < q := hq.pos
      have hqk : q < q * k := by
        have h := Nat.mul_lt_mul_of_pos_left hk1 hqpos
        simpa using h
      exact Nat.mul_lt_mul_of_pos_left hqk hp.pos
    have hpq_gt1 : 1 < p * q := by
      have hp1 : 1 < p := hp.one_lt
      have hq1 : 1 < q := hq.one_lt
      nlinarith
    have hpqterm : IsTerm a (p * q) := isTerm_of_dvd ha ht hpq_dvd hpq_gt1 hpq_lt
    have hpq_ne : p * q ≠ p := by
      have hq1 : 1 < q := hq.one_lt
      have hp0 : 0 < p := hp.pos
      nlinarith
    exact false_of_prime_dvd_two_terms ha ht hp hpt hpterm hpqterm
      (dvd_mul_right p q) hpq_lt hpq_ne
  have hmdvd : m ∣ t := by
    rw [htm]
    exact ⟨p, by ring⟩
  have hmlt : m < t := by
    rw [htm]
    have hp1 : 1 < p := hp.one_lt
    have hmpos : 0 < m := by omega
    have h := Nat.mul_lt_mul_of_pos_right hp1 hmpos
    simpa using h
  have hmterm : IsTerm a m := isTerm_of_dvd ha ht hmdvd hmnp.one_lt hmlt
  exact ⟨p, m, hp, hmnp, htm, hpterm, hmterm⟩

/-- A number below a term is itself a term as soon as all its prime divisors
divide that term.  This generalizes `isTerm_of_dvd`, where the hypothesis is
`m ∣ t`. -/
theorem isTerm_of_lt_of_forall_prime_dvd {a : ℕ → ℕ} (ha : IsA164901 a) {t m : ℕ}
    (ht : IsTerm a t) (hmt : m < t) (hm1 : 1 < m)
    (hdiv : ∀ q, q.Prime → q ∣ m → q ∣ t) : IsTerm a m := by
  obtain ⟨N, hN1, hNt⟩ := ht
  have ht2 : 2 < t := by omega
  have hN3 : 3 ≤ N := by
    by_contra h
    have hN : N = 1 ∨ N = 2 := by omega
    rcases hN with rfl | rfl
    · rw [ha.1] at hNt
      omega
    · rw [ha.2.1] at hNt
      omega
  by_contra hnot
  have hne : ∀ k, 1 ≤ k → a k ≠ m := by
    intro k hk heq
    exact hnot ⟨k, hk, heq⟩
  have hex : ∃ n, 1 ≤ n ∧ m < a n := ⟨N, hN1, by rwa [hNt]⟩
  let n := Nat.find hex
  have hn : 1 ≤ n ∧ m < a n := Nat.find_spec hex
  have hn1 : 1 ≤ n := hn.1
  have hmn : m < a n := hn.2
  have hmin : ∀ k, 1 ≤ k → k < n → a k ≤ m := by
    intro k hk hkn
    have h := Nat.find_min hex hkn
    simp only [not_and, not_lt] at h
    exact h hk
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have h1 : n = 1 := by omega
      rw [h1, ha.1] at hmn
      omega
    · exact h
  have hprev : a (n - 1) < m := by
    have hle := hmin (n - 1) (by omega) (by omega)
    have hne' := hne (n - 1) (by omega)
    omega
  have hn3 : 3 ≤ n := by
    by_contra h
    have h2 : n = 2 := by omega
    rw [h2, ha.2.1] at hmn
    omega
  have hl := ha.2.2 n hn3
  have hfail : ¬ ∀ i j : ℕ, 1 ≤ i → i < j → j < n → Nat.Coprime m (a i + a j) := by
    intro hc
    have hmem : m ∈ {m : ℕ | a (n - 1) < m ∧
        ∀ i j : ℕ, 1 ≤ i → i < j → j < n → Nat.Coprime m (a i + a j)} :=
      ⟨hprev, hc⟩
    have hle := hl.2 hmem
    omega
  push_neg at hfail
  obtain ⟨i, j, hi, hij, hjn, hcop⟩ := hfail
  have hj1 : 1 ≤ j := by omega
  have hjle : a j ≤ m := hmin j hj1 hjn
  have hjne : a j ≠ m := hne j hj1
  have hjm : a j < m := by omega
  have hjt : a j < t := by omega
  have hjN : j < N := by
    by_contra h
    have hNj : N ≤ j := by omega
    have hle := le_of_idx_le ha hN1 hNj
    rw [hNt] at hle
    omega
  have hgcd : Nat.gcd m (a i + a j) ≠ 1 := hcop
  have hgcdpos : 0 < Nat.gcd m (a i + a j) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgcd1 : 1 < Nat.gcd m (a i + a j) := by omega
  obtain ⟨q, hqprime, hqgcd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd m (a i + a j) ≠ 1)
  have hqm : q ∣ m := hqgcd.trans (Nat.gcd_dvd_left _ _)
  have hqs : q ∣ a i + a j := hqgcd.trans (Nat.gcd_dvd_right _ _)
  have hqt : q ∣ t := hdiv q hqprime hqm
  have hcopT : Nat.Coprime t (a i + a j) := by
    simpa only [hNt] using (cop ha hN3 hi hij hjN)
  have hqgcdT : q ∣ Nat.gcd t (a i + a j) := Nat.dvd_gcd hqt hqs
  rw [hcopT.gcd_eq_one] at hqgcdT
  exact hqprime.not_dvd_one hqgcdT

/-- A composite term is the square of a prime term. -/
theorem composite_term_is_square {a : ℕ → ℕ} (ha : IsA164901 a) {t : ℕ}
    (ht : IsTerm a t) (ht1 : 1 < t) (htnp : ¬ t.Prime) :
    ∃ p : ℕ, p.Prime ∧ t = p ^ 2 ∧ IsTerm a p := by
  obtain ⟨p, q, hp, hq, htpq, hpterm, hqterm⟩ :=
    composite_term_eq_mul_prime ha ht ht1 htnp
  rcases Nat.lt_trichotomy p q with hpq | heq | hqp
  · have hp2_lt : p ^ 2 < t := by
      rw [htpq]
      nlinarith [hp.pos]
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
    have hp2_dvd : ∀ r, r.Prime → r ∣ p ^ 2 → r ∣ t := by
      intro r hr hrp
      have hrp' : r ∣ p * p := by simpa [pow_two] using hrp
      have hr_eq : r = p := by
        rcases (hr.dvd_mul.mp hrp') with h | h
        · rcases (Nat.dvd_prime hp).mp h with h1 | h1
          · exact absurd h1 hr.ne_one
          · exact h1
        · rcases (Nat.dvd_prime hp).mp h with h1 | h1
          · exact absurd h1 hr.ne_one
          · exact h1
      rw [hr_eq, htpq]
      exact dvd_mul_right p q
    have hp2term : IsTerm a (p ^ 2) :=
      isTerm_of_lt_of_forall_prime_dvd ha ht hp2_lt hp2_gt1 hp2_dvd
    have hp2_ne : p ^ 2 ≠ p := by nlinarith [hp.one_lt]
    exact (false_of_prime_dvd_two_terms ha ht hp (by rw [htpq]; exact dvd_mul_right p q)
      hpterm hp2term (by rw [pow_two]; exact dvd_mul_right p p) hp2_lt hp2_ne).elim
  · subst heq
    exact ⟨p, hp, by simpa [pow_two] using htpq, hpterm⟩
  · have hq2_lt : q ^ 2 < t := by
      rw [htpq]
      nlinarith [hq.pos]
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith [hq.one_lt]
    have hq2_dvd : ∀ r, r.Prime → r ∣ q ^ 2 → r ∣ t := by
      intro r hr hrp
      have hrp' : r ∣ q * q := by simpa [pow_two] using hrp
      have hr_eq : r = q := by
        rcases (hr.dvd_mul.mp hrp') with h | h
        · rcases (Nat.dvd_prime hq).mp h with h1 | h1
          · exact absurd h1 hr.ne_one
          · exact h1
        · rcases (Nat.dvd_prime hq).mp h with h1 | h1
          · exact absurd h1 hr.ne_one
          · exact h1
      rw [hr_eq, htpq]
      exact dvd_mul_left q p
    have hq2term : IsTerm a (q ^ 2) :=
      isTerm_of_lt_of_forall_prime_dvd ha ht hq2_lt hq2_gt1 hq2_dvd
    have hq2_ne : q ^ 2 ≠ q := by nlinarith [hq.one_lt]
    exact (false_of_prime_dvd_two_terms ha ht hq (by rw [htpq]; exact dvd_mul_left q p)
      hqterm hq2term (by rw [pow_two]; exact dvd_mul_right q q) hq2_lt hq2_ne).elim

/-- H1 holds: a term `t ≠ 1` with `t + 2` prime is prime. -/
theorem H1_proof : H1 := by
  intro a ha t ht ht1 hprime
  by_contra htnp
  have ht1' : 1 < t := by
    have h1 := one_le_of_isTerm ha ht
    omega
  obtain ⟨p, hp, htp, hpterm⟩ := composite_term_is_square ha ht ht1' htnp
  have hp3 : p ≠ 3 := by
    intro h
    subst h
    obtain ⟨n, hn, hna⟩ := hpterm
    have h3 := not_three_dvd ha n hn
    rw [hna] at h3
    exact h3 (dvd_refl 3)
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hz : p % 3 ≠ 0 := by
      intro hz
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hp).mp h3p with h | h
      · norm_num at h
      · exact hp3 h.symm
    omega
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have hdiv : 3 ∣ p ^ 2 + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hsq]
  rw [htp] at hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · norm_num at h
  · have hp2 : 2 ≤ p := by have := hp.one_lt; omega
    nlinarith

end OMA.R_oeis_a164901_R1

theorem OMA.solution : OMA.R_oeis_a164901_R1.H1 :=
  OMA.R_oeis_a164901_R1.H1_proof
