import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1

-- Proof of PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H1
-- Credit: @Oceanswave

/-!
Proves `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1.H1`: establishes Euler's odd
perfect number structure theorem (`n = q^α * m^2`, `q % 4 = 1`, `α % 4 = 1`) sharpened modulo 12.
-/

open OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2 (perfect_sigma_product)

private lemma pow_mod_two_of_odd {p : ℕ} (hp : p % 2 = 1) (i : ℕ) : p ^ i % 2 = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma geom_sum_mod_two_of_odd {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_two_of_odd hp (e + 1)]
    omega

private lemma pow_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (i : ℕ) : p ^ i % 4 = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hp]

private lemma geom_sum_mod_four_of_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_mod_four_of_one hp (e + 1)]
    omega

private lemma four_dvd_geom_sum_of_three_mod_four {p : ℕ} (hp : p % 4 = 3) (k : ℕ) :
    4 ∣ ∑ i ∈ Finset.range (2 * k + 1 + 1), p ^ i := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.zero_add, pow_zero, pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p ^ (2 * k + 2) + p ^ (2 * k + 3) = p ^ (2 * k + 2) * (1 + p) := by
      rw [pow_succ]; ring
    rw [add_assoc, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
      show 2 * k + 2 + 1 = 2 * k + 3 by omega, hpair]
    exact Nat.dvd_add ih (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)

private lemma prod_odd_of_forall_odd {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, f x % 2 = 1) : (∏ x ∈ s, f x) % 2 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod,
      hf a (Finset.mem_insert_self a s),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (hd : q ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, q ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (Nat.dvd_one.mp hd) hq.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨x, hx, hqx⟩ := ih hqs
      exact ⟨x, Finset.mem_insert_of_mem hx, hqx⟩

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1.H1 := by
  classical
  intro hmain n hn hnodd hn3 hmod3
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnot4 : ¬ 4 ∣ 2 * n := by
    rintro ⟨k, hk⟩
    obtain ⟨r, hr⟩ := hnodd
    omega
  have hprod := perfect_sigma_product n hn
  let g : ℕ → ℕ := fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
  have hprod_g : (∏ p ∈ n.primeFactors, g p) = 2 * n := hprod
  have hp_odd : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      obtain ⟨r, hr⟩ := hnodd
      obtain ⟨k, hk⟩ := hpd
      omega
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rcases hprime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · exact hodd
  let O : Finset ℕ := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hO_ne : O.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ p ∈ n.primeFactors, g p % 2 = 1 := by
      intro p hp
      have hnotodd : ¬ Odd (n.factorization p) := by
        intro hodd
        have hmem : p ∈ O := Finset.mem_filter.mpr ⟨hp, hodd⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty p hmem
      have hmod := geom_sum_mod_two_of_odd (hp_odd p hp) (n.factorization p)
      have heven : n.factorization p % 2 = 0 := by
        by_contra h
        exact hnotodd ⟨n.factorization p / 2, by omega⟩
      change (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) % 2 = 1
      omega
    have hoddprod := prod_odd_of_forall_odd hall
    rw [hprod_g] at hoddprod
    omega
  have hO_le1 : O.card ≤ 1 := by
    by_contra hgt1
    have hlt : 1 < O.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hlt
    have hp₁m : p₁ ∈ n.primeFactors := (Finset.mem_filter.mp hp₁).1
    have hp₂m : p₂ ∈ n.primeFactors := (Finset.mem_filter.mp hp₂).1
    have hodd₁ : Odd (n.factorization p₁) := (Finset.mem_filter.mp hp₁).2
    have hodd₂ : Odd (n.factorization p₂) := (Finset.mem_filter.mp hp₂).2
    have h2g₁ : 2 ∣ g p₁ := by
      have hm := geom_sum_mod_two_of_odd (hp_odd p₁ hp₁m) (n.factorization p₁)
      obtain ⟨r, hr⟩ := hodd₁
      exact Nat.dvd_of_mod_eq_zero (by change (∑ i ∈ _, _) % 2 = 0; omega)
    have h2g₂ : 2 ∣ g p₂ := by
      have hm := geom_sum_mod_two_of_odd (hp_odd p₂ hp₂m) (n.factorization p₂)
      obtain ⟨r, hr⟩ := hodd₂
      exact Nat.dvd_of_mod_eq_zero (by change (∑ i ∈ _, _) % 2 = 0; omega)
    have hmul_dvd : g p₁ * g p₂ ∣ 2 * n := by
      rw [← hprod_g, ← Finset.mul_prod_erase _ g hp₁m]
      have hp₂_er : p₂ ∈ n.primeFactors.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂m⟩
      rw [← Finset.mul_prod_erase _ g hp₂_er, ← mul_assoc]
      exact dvd_mul_right _ _
    exact hnot4 (dvd_trans (mul_dvd_mul h2g₁ h2g₂) hmul_dvd)
  have hO_card1 : O.card = 1 := by
    have hpos : 0 < O.card := Finset.card_pos.mpr hO_ne
    omega
  obtain ⟨q, hOq⟩ := Finset.card_eq_one.mp hO_card1
  have hq_O : q ∈ O := by rw [hOq]; exact Finset.mem_singleton_self q
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq_O).1
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd_exp : Odd (n.factorization q) := (Finset.mem_filter.mp hq_O).2
  set α : ℕ := n.factorization q
  have hgq_dvd : g q ∣ 2 * n := by
    rw [← hprod_g]
    exact Finset.dvd_prod_of_mem g hq_mem
  have hgq_not4 : ¬ 4 ∣ g q := fun h4 => hnot4 (dvd_trans h4 hgq_dvd)
  have hq_mod4 : q % 4 = 1 := by
    have hq2 := hp_odd q hq_mem
    by_contra hne1
    have hq3 : q % 4 = 3 := by omega
    obtain ⟨k, hk⟩ := hq_odd_exp
    have h4 : 4 ∣ g q := by
      change 4 ∣ ∑ i ∈ Finset.range (α + 1), q ^ i
      rw [hk]
      exact four_dvd_geom_sum_of_three_mod_four hq3 k
    exact hgq_not4 h4
  have hα_mod4 : α % 4 = 1 := by
    have hm4 := geom_sum_mod_four_of_one hq_mod4 α
    have h2gq : 2 ∣ g q := by
      have hm2 := geom_sum_mod_two_of_odd (hp_odd q hq_mem) α
      obtain ⟨r, hr⟩ := hq_odd_exp
      exact Nat.dvd_of_mod_eq_zero (by
        change (∑ i ∈ Finset.range (α + 1), q ^ i) % 2 = 0
        rw [hm2]
        omega)
    have hgq4 : g q % 4 = 2 := by
      obtain ⟨t, ht⟩ := h2gq
      have hnt : t % 2 ≠ 0 := by
        intro h0
        exact hgq_not4 ⟨t / 2, by omega⟩
      omega
    change (∑ i ∈ Finset.range (α + 1), q ^ i) % 4 = 2 at hgq4
    omega
  have hq_ne3 : q ≠ 3 := by
    intro h3
    subst h3
    obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hq_mem
    omega
  have hq_mod3 : q % 3 = 1 := by
    have hq_not0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have h3eq : 3 = q := (Nat.prime_dvd_prime_iff_eq (by decide) hq_prime).mp h3q
      exact hq_ne3 h3eq.symm
    by_contra hne1
    have hq2 : q % 3 = 2 := by omega
    have hev := (hmod3 q hq_mem).1 hq2
    obtain ⟨r, hr⟩ := hev
    obtain ⟨s, hs⟩ := hq_odd_exp
    omega
  have hq_mod12 : q % 12 = 1 := by omega
  have hα_mod3 : α % 3 ≠ 2 := by
    intro h2
    exact (hmod3 q hq_mem).2 hq_mod3 (Nat.dvd_of_mod_eq_zero (by omega))
  let m : ℕ := ∏ p ∈ n.primeFactors.erase q, p ^ (n.factorization p / 2)
  have hmsq : m ^ 2 = ∏ p ∈ n.primeFactors.erase q, p ^ n.factorization p := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hnot_odd : ¬ Odd (n.factorization p) := by
      intro hodd
      have hmem : p ∈ O := Finset.mem_filter.mpr ⟨hp_mem, hodd⟩
      rw [hOq, Finset.mem_singleton] at hmem
      exact hp_ne hmem
    have h2div : n.factorization p / 2 * 2 = n.factorization p := by
      by_contra hne
      exact hnot_odd ⟨n.factorization p / 2, by omega⟩
    rw [← pow_mul, h2div]
  have hn_eq : n = q ^ α * m ^ 2 := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hfac.symm
      _ = q ^ n.factorization q * ∏ p ∈ n.primeFactors.erase q, p ^ n.factorization p :=
          (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) hq_mem).symm
      _ = q ^ α * m ^ 2 := by rw [hmsq]
  have hq_ndvd_m : ¬ q ∣ m := by
    intro hqm
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq_prime hqm
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hqp' : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp'
    exact (Finset.mem_erase.mp hp).1 heq.symm
  have hm_dvd_n : m ∣ n := by
    rw [hn_eq, sq, ← mul_assoc]
    exact dvd_mul_left m (q ^ α * m)
  have hm_odd : Odd m := by
    by_contra hnot
    have h2m : 2 ∣ m := ⟨m / 2, by
      by_contra h
      exact hnot ⟨m / 2, by omega⟩⟩
    obtain ⟨k, hk⟩ := dvd_trans h2m hm_dvd_n
    obtain ⟨r, hr⟩ := hnodd
    omega
  have hm_not3 : ¬ 3 ∣ m := by
    intro h3m
    obtain ⟨k, hk⟩ := dvd_trans h3m hm_dvd_n
    omega
  have hn_mod12 : n % 12 = 1 := by
    have hqa4 : q ^ α % 4 = 1 := pow_mod_four_of_one hq_mod4 α
    have hm2_4 : m ^ 2 % 4 = 1 := by
      obtain ⟨r, hr⟩ := hm_odd
      have : m ^ 2 = 4 * (r * r + r) + 1 := by rw [hr]; ring
      omega
    have hn4 : n % 4 = 1 := by
      rw [hn_eq, Nat.mul_mod, hqa4, hm2_4]
    omega
  exact hmain n q α m hn hq_prime hq_mod12 hα_mod4 hα_mod3 hq_ndvd_m hm_odd hm_not3
    hn_eq hn_mod12 hmod3
