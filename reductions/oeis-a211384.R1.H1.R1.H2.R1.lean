import OMAReductions.R_oeis_a211384_R1_H1_R1

-- Reduction oeis-a211384.R1.H1.R1.H2.R1 of step oeis-a211384.R1.H1.R1.H2
-- Credit: @woud420

namespace OMA.R_oeis_a211384_R1_H1_R1_H2_R1

open OMA.S_oeis_a211384
open OMA.R_oeis_a211384_R1_H1_R1

private theorem a2 : a 2 = 3 := by decide

private theorem a3 : a 3 = 4 := by decide

private theorem a4 : a 4 = 6 := by decide

/-- Non-coprime terms at divisors of consecutive indices obstruct the next candidate. -/
theorem non_coprime_divisor_obstruction {n d e : ℕ} (hlt : d < n)
    (hd : d ∣ n) (he : e ∣ n - 1) (hbad : ¬ Nat.Coprime (a d) (a e)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  obtain ⟨m, hm⟩ := hd
  have hm1 : m ≠ 1 := by
    intro heq
    rw [heq, mul_one] at hm
    omega
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd hm1
  have heq : n = (d * t) * p := by rw [hm, ht]; ac_rfl
  have hp_n : p ∣ n := heq ▸ dvd_mul_left _ _
  have hnq : n / p = d * t := by rw [heq, Nat.mul_div_cancel _ hp.pos]
  have hdterm : a d ∣ a (n / p) := by
    apply term_dvd
    rw [hnq]
    exact dvd_mul_right _ _
  have heterm : a e ∣ a (n - 1) := term_dvd he
  refine ⟨p, hp, hp_n, ?_⟩
  intro h
  apply hbad
  have hcop : Nat.Coprime (a (n - 1) + 1) (a (n - 1)) := by simp
  exact hcop.of_dvd (dvd_trans hdterm h) heterm

/-- A multiple of 3 immediately after a multiple of 4 cannot be a unit increase. -/
theorem three_four_obstruction {n : ℕ} (hn : 4 ≤ n) (h3 : 3 ∣ n) (h4 : 4 ∣ n - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  apply non_coprime_divisor_obstruction (d := 3) (e := 4) (by omega) h3 h4
  rw [a3, a4]
  decide

/-- A proper divisor with a term divisible by 3 obstructs the next candidate. -/
theorem divisible_term_obstruction {n d : ℕ} (hodd : ¬ 2 ∣ n) (hlt : d < n)
    (hd : d ∣ n) (h3 : 3 ∣ a d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  have heven : 2 ∣ n - 1 := by omega
  have hnot : ¬ Nat.Coprime (a d) (a 2) := by
    intro hc
    have h32 : 3 ∣ a 2 := by rw [a2]
    have h := Nat.dvd_gcd h3 h32
    rw [hc.gcd_eq_one] at h
    exact (by decide : ¬ 3 ∣ 1) h
  exact non_coprime_divisor_obstruction hlt hd heven hnot

set_option maxRecDepth 8192 in
private theorem a21 : a 21 = 156 := by decide

/-- In particular, every odd multiple of 21 beyond 21 is covered. -/
theorem divisible_by_21 {n : ℕ} (hn : 26 ≤ n) (hodd : ¬ 2 ∣ n) (h21 : 21 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  exact divisible_term_obstruction hodd (by omega) h21 (by rw [a21]; decide)

lemma term_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn3 : 3 ≤ n
    · let L := n.properDivisors.lcm a
      have hL : 0 < L := by
        apply Nat.pos_of_ne_zero
        apply Finset.lcm_ne_zero_iff.mpr
        intro d hd
        have hdpos := Nat.pos_of_mem_properDivisors hd
        have hdlt := (Nat.mem_properDivisors.mp hd).2
        exact Nat.ne_of_gt (ih d hdlt hdpos)
      rw [recurrence n hn3]
      exact Nat.mul_pos (Nat.succ_pos _) hL
    · have : n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl <;> decide

lemma term_step (n : ℕ) : a n < a (n + 1) := by
  by_cases hn : 2 ≤ n
  · let L := (n + 1).properDivisors.lcm a
    have hL : 0 < L := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact Nat.ne_of_gt (term_pos d (Nat.pos_of_mem_properDivisors hd))
    have hmod := Nat.mod_lt (a n) hL
    have hdiv := Nat.mod_add_div (a n) L
    rw [Nat.mul_comm L (a n / L)] at hdiv
    rw [recurrence (n + 1) (by omega), Nat.add_sub_cancel]
    change a n < (a n / L + 1) * L
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> decide

lemma term_strictMono : StrictMono a := strictMono_nat_of_lt_succ term_step

theorem prime_candidate_obstruction {n : ℕ} (hn : 2 ≤ n) (hnprime : ¬ n.Prime)
    (hcandidate : (a (n - 1) + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hpdiv : p ∣ n := ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h
    subst q
    simp at hq
    omega
  have hq1 : q ≠ 1 := by
    intro h
    subst q
    simp at hq
    apply hnprime
    rw [hq]
    exact hp
  have hqge : 2 ≤ q := by omega
  have hdiv : n / p = q := by rw [hq, Nat.mul_comm, Nat.mul_div_cancel _ hp.pos]
  have hqprev : q ≤ n - 1 := by
    have hlt := Nat.div_lt_self (show 0 < n by omega) hp.one_lt
    rw [hdiv] at hlt
    omega
  have hlow : 1 < a q := by
    have h := term_strictMono.monotone hqge
    have ha2 : a 2 = 3 := by decide
    rw [ha2] at h
    omega
  have hupp : a q ≤ a (n - 1) := term_strictMono.monotone hqprev
  refine ⟨p, hp, hpdiv, ?_⟩
  intro hd
  rw [hdiv] at hd
  rcases (Nat.dvd_prime hcandidate).mp hd with heq | heq <;> omega


lemma prime_dvd_large_divisor_of_power {r v k : ℕ} (hr : r.Prime)
    (hv : 1 < v) (hvd : v ∣ r ^ k) : r ∣ v := by
  obtain ⟨j, _, heq⟩ := (Nat.dvd_prime_pow hr).mp hvd
  have hj : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at heq
    omega
  rw [heq]
  exact dvd_pow_self r hj

theorem prime_power_coprime_obstruction {n d e : ℕ} (hn : 3 ≤ n)
    (hd2 : 2 ≤ d) (he2 : 2 ≤ e) (hd : d ∣ n) (he : e ∣ n)
    (hcop : Nat.Coprime (a d) (a e)) (hpow : IsPrimePow (a (n - 1) + 1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  by_contra hnone
  have hall : ∀ p : ℕ, p.Prime → p ∣ n → a (n / p) ∣ a (n - 1) + 1 := by
    intro p hp hpdiv
    by_contra hbad
    exact hnone ⟨p, hp, hpdiv, hbad⟩
  have hunit := (unit_iff_prime_cofactors hn).mpr hall
  have hda : a d ∣ a (n - 1) + 1 := by rw [← hunit]; exact term_dvd hd
  have hea : a e ∣ a (n - 1) + 1 := by rw [← hunit]; exact term_dvd he
  have ha2 : a 2 = 3 := by decide
  have had : 1 < a d := by
    have h := term_strictMono.monotone hd2
    rw [ha2] at h
    omega
  have hae : 1 < a e := by
    have h := term_strictMono.monotone he2
    rw [ha2] at h
    omega
  obtain ⟨r, k, hr, _, hEq⟩ := (isPrimePow_nat_iff _).mp hpow
  rw [← hEq] at hda hea
  have hrd : r ∣ a d := prime_dvd_large_divisor_of_power hr had hda
  have hre : r ∣ a e := prime_dvd_large_divisor_of_power hr hae hea
  exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hre)

/-- Divisors of a prime power form a chain under divisibility. -/
theorem prime_power_divisors_comparable {t x y : ℕ} (hpow : IsPrimePow t)
    (hx : x ∣ t) (hy : y ∣ t) : x ∣ y ∨ y ∣ x := by
  obtain ⟨r, k, hr, _, heq⟩ := (isPrimePow_nat_iff _).mp hpow
  rw [← heq] at hx hy
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp hx
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp hy
  rcases le_total i j with h | h
  · exact Or.inl (pow_dvd_pow r h)
  · exact Or.inr (pow_dvd_pow r h)

/-- Incomparable divisor terms rule out a prime-power sequence value. -/
theorem incomparable_divisors_not_prime_power {n d e : ℕ} (hd : d ∣ n) (he : e ∣ n)
    (hbad : ¬ (a d ∣ a e ∨ a e ∣ a d)) : ¬ IsPrimePow (a n) := by
  intro hpow
  exact hbad (prime_power_divisors_comparable hpow (term_dvd hd) (term_dvd he))

private theorem a5 : a 5 = 7 := by decide

set_option maxRecDepth 8192 in
private theorem a11 : a 11 = 22 := by decide

private theorem three_five_incomparable : ¬ (a 3 ∣ a 5 ∨ a 5 ∣ a 3) := by
  rw [a3, a5]
  decide

private theorem three_eleven_incomparable : ¬ (a 3 ∣ a 11 ∨ a 11 ∣ a 3) := by
  rw [a3, a11]
  decide

/-- No term with index divisible by 15 is a prime power. -/
theorem multiple_15_not_prime_power {n : ℕ} (hn : 15 ∣ n) : ¬ IsPrimePow (a n) := by
  exact incomparable_divisors_not_prime_power
    (dvd_trans (by decide : 3 ∣ 15) hn) (dvd_trans (by decide : 5 ∣ 15) hn)
    three_five_incomparable

/-- No term with index divisible by 33 is a prime power. -/
theorem multiple_33_not_prime_power {n : ℕ} (hn : 33 ∣ n) : ¬ IsPrimePow (a n) := by
  exact incomparable_divisors_not_prime_power
    (dvd_trans (by decide : 3 ∣ 33) hn) (dvd_trans (by decide : 11 ∣ 33) hn)
    three_eleven_incomparable

/-- A prime-power candidate is obstructed by two incomparable divisor terms. -/
theorem prime_power_incomparable_obstruction {n d e : ℕ} (hn : 3 ≤ n)
    (hd : d ∣ n) (he : e ∣ n) (hbad : ¬ (a d ∣ a e ∨ a e ∣ a d))
    (hpow : IsPrimePow (a (n - 1) + 1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1 := by
  by_contra hnone
  have hall : ∀ p : ℕ, p.Prime → p ∣ n → a (n / p) ∣ a (n - 1) + 1 := by
    intro p hp hpdiv
    by_contra hbadp
    exact hnone ⟨p, hp, hpdiv, hbadp⟩
  have hunit := (unit_iff_prime_cofactors hn).mpr hall
  apply incomparable_divisors_not_prime_power hd he hbad
  rw [hunit]
  exact hpow

/-- Odd indices not divisible by 3 with a candidate that is not a prime power. -/
def H1 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n →
  ¬ IsPrimePow (a (n - 1) + 1) → ¬ 3 ∣ n →
  (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- Odd indices divisible by 3 with a candidate that is not a prime power. -/
def H2 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n →
  ¬ IsPrimePow (a (n - 1) + 1) → 3 ∣ n → ¬ 4 ∣ n - 1 →
  (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

/-- Composite prime-power candidates when the divisor terms form a divisibility chain. -/
def H3 : Prop := ∀ n : ℕ, 26 ≤ n → ¬ 2 ∣ n → ¬ IsPrimePow n →
  ¬ (a (n - 1) + 1).Prime → IsPrimePow (a (n - 1) + 1) →
  ¬ 15 ∣ n → ¬ 33 ∣ n →
  (∀ d e : ℕ, d ∣ n → e ∣ n → a d ∣ a e ∨ a e ∣ a d) →
  (∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1))) →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ a (n / p) ∣ a (n - 1) + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a211384_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn hodd hpow
  by_cases hp : (a (n - 1) + 1).Prime
  · exact prime_candidate_obstruction (by omega) (fun h => hpow h.isPrimePow) hp
  · by_cases hbad : ∃ d : ℕ, d < n ∧ d ∣ n ∧ ¬ Nat.Coprime (a d) (a (n - 1))
    · obtain ⟨d, hlt, hdvd, hcop⟩ := hbad
      exact non_coprime_divisor_obstruction hlt hdvd dvd_rfl hcop
    · have hnone : ∀ d : ℕ, d < n → d ∣ n → Nat.Coprime (a d) (a (n - 1)) := by
        intro d hlt hdvd
        by_contra hcop
        exact hbad ⟨d, hlt, hdvd, hcop⟩
      by_cases hpw : IsPrimePow (a (n - 1) + 1)
      · by_cases hcert : ∃ d e : ℕ, d ∣ n ∧ e ∣ n ∧ ¬ (a d ∣ a e ∨ a e ∣ a d)
        · obtain ⟨d, e, hd, he, hc⟩ := hcert
          exact prime_power_incomparable_obstruction (by omega) hd he hc hpw
        · have hpair : ∀ d e : ℕ, d ∣ n → e ∣ n → a d ∣ a e ∨ a e ∣ a d := by
            intro d e hd he
            by_contra hc
            exact hcert ⟨d, e, hd, he, hc⟩
          have h15 : ¬ 15 ∣ n := by
            intro h
            exact three_five_incomparable (hpair 3 5
              (dvd_trans (by decide : 3 ∣ 15) h) (dvd_trans (by decide : 5 ∣ 15) h))
          have h33 : ¬ 33 ∣ n := by
            intro h
            exact three_eleven_incomparable (hpair 3 11
              (dvd_trans (by decide : 3 ∣ 33) h) (dvd_trans (by decide : 11 ∣ 33) h))
          exact h3 n hn hodd hpow hp hpw h15 h33 hpair hnone
      · by_cases h3div : 3 ∣ n
        · by_cases h4 : 4 ∣ n - 1
          · exact three_four_obstruction (by omega) h3div h4
          · exact h2 n hn hodd hpow hpw h3div h4 hnone
        · exact h1 n hn hodd hpow hpw h3div hnone

end OMA.R_oeis_a211384_R1_H1_R1_H2_R1
