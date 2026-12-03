import OMAReductions.R_oeis_a376338_R1

/-!
The totient equation forces the totient of a term greater than two to be
twice an odd number. Thus a composite term can only be an odd prime
power or twice an odd prime power, in both cases with prime congruent to
three modulo four. For an odd square p², a smallest prime factor of
(p²+1)/2 and its complementary factor force p ≤ 7, leaving only 49.
For an odd exponent, the same divisor bound rules out an odd factor
of p+1, and divisibility by the remaining power of two forces p=3.
The remaining hypotheses cover higher odd prime powers with these
restrictions, and doubled prime powers.
-/
namespace OMA.R_oeis_a376338_R1_H2_R4

open OMA.S_oeis_a376338

private theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]
    by_cases hdiv : q ∣ r
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        have : a = 0 := by omega
        simp [this] at hz
      have hlt : a < q * a := by nlinarith [hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q a)]
      exact (Nat.mul_le_mul_left q (ih a hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hdiv), Nat.totient_prime hq]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)

private theorem square_case {p : ℕ} (hp : p.Prime) (hm4 : p % 4 = 3)
    (ht : IsTerm (p ^ 2)) : p ^ 2 = 49 := by
  have hpos := hp.two_le
  have hmod : p ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hm4]
  let m := (p ^ 2 + 1) / 2
  have hm : p ^ 2 + 1 = 2 * m := by dsimp [m]; omega
  have hmod' : Odd m := (Nat.odd_iff).mpr (by omega)
  have hposm : 1 < m := by nlinarith
  have htEq := ht.2
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2), show 2 - 1 = 1 by decide, pow_one,
    hm, Nat.totient_two_mul_of_odd hmod'] at htEq
  have htEq' : p * (p - 1) = 2 * m.totient + 2 := by
    have he : ((p * (p - 1) : ℕ) : ℚ) = 2 * (m.totient : ℚ) + 2 := by linarith
    exact_mod_cast he
  have hmNotPrime : ¬ m.Prime := by
    intro hmp
    rw [Nat.totient_prime hmp] at htEq'
    have hh : p - 1 + 1 = p := by omega
    have hh' : m - 1 + 1 = m := by omega
    nlinarith [congrArg (fun a : ℕ => p * a) hh]
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd m
  change m = q * r at hr
  have hr0 : 0 < r := by
    by_contra! hn
    have : r = 0 := by omega
    simp [this] at hr
    omega
  have hr1 : 1 < r := by
    by_contra! hn
    have : r = 1 := by omega
    simp only [this, mul_one] at hr
    exact hmNotPrime (hr ▸ hq)
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hr1 (hr ▸ dvd_mul_left r q)
  have hphile : m.totient ≤ (q - 1) * r := hr ▸ totient_mul_prime_le hq r
  have hrb : 2 * r ≤ p + 3 := by
    have hqeq : q - 1 + 1 = q := by have := hq.two_le; omega
    have hpeq : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun a : ℕ => a * r) hqeq,
      congrArg (fun a : ℕ => p * a) hpeq]
  have hp7 : p ≤ 7 := by
    by_contra! h
    have hsq : 2 * m ≤ 2 * r ^ 2 := by
      rw [hr, pow_two]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right r hqr)
    have hsq' : (2 * r) ^ 2 ≤ (p + 3) ^ 2 := Nat.pow_le_pow_left hrb 2
    nlinarith [Nat.mul_le_mul_left (p - 7) (by omega : 1 ≤ p + 1)]
  have hp37 : p = 3 ∨ p = 7 := by omega
  rcases hp37 with rfl | rfl
  · have hh := ht.2
    change ((9 : ℕ).totient : ℚ) / 2 - 1 = ((10 : ℕ).totient : ℚ) at hh
    rw [show Nat.totient 9 = 6 by decide, show Nat.totient 10 = 4 by decide] at hh
    norm_num at hh
  · decide

private theorem odd_exponent_prime_eq_three {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 3 ≤ a) (hao : Odd a) (ht : IsTerm (p ^ a)) : p = 3 := by
  have hp3 : 3 ≤ p := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  let n := p ^ a + 1
  let P := p ^ (a - 1)
  have hpa : p ^ a = p * P := by
    rw [show a = a - 1 + 1 by omega, pow_succ']
  have hn : n = p * P + 1 := by dsimp [n]; rw [hpa]
  have hP : p ^ 2 ≤ P := Nat.pow_le_pow_right hp.one_le (by omega)
  have pn : p + 1 ∣ n := by
    simpa [n] using (show p + 1 ∣ p ^ a + 1 ^ a from Odd.nat_add_dvd_pow_add_pow p 1 hao)
  have hnt : P * (p - 1) = 2 * n.totient + 2 := by
    have h := ht.2
    rw [Nat.totient_prime_pow hp (by omega : 0 < a)] at h
    have h' : ((P * (p - 1) : ℕ) : ℚ) = 2 * (n.totient : ℚ) + 2 := by
      dsimp [P, n]
      linarith
    exact_mod_cast h'
  have hnt' : 2 * n.totient + (P + 3) = n := by
    have hb : p - 1 + 1 = p := by omega
    nlinarith [congrArg (fun i : ℕ => P * i) hb]
  obtain ⟨e, m, hmOdd, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have he : 0 < e := by
    by_contra! hn0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, one_mul] at hnm
    obtain ⟨j, hj⟩ := dvd_trans (show 2 ∣ p + 1 by omega) pn
    obtain ⟨l, hl⟩ := hmOdd
    omega
  have hφ : 2 * n.totient = 2 ^ e * m.totient := by
    rw [hnm, Nat.totient_mul (hmOdd.coprime_two_left.pow_left e),
      Nat.totient_prime_pow Nat.prime_two he]
    have hpe : 2 ^ e = 2 * 2 ^ (e - 1) := by
      nth_rw 1 [show e = e - 1 + 1 by omega]
      rw [pow_succ']
    rw [hpe]
    norm_num
    ring
  have hnMinus : 2 ^ e * m.totient + (P + 3) = 2 ^ e * m := by
    rw [← hφ, ← hnm]
    exact hnt'
  obtain ⟨t, s, hsOdd, hp1⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
  by_cases hs1 : s = 1
  · have hpN : p + 1 ∣ 2 * n.totient := by
      rw [hφ, hp1, hs1, mul_one]
      have ht_le : t ≤ e := by
        by_contra! hh
        have hsucc : 2 ^ (e + 1) ∣ n :=
          dvd_trans (Nat.pow_dvd_pow 2 (by omega : e + 1 ≤ t))
            (by simpa [hp1, hs1] using pn)
        rw [hnm, pow_succ'] at hsucc
        have hd2 : 2 ∣ m := by
          rw [show 2 * 2 ^ e = 2 ^ e * 2 by ring] at hsucc
          exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < (2 : ℕ)) _) hsucc
        exact hmOdd.not_two_dvd_nat hd2
      exact dvd_trans (Nat.pow_dvd_pow 2 ht_le) (dvd_mul_right _ _)
    have hd : p + 1 ∣ P + 3 := (Nat.dvd_add_iff_right hpN).mpr (hnt'.symm ▸ pn)
    have hc : (p : ZMod (p + 1)) = -1 := by
      have hz : ((p + 1 : ℕ) : ZMod (p + 1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hpEv : Even (a - 1) := by
      obtain ⟨i, hi⟩ := hao
      exact ⟨i, by omega⟩
    have hd0 : ((P + 3 : ℕ) : ZMod (p + 1)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    dsimp [P] at hd0
    push_cast at hd0
    rw [hc, hpEv.neg_one_pow] at hd0
    have h4 : p + 1 ∣ 4 := (ZMod.natCast_eq_zero_iff 4 (p + 1)).mp (by linear_combination hd0)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  · obtain ⟨q, hq, hqs⟩ := Nat.exists_prime_and_dvd hs1
    have hqOdd : Odd q := by
      by_contra! h
      exact hsOdd.not_two_dvd_nat (dvd_trans (Nat.not_odd_iff_even.mp h).two_dvd hqs)
    have hqn : q ∣ n := dvd_trans (hp1 ▸ dvd_mul_of_dvd_right hqs (2 ^ t)) pn
    have hqm : q ∣ m :=
      (hqOdd.coprime_two_left.pow_left e).symm.dvd_of_dvd_mul_left (hnm ▸ hqn)
    obtain ⟨r, hr⟩ := hqm
    have hφm : m.totient ≤ (q - 1) * r := hr ▸ totient_mul_prime_le hq r
    have hd : 2 ^ e * r ≤ P + 3 := by
      have heq : q - 1 + 1 = q := by have := hq.two_le; omega
      have htemp := Nat.mul_le_mul_left (2 ^ e) hφm
      conv_rhs at hnMinus => rw [hr]
      have hx := congrArg (fun i : ℕ => 2 ^ e * (i * r)) heq
      nlinarith
    have hql : 2 * q ≤ p + 1 := by
      have h2 : 2 ∣ p + 1 := by omega
      have hqc := hqOdd.coprime_two_left
      have hb := hqc.mul_dvd_of_dvd_of_dvd h2 (hp1 ▸ dvd_mul_of_dvd_right hqs (2 ^ t))
      exact Nat.le_of_dvd (by omega : 0 < p + 1) hb
    have hbound : n ≤ q * (P + 3) := by
      rw [hnm, hr, mul_left_comm]
      exact Nat.mul_le_mul_left q hd
    rw [hn] at hbound
    have hqp : q + 1 ≤ p := by omega
    nlinarith [Nat.mul_le_mul_right P hqp, Nat.mul_le_mul_right 3 hqp,
      Nat.mul_le_mul_right p hp3]

def H1 : Prop := ∀ p a : ℕ, p.Prime → p % 4 = 3 → 3 ≤ a →
  (Even a ∨ p = 3) → IsTerm (p ^ a) → False

def H2 : Prop := ∀ p a : ℕ, p.Prime → p % 4 = 3 → 0 < a →
  IsTerm (2 * p ^ a) → False

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1.H2 := by
  intro oddCase evenCase k hkNotPrime hk
  have hk3 : 2 < k := by
    by_contra! h
    interval_cases k <;> norm_num [IsTerm] at hk
    exact hkNotPrime Nat.prime_two
  have hrel := hk.2
  have hrel' : k.totient = 2 * (k + 1).totient + 2 := by
    have hh : (k.totient : ℚ) = 2 * ((k + 1).totient : ℚ) + 2 := by linarith
    exact_mod_cast hh
  have h4 : ¬ 4 ∣ k.totient := by
    obtain ⟨b, hb⟩ := Nat.totient_even (by omega : 2 < k + 1)
    rintro ⟨c, hc⟩
    omega
  obtain ⟨e, m, hmOdd, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  have hmPos : 0 < m := by
    obtain ⟨a, ha⟩ := hmOdd
    omega
  have hcop : (2 ^ e).Coprime m := hmOdd.coprime_two_left.pow_left e
  have he : e ≤ 1 := by
    by_contra! h
    have he2 : e = 2 := by
      by_contra hne
      have h8k : 8 ∣ k := hkm ▸ dvd_mul_of_dvd_left
        (show 8 ∣ 2 ^ e from Nat.pow_dvd_pow 2 (by omega : 3 ≤ e)) m
      exact h4 (show 4 ∣ k.totient from Nat.totient_dvd_of_dvd (a := 8) h8k)
    subst e
    have hm : m = 1 := by
      by_contra hm1
      have hm3 : 2 < m := by
        obtain ⟨a, ha⟩ := hmOdd
        omega
      apply h4
      rw [hkm, Nat.totient_mul hcop]
      change 4 ∣ 2 * m.totient
      obtain ⟨b, hb⟩ := Nat.totient_even hm3
      exact ⟨b, by omega⟩
    have hk4 : k = 4 := by simpa [hm] using hkm
    rw [hk4] at hk
    have hh := hk.2
    change ((4 : ℕ).totient : ℚ) / 2 - 1 = ((5 : ℕ).totient : ℚ) at hh
    rw [show Nat.totient 4 = 2 by decide, show Nat.totient 5 = 4 by decide] at hh
    norm_num at hh
  have hm1 : 1 < m := by
    rcases e with _ | _ | e <;> simp_all <;> omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpo : Odd p := by
    by_contra hnodd
    exact hmOdd.not_two_dvd_nat (dvd_trans (Nat.not_odd_iff_even.mp hnodd).two_dvd hpd)
  have hprimePow : IsPrimePow m := by
    apply isPrimePow_iff_unique_prime_dvd.mpr
    refine ⟨p, ⟨hp, hpd⟩, ?_⟩
    rintro q ⟨hq, hqd⟩
    by_contra hqp
    have hc := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
    have hd : p * q ∣ k :=
      dvd_trans (hc.mul_dvd_of_dvd_of_dvd hpd hqd) (hkm ▸ dvd_mul_left m (2 ^ e))
    have hφ := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq] at hφ
    have hqo : Odd q := by
      by_contra hnodd
      exact hmOdd.not_two_dvd_nat (dvd_trans (Nat.not_odd_iff_even.mp hnodd).two_dvd hqd)
    obtain ⟨b, hb⟩ := hpo
    obtain ⟨c, hc'⟩ := hqo
    have hprod : 4 ∣ (p - 1) * (q - 1) := by
      refine ⟨b * c, ?_⟩
      rw [show p - 1 = 2 * b by omega, show q - 1 = 2 * c by omega]
      ring
    exact h4 (dvd_trans hprod hφ)
  obtain ⟨q, a, hq, ha, hqa⟩ := (isPrimePow_nat_iff m).mp hprimePow
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    (hp.dvd_of_dvd_pow (hqa ▸ hpd))
  subst q
  have hpmod : p % 4 = 3 := by
    by_contra hne
    have hmo : p % 4 = 1 := by
      obtain ⟨b, hb⟩ := hpo
      omega
    have hd : p ∣ k := dvd_trans hpd (hkm ▸ dvd_mul_left m (2 ^ e))
    have hφ := Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime hp] at hφ
    exact h4 (dvd_trans (by omega : 4 ∣ p - 1) hφ)
  rcases e with _ | _ | e
  · simp only [pow_zero, one_mul, ← hqa] at hkm
    have ha2 : 2 ≤ a := by
      by_contra! h
      have ha1 : a = 1 := by omega
      rw [ha1, pow_one] at hkm
      exact hkNotPrime (hkm ▸ hp)
    rw [hkm] at hk ⊢
    by_cases ha3 : 3 ≤ a
    · have hcase : Even a ∨ p = 3 := by
        by_cases hEven : Even a
        · exact Or.inl hEven
        · exact Or.inr (odd_exponent_prime_eq_three hp hpmod ha3
            (Nat.not_even_iff_odd.mp hEven) hk)
      exact False.elim (oddCase p a hp hpmod ha3 hcase hk)
    · obtain rfl : a = 2 := by omega
      exact square_case hp hpmod hk
  · simp only [← hqa] at hkm
    exact False.elim (evenCase p a hp hpmod ha (hkm ▸ hk))
  · omega

end OMA.R_oeis_a376338_R1_H2_R4
