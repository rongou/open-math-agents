import OMAStatements.S_oeis_a351538

/-!
# A351538 with one odd prime-power exponent and one exponent two

This reduction proves the conjecture for numbers of the form
`2 * (q ^ a * r ^ 2)` with distinct odd primes q and r and odd a.
The remaining cases are split by the number of prime factors in the odd part. The factorization argument and the bound
from Bertrand's postulate are independent of the prior prime-power and
squarefree reduction by @Value-DD.
-/

namespace OMA.R_oeis_a351538_R2

private noncomputable def next (p : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private theorem prime_next (p : ℕ) : (next p).Prime := Nat.prime_nth_prime _

private theorem lt_next {p : ℕ} (hp : p.Prime) : p < next p := by
  have h := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr
    (Nat.lt_succ_self (Nat.count Nat.Prime p))
  simpa only [Nat.nth_count hp, next] using h

private theorem next_le {p z : ℕ} (hp : p.Prime) (hz : z.Prime) (h : p < z) :
    next p ≤ z := by
  by_contra! hc
  exact h.not_ge ((Nat.le_nth_of_lt_nth_succ hc hz).trans_eq (Nat.nth_count hp))

private theorem next_le_double {p : ℕ} (hp : p.Prime) : next p ≤ 2 * p := by
  obtain ⟨z, hz, hpz, hzp⟩ := Nat.bertrand p hp.ne_zero
  exact (next_le hp hz hpz).trans hzp

private theorem next_three : next 3 = 5 := by
  have h := next_le (p := 3) (z := 5) (by decide) (by decide) (by decide)
  have ht := lt_next (p := 3) (by decide)
  have hh := prime_next 3
  have h4 : ¬ Nat.Prime 4 := by decide
  by_contra hn
  have he : next 3 = 4 := by omega
  exact h4 (he ▸ hh)

private theorem next_five : next 5 = 7 := by
  have h := next_le (p := 5) (z := 7) (by decide) (by decide) (by decide)
  have ht := lt_next (p := 5) (by decide)
  have hh := prime_next 5
  have h6 : ¬ Nat.Prime 6 := by decide
  by_contra hn
  have he : next 5 = 6 := by omega
  exact h6 (he ▸ hh)

private theorem prime_of_large_factors {u b : ℕ} (hu : 1 < u) (hsmall : u < b ^ 2)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → b ≤ p) : u.Prime := by
  by_contra hn
  have hm := Nat.minFac_sq_le_self (show 0 < u by omega) hn
  have hb := h u.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  exact hsmall.not_ge ((Nat.pow_le_pow_left hb _).trans hm)

theorem impossible_support {q r t : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : 2 < r) (hrq : r < q) (ht : q + 1 = 2 * t)
    (htfac : ∀ p : ℕ, p.Prime → p ∣ t → p = r ∨ p = next r)
    (hpoly : ∀ p : ℕ, p.Prime → p ∣ r ^ 2 + r + 1 → p = q ∨ p = next q ∨ p = next r) :
    False := by
  have hr3 : 3 ≤ r := by omega
  have hrnext := lt_next hr
  have hqnext := lt_next hq
  have hrnprime := prime_next r
  have hqnprime := prime_next q
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hrnOdd := hrnprime.odd_of_ne_two (by omega)
  have hpolyprime : (r ^ 2 + r + 1).Prime := by
    apply prime_of_large_factors (b := r + 2)
    · omega
    · nlinarith
    · intro p hp hd
      rcases hpoly p hp hd with rfl | rfl | rfl
      · have := Nat.odd_iff.mp hrOdd
        have := Nat.odd_iff.mp hqOdd
        omega
      · have := Nat.odd_iff.mp hrOdd
        have := Nat.odd_iff.mp (hqnprime.odd_of_ne_two (by omega))
        omega
      · have := Nat.odd_iff.mp hrOdd
        have := Nat.odd_iff.mp hrnOdd
        omega
  have hnrd := next_le_double hr
  have hqrd := next_le_double hq
  have hpoly_cases := hpoly _ hpolyprime (dvd_refl _)
  have hqL : q ≤ r ^ 2 + r + 1 := by
    rcases hpoly_cases with h | h | h
    · omega
    · omega
    · nlinarith
  have htlarge : 1 < t := by omega
  have htsmall : t < r ^ 2 := by nlinarith
  have htprime := prime_of_large_factors htlarge htsmall (by
    intro p hp hd
    rcases htfac p hp hd with rfl | rfl <;> omega)
  have ht_cases := htfac t htprime (dvd_refl _)
  have hqup : q < 4 * r := by omega
  have hpup : r ^ 2 + r + 1 ≤ 2 * q := by omega
  have hrsmall : r < 7 := by nlinarith
  have hrOdd' := Nat.odd_iff.mp hrOdd
  have hrCases : r = 3 ∨ r = 5 := by omega
  rcases hrCases with rfl | rfl
  · rw [next_three] at ht_cases
    have h9 : q = 9 := by omega
    subst q
    norm_num at hq
  · rw [next_five] at ht_cases
    omega


open OMA.S_oeis_a351538 ArithmeticFunction Finset

private theorem next_two : next 2 = 3 := by
  unfold next
  rw [show Nat.count Nat.Prime 2 = 0 by decide, zero_add, Nat.nth_prime_one_eq_three]

private theorem prime_factors_of_family {p q r a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : p ∣ 2 * (q ^ a * r ^ 2)) : p = 2 ∨ p = q ∨ p = r := by
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h)))

private theorem dvd_shift {p k : ℕ} (hp : p.Prime) (hd : p ∣ A003961 k) :
    ∃ x ∈ k.primeFactors, p = next x := by
  unfold A003961 at hd
  rw [Finsupp.prod, Nat.support_factorization] at hd
  obtain ⟨x, hx, hpow⟩ := hp.prime.exists_mem_finset_dvd hd
  exact ⟨x, hx, (Nat.prime_dvd_prime_iff_eq hp (prime_next _)).mp (hp.dvd_of_dvd_pow hpow)⟩

private theorem even_geom_dvd (q m : ℕ) : q + 1 ∣ ∑ j ∈ Finset.range (2 * m), q ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    exact dvd_add ih ⟨q ^ (2 * m), by ring⟩

theorem square_secondary_case (q r a : ℕ) (hq : q.Prime) (hr : r.Prime)
    (hq2 : 2 < q) (hr2 : 2 < r) (hqr : q ≠ r) (ha : Odd a)
    (hk : InSeq (2 * (q ^ a * r ^ 2))) : A351555 (2 * (q ^ a * r ^ 2)) ≠ 0 := by
  let k := 2 * (q ^ a * r ^ 2)
  change InSeq k at hk
  change A351555 k ≠ 0
  obtain ⟨-, hs4, hs3⟩ := hk
  have hqOdd := hq.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  have hqOdd' := Nat.odd_iff.mp hqOdd
  have hrOdd' := Nat.odd_iff.mp hrOdd
  have hcop : q.Coprime r := hq.coprime_iff_not_dvd.mpr
    (fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))
  have hcop₂ : Nat.Coprime 2 (q ^ a * r ^ 2) := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact (hqOdd.pow).mul (hrOdd.pow)
  let S := ∑ j ∈ Finset.range (a + 1), q ^ j
  let B := r ^ 2 + r + 1
  have hsigB : ArithmeticFunction.sigma 1 (r ^ 2) = B := by
    rw [sigma_one_apply_prime_pow hr]
    simp [B, sum_range_succ]
    ring
  have hsig : OMA.S_oeis_a351538.sigma k = 3 * (S * B) := by
    unfold OMA.S_oeis_a351538.sigma k
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop₂,
      isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left a).pow_right 2),
      hsigB, sigma_one_apply_prime_pow hq]
    rfl
  have hsig0 : OMA.S_oeis_a351538.sigma k ≠ 0 := by omega
  have hnoThree : ¬ 3 ∣ S * B := by
    intro h
    have h9 : 3 ^ 2 ∣ OMA.S_oeis_a351538.sigma k := by
      rw [hsig, pow_two]
      exact Nat.mul_dvd_mul_left 3 h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization hsig0).mp h9
    omega
  have hqsdvd : q + 1 ∣ S := by
    obtain ⟨m, hm⟩ := ha
    have he : a + 1 = 2 * (m + 1) := by omega
    change q + 1 ∣ ∑ j ∈ Finset.range (a + 1), q ^ j
    rw [he]
    exact even_geom_dvd q (m + 1)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, q + 1 = 2 * t := ⟨(q + 1) / 2, by omega⟩
  have h2tdvd : 2 * t ∣ S := ht ▸ hqsdvd
  have htdvd : t ∣ S := dvd_trans (dvd_mul_left t 2) h2tdvd
  have hnoTwoT : ¬ 2 ∣ t := by
    rintro ⟨w, hw⟩
    have h4 : 4 ∣ S := dvd_trans (⟨w, by rw [hw]; ring⟩ : 4 ∣ 2 * t) h2tdvd
    have hh : 4 ∣ OMA.S_oeis_a351538.sigma k := by
      rw [hsig]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h4 B) 3
    omega
  have hnoTwoB : ¬ 2 ∣ B := by
    have hb : Odd B := by
      exact ((hrOdd.pow).add_odd hrOdd).add_odd odd_one
    simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using hb
  intro hzero
  have supportBound (p : ℕ) (hp : p.Prime) (hptwo : p ≠ 2) (hpthree : p ≠ 3)
      (hpd : p ∣ S * B) : p = q ∨ p = r ∨ p = next q ∨ p = next r := by
    have hpsig : p ∣ OMA.S_oeis_a351538.sigma k := by
      rw [hsig]
      exact dvd_mul_of_dvd_right hpd 3
    by_contra! hc
    have hpk : ¬ p ∣ k := by
      intro h
      rcases prime_factors_of_family hp hq hr h with hh | hh | hh
      · exact hptwo hh
      · exact hc.1 hh
      · exact hc.2.1 hh
    have hpshift : ¬ p ∣ A003961 k := by
      intro h
      obtain ⟨x, hx, hpx⟩ := dvd_shift hp h
      have hxp := Nat.prime_of_mem_primeFactors hx
      rcases prime_factors_of_family hxp hq hr (Nat.dvd_of_mem_primeFactors hx) with rfl | rfl | rfl
      · exact hpthree (hpx.trans next_two)
      · exact hc.2.2.1 hpx
      · exact hc.2.2.2 hpx
    have hval : k.factorization p ≠ (OMA.S_oeis_a351538.sigma k).factorization p := by
      rw [Nat.factorization_eq_zero_of_not_dvd hpk]
      exact Nat.ne_of_lt (hp.factorization_pos_of_dvd hsig0 hpsig)
    have hin : p ∈ ((OMA.S_oeis_a351538.sigma k).primeFactors.filter fun p =>
        p ≠ 2 ∧ ¬ p ∣ A003961 k ∧ k.factorization p ≠ (OMA.S_oeis_a351538.sigma k).factorization p) :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpsig, hsig0⟩, hptwo, hpshift, hval⟩
    exact (Finset.card_ne_zero.mpr ⟨p, hin⟩) hzero
  have htfac (p : ℕ) (hp : p.Prime) (hpt : p ∣ t) : p = r ∨ p = next r := by
    have hpTwo : p ≠ 2 := fun he => hnoTwoT (he ▸ hpt)
    have hprod := dvd_mul_of_dvd_left (hpt.trans htdvd) B
    have hpThree : p ≠ 3 := fun he => hnoThree (he ▸ hprod)
    have hple := Nat.le_of_dvd (show 0 < t by omega) hpt
    have hlt := lt_next hq
    rcases supportBound p hp hpTwo hpThree hprod with he | he | he | he
    · omega
    · exact Or.inl he
    · omega
    · exact Or.inr he
  have hrq : r < q := by
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd (n := t) (by omega)
    have hple := Nat.le_of_dvd (show 0 < t by omega) hpt
    have hnr := lt_next hr
    rcases htfac p hp hpt with he | he <;> omega
  have hpoly (p : ℕ) (hp : p.Prime) (hpd : p ∣ r ^ 2 + r + 1) :
      p = q ∨ p = next q ∨ p = next r := by
    change p ∣ B at hpd
    have hprod := dvd_mul_of_dvd_right hpd S
    have hpTwo : p ≠ 2 := fun he => hnoTwoB (he ▸ hpd)
    have hpThree : p ≠ 3 := fun he => hnoThree (he ▸ hprod)
    rcases supportBound p hp hpTwo hpThree hprod with he | he | he | he
    · exact Or.inl he
    · rw [he] at hpd
      have hsum : r ∣ r ^ 2 + r := by
        refine ⟨r + 1, ?_⟩
        ring
      have hh : r ∣ 1 := by
        have hn := Nat.dvd_sub hpd hsum
        simpa only [B, Nat.add_sub_cancel_left] using hn
      have hn := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  exact impossible_support hq hr hr2 hrq ht htfac hpoly


/-- Terms with at most two odd prime factors outside the resolved family. -/
def H1 : Prop :=
  ∀ k : ℕ, InSeq k → (k / 2).primeFactors.card ≤ 2 →
    (¬ ∃ q r a : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ 2 < r ∧ q ≠ r ∧
      Odd a ∧ k = 2 * (q ^ a * r ^ 2)) →
    A351555 k ≠ 0

/-- Terms with three or more odd prime factors. -/
def H2 : Prop :=
  ∀ k : ℕ, InSeq k → 3 ≤ (k / 2).primeFactors.card → A351555 k ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351538.main := by
  intro h₁ h₂ k hk
  by_cases hf : ∃ q r a : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ 2 < r ∧ q ≠ r ∧
    Odd a ∧ k = 2 * (q ^ a * r ^ 2)
  · obtain ⟨q, r, a, hq, hr, hq₂, hr₂, hqr, ha, rfl⟩ := hf
    exact square_secondary_case q r a hq hr hq₂ hr₂ hqr ha hk
  · by_cases hcard : (k / 2).primeFactors.card ≤ 2
    · exact h₁ k hk hcard hf
    · exact h₂ k hk (by omega)

end OMA.R_oeis_a351538_R2
