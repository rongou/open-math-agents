import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R3

/-!
# Fixed core restrictions on an odd exponent

The factor 3 in the seed exhausts the 3-adic capacity when every prime of
the fixed core is 1 modulo 3. For any divisor d ≥ 3 of the odd exponent,
a prime 3 modulo 8 of (2^d + 1)/3 must lie in the core, be 19 modulo 24,
and occur at even multiplicity. For prime d it has order d for -2.

This gives a finite explicit set containing the prime divisors of every
feasible odd exponent in that core case. The two hypotheses address cores
outside the residue class and the restricted exponent problem inside it.

The seed congruence and shift obstruction build on the merged odd-seed
arguments by @aroth01 and @sarrazola (PR #61784).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R3.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R3.H2
-- Credit: @NicholasWierenga

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R3_H2_R2

private theorem prod_mod_eq_one (n : ℕ) (m : ℕ) (hn : n ≠ 0) (hm : 1 < m)
    (h : ∀ p, p.Prime → p ∣ n → p % m = 1) : n % m = 1 := by
  have list_prod (L : List ℕ) (hL : ∀ p ∈ L, p % m = 1) : L.prod % m = 1 := by
    induction L with
    | nil => exact Nat.mod_eq_of_lt hm
    | cons p L ih =>
      rw [List.prod_cons, Nat.mul_mod, hL p (by simp),
        ih (fun q hq => hL q (by simp [hq]))]
      exact Nat.mod_eq_of_lt hm
  rw [← Nat.prod_primeFactorsList hn]
  exact list_prod _ (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp)
    (Nat.dvd_of_mem_primeFactorsList hp))

private theorem seed_three {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  obtain ⟨k, rfl⟩ := ha
  push_cast
  rw [pow_succ, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow, one_mul]
  decide

private theorem seed_prime_mod_eight {q a : ℕ} (hq : q.Prime) (ha : Odd a)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  obtain ⟨k, hk⟩ := ha
  have : Fact q.Prime := ⟨hq⟩
  have h2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega))).mp hd)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hpow := eq_neg_of_add_eq_zero_left h
  apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
  refine ⟨2 ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = a + 1 by omega, pow_succ, hpow]
  norm_num

/-- Every divisor d at least three of an odd exponent a gives a prime divisor
of 2^d + 1 that is 19 modulo 24 and occurs to even multiplicity in the core. -/
theorem odd_divisor_requires_core_prime {a c d : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hd : d ∣ a) (hd3 : 3 ≤ d) (hc : c ≠ 0)
    (hcore : ∀ p, p.Prime → p ∣ c → p % 3 = 1)
    (hprime : ∀ p ∈ S, p.Prime)
    (hbalance : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    ∃ q, q.Prime ∧ q ∣ 2 ^ d + 1 ∧ q ∣ c ∧ q % 24 = 19 ∧ Even (c.factorization q) := by
  classical
  let P := ∏ p ∈ S, p
  let N := 2 ^ (a + 1) * c * P
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hB : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = N := hbalance
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero)
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hc) hP0
  have h3c : ¬ 3 ∣ c := by
    intro h
    have := hcore 3 (by decide) h
    norm_num at this
  have h3pow : ¬ 3 ∣ (2 : ℕ) ^ (a + 1) := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have h3cap : N.factorization 3 ≤ 1 := by
    change (2 ^ (a + 1) * c * P).factorization 3 ≤ 1
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) hc) hP0,
      Nat.factorization_mul (by positivity) hc]
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd h3c,
      Nat.factorization_eq_zero_of_not_dvd h3pow, add_zero, zero_add]
    change (∏ p ∈ S, p).factorization 3 ≤ 1
    rw [Nat.factorization_prod_apply (S := S) (g := fun p => p)
      (fun p hp => (hprime p hp).ne_zero)]
    calc
      _ = ∑ p ∈ S, if p = 3 then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [(hprime p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by by_cases h : 3 ∈ S <;> simp [h]
  have hno9 : ¬ 9 ∣ N := by
    intro h
    have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) hN0).mp (by simpa using h)
    omega
  have hseed : 2 ^ a + 1 ∣ N := by
    rw [← hB]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hsplit : Odd d ∧ 2 ^ d + 1 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := hd
    obtain ⟨hdOdd, hkOdd⟩ := Nat.odd_mul.mp ha
    refine ⟨hdOdd, ?_⟩
    simpa [pow_mul] using hkOdd.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ d) 1
  obtain ⟨hdOdd, hdSeed⟩ := hsplit
  have hdN := hdSeed.trans hseed
  have hseed3 := seed_three ha
  have hsmod (p) (hp : p ∈ S) : p % 3 ≠ 2 := by
    intro h
    have hshift : 3 ∣ 1 + p := by omega
    have hd : 3 ∣ ∏ p ∈ S, (1 + p) := hshift.trans (Finset.dvd_prod_of_mem _ hp)
    apply hno9
    rw [← hB]
    have H := mul_dvd_mul (hseed3.trans (dvd_mul_right _ U)) hd
    norm_num at H
    exact H
  have hNclass (p) (hp : p.Prime) (hpN : p ∣ N) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      p % 3 = 1 := by
    rcases hp.dvd_mul.mp hpN with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))).elim
      · exact hcore p hp h
    · obtain ⟨r, hr, hdr⟩ := (hp.prime.dvd_finsetProd_iff (S := S) (fun r => r)).mp h
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hprime r hr)).mp hdr
      subst r
      have h0 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
      have h2 := hsmod p hr
      omega
  have shift_impossible (x : ℕ) (hx8 : x % 8 = 3) (hx3 : x % 3 = 1)
      (hxN : 1 + x ∣ N) : False := by
    let t := (1 + x) / 4
    have ht : 1 + x = 4 * t := by dsimp [t]; omega
    have ht0 : t ≠ 0 := by omega
    have htodd : ¬ 2 ∣ t := by dsimp [t]; omega
    have ht3 : t % 3 = 2 := by omega
    have htN : t ∣ N := (show t ∣ 1 + x by rw [ht]; exact dvd_mul_left _ _).trans hxN
    have htone := prod_mod_eq_one t 3 ht0 (by decide) (fun p hp hpt =>
      hNclass p hp (hpt.trans htN) (by rintro rfl; exact htodd hpt)
        (by rintro rfl; omega))
    omega
  obtain ⟨w, hw⟩ := seed_three hdOdd
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hwN : w ∣ N := (show w ∣ 2 ^ d + 1 by rw [hw]; exact dvd_mul_left _ _).trans hdN
  have hw3 : ¬ 3 ∣ w := by
    intro h
    apply hno9
    exact (show 9 ∣ 2 ^ d + 1 by rw [hw]; simpa using Nat.mul_dvd_mul_left 3 h).trans hdN
  have hd8 : (2 ^ d + 1) % 8 = 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    rw [pow_add, show (2 : ℕ)^3 = 8 by decide]
    omega
  have hw8 : w % 8 = 3 := by omega
  obtain ⟨q, hq, hqw, hq8⟩ : ∃ q, q.Prime ∧ q ∣ w ∧ q % 8 = 3 := by
    by_contra! hb
    have h := prod_mod_eq_one w 8 hw0 (by decide) (fun p hp hpw => by
      rcases seed_prime_mod_eight hp hdOdd (hpw.trans (show w ∣ 2 ^ d + 1 by
        rw [hw]; exact dvd_mul_left _ _)) with h | h
      · exact h
      · exact (hb p hp hpw h).elim)
    omega
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by rintro rfl; exact hw3 hqw
  have hqN := hqw.trans hwN
  have hqmod := hNclass q hq hqN hq2 hq3
  have hqS : q ∉ S := by
    intro hqS
    have hd : 1 + q ∣ ∏ p ∈ S, (1 + p) := Finset.dvd_prod_of_mem _ hqS
    apply shift_impossible q hq8 hqmod
    rw [← hB]
    exact hd.trans (dvd_mul_left _ _)
  have hqc : q ∣ c := by
    rcases hq.dvd_mul.mp hqN with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))).elim
      · exact h
    · obtain ⟨r, hr, hdr⟩ := (hq.prime.dvd_finsetProd_iff (S := S) (fun r => r)).mp h
      exact (hqS (((Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).mp hdr).symm ▸ hr)).elim
  refine ⟨q, hq, hqw.trans (by rw [hw]; exact dvd_mul_left _ _), hqc, by omega, ?_⟩
  by_contra he
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
  have hmem : q ∈ c.primeFactors := (Nat.mem_primeFactors).mpr ⟨hq, hqc, hc⟩
  have hd : 1 + q ^ c.factorization q ∣ U := Finset.dvd_prod_of_mem _ hmem
  refine shift_impossible (q ^ c.factorization q) ?_ ?_ ?_
  · rw [show c.factorization q = 2*k+1 by omega, pow_succ, pow_mul, Nat.mul_mod]
    have hsquare : q ^ 2 % 8 = 1 := by rw [pow_two, Nat.mul_mod, hq8]
    have hpow8 : (q^2)^k % 8 = 1 := by
      rw [Nat.pow_mod (q^2) k 8, hsquare, one_pow]
      decide
    rw [hpow8, hq8]
  · rw [Nat.pow_mod, hqmod, one_pow]
    decide
  · rw [← hB]
    exact (hd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)

/-- Every prime divisor of a feasible odd exponent occurs as the order of -2
at one of the eligible fixed core primes. -/
theorem prime_divisors_odd_exponent_in_core_orders {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0)
    (hcore : ∀ p, p.Prime → p ∣ c → p % 3 = 1)
    (hprime : ∀ p ∈ S, p.Prime)
    (hbalance : (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
      (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * (∏ p ∈ S, p)) :
    a.primeFactors ⊆ (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))).image (fun q => orderOf (-2 : ZMod q)) := by
  intro d hd
  obtain ⟨hdPrime, hdDvd, _⟩ := Nat.mem_primeFactors.mp hd
  have hdOdd : Odd d := by
    obtain ⟨k, hk⟩ := hdDvd
    exact (Nat.odd_mul.mp (hk ▸ ha)).1
  have hd3 : 3 ≤ d := by
    have htwo := hdPrime.two_le
    have hodd := Nat.odd_iff.mp hdOdd
    omega
  obtain ⟨q, hqPrime, hqSeed, hqDvd, hqMod, hqEven⟩ :=
    odd_divisor_requires_core_prime ha hdDvd hd3 hc hcore hprime hbalance
  have : Fact q.Prime := ⟨hqPrime⟩
  have hp : (2 : ZMod q) ^ d = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hqSeed
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have hpow : (-2 : ZMod q) ^ d = 1 := by rw [hdOdd.neg_pow, hp, neg_neg]
  rcases (Nat.dvd_prime hdPrime).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exfalso
    rw [orderOf_eq_one_iff] at h
    have hz : ((3 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp hz
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqPrime, hqDvd, hc⟩, hqMod, hqEven⟩, h⟩

/-- Version using the balance equation on the assigned desk step. -/
theorem assigned_odd_exponent_core_orders {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : Odd c)
    (hcore : ∀ p ∈ c.primeFactors, p % 3 = 1)
    (hprime : ∀ p ∈ S, p.Prime)
    (hbalance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    a.primeFactors ⊆ (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))).image (fun q => orderOf (-2 : ZMod q)) := by
  apply prime_divisors_odd_exponent_in_core_orders ha hc.pos.ne' (fun p hp hd =>
    hcore p (Nat.mem_primeFactors.mpr ⟨hp, hd, hc.pos.ne'⟩)) hprime
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha.pos hc] at hbalance
  rw [pow_succ]
  simpa [mul_assoc, mul_comm (2 : ℕ)] using hbalance

/-- Without an eligible fixed core prime, a feasible odd exponent equals one. -/
theorem odd_exponent_eq_one_of_no_eligible_core {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : Odd c)
    (hcore : ∀ p ∈ c.primeFactors, p % 3 = 1)
    (hprime : ∀ p ∈ S, p.Prime)
    (hbalance : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hEmpty : (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))) = ∅) :
    a = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have h := assigned_odd_exponent_core_orders ha hc hcore hprime hbalance
  have hm := h (Nat.mem_primeFactors.mpr ⟨hp, hpd, ha.pos.ne'⟩)
  simp [hEmpty] at hm

/-- Cores with at least one prime outside the residue class 1 modulo 3. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∃ p ∈ c.primeFactors, p % 3 ≠ 1) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a ≤ A

/-- Cores with all primes 1 modulo 3 reduce to odd exponents supported
on the orders of -2 at eligible fixed core primes. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∀ p ∈ c.primeFactors, p % 3 = 1) → (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))).Nonempty →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a.primeFactors ⊆ (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))).image (fun q => orderOf (-2 : ZMod q)) →
      a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R3.H2 := by
  intro outside inside c hc hpower
  by_cases hcore : ∀ p ∈ c.primeFactors, p % 3 = 1
  · by_cases hEligible : (c.primeFactors.filter (fun q => q % 24 = 19 ∧ Even (c.factorization q))) = ∅
    · refine ⟨1, ?_⟩
      intro a S b u ha5 ha _ _ hsimple hbalance
      have h := odd_exponent_eq_one_of_no_eligible_core ha hc hcore
        (fun p hp => (hsimple p hp).1) hbalance hEligible
      omega
    · obtain ⟨A, hA⟩ := inside c hc hpower hcore (Finset.nonempty_iff_ne_empty.mpr hEligible)
      refine ⟨A, ?_⟩
      intro a S b u ha5 ha hcard hsubset hsimple hbalance
      exact hA a S ha5 ha hcard hsubset hsimple hbalance
        (assigned_odd_exponent_core_orders ha hc hcore (fun p hp => (hsimple p hp).1) hbalance)
  · push Not at hcore
    exact outside c hc hpower hcore

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R3_H2_R2
