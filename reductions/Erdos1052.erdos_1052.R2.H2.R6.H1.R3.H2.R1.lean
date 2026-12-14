import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1

/-- Beyond one divisibility threshold, completions have boundedly many singleton primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∀ r : ℕ, r.Prime → ∃ t N : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      r ^ t ∣ a → S.card ≤ N

/-- Fixed-length products of successor ratios have bounded distinguished denominator
when their value is fixed. The other denominators need only be positive. -/
def H2 : Prop :=
  ∀ A B N : ℕ, 0 < A → 0 < B → ∃ D : ℕ, ∀ (x : ℕ) (S : Finset ℕ),
    0 < x → S.card ≤ N → (∀ p ∈ S, 0 < p) →
    ((x + 1) * A) * (∏ p ∈ S, (1 + p)) = B * x * ∏ p ∈ S, p → x ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3.H2 := by
  intro width denominators c hc hpow hthree hmass r hr
  obtain ⟨t, N, hN⟩ := width c hc hpow hthree hmass r hr
  let A := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun q hq => by positivity
  obtain ⟨D, hD⟩ := denominators A (2 * c) N hA (Nat.mul_pos (by decide) hc.pos)
  refine ⟨t + D + 1, ?_⟩
  intro a S ha hcard hp heq hd
  have ht : r ^ t ∣ a := (pow_dvd_pow r (by omega : t ≤ t + D + 1)).trans hd
  have hx := hD (2 ^ a) S (by positivity) (hN a S ha hcard hp heq ht)
    (fun p h => (hp p h).1.pos) (by simpa [A, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using heq)
  have hle := Nat.le_of_dvd (by omega : 0 < a) hd
  have hlarge := Nat.lt_pow_self hr.one_lt (n := t + D + 1)
  have hsmall := Nat.lt_pow_self (by decide : 1 < 2) (n := a)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H2_R1
