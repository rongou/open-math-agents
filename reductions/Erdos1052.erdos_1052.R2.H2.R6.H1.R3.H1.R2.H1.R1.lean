import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1

/-- Repeated odd prime factors of shifted primes can be removed at a cost
bounded by the fixed multiplier. Each incidence beyond the first uses
one prime factor of the multiplier, counted with multiplicity. -/
def H1 : Prop :=
  ∀ (c b : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1 + p)) ∣ 2 ^ b * c * ∏ p ∈ S, p →
    ∃ T ⊆ S, S.card ≤ T.card + c ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2

/-- Bound the size of a subfamily in a balanced product when the odd
parts of its shifted primes are pairwise coprime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ T ⊆ S,
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
          ∀ r : ℕ, r.Prime → r ∣ 1 + p → r ∣ 1 + q → r = 2) →
        T.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2.H1 := by
  intro prune bound c hc hp hthree hmass
  obtain ⟨K, hK⟩ := bound c hc hp hthree hmass
  refine ⟨K + c, ?_⟩
  intro a S ha hs hprime hbal
  have hd : (∏ p ∈ S, (1 + p)) ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
    rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc 2 (2 ^ a) c, ← hbal]
    exact dvd_mul_left _ _
  obtain ⟨T, hTS, hsize, hcop⟩ :=
    prune c (a + 1) S (by rcases hc with ⟨k, hk⟩; omega)
      (fun p h => (hprime p h).1) hd
  have hT := hK a S ha hs hprime hbal T hTS hcop
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R2_H1_R1
