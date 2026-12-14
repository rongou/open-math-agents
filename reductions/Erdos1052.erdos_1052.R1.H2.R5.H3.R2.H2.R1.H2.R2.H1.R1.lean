import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1

-- Count the primes with a predecessor by charging each to one divisor of p+1.
-- The singleton valuation allows each predecessor to be charged at most once.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
    let roots := S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p + 1)
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 2 * ∑ p ∈ roots, 1 / ((p : ℚ) - 1)

-- At a root the odd prime factors of p+1 must come from outside the singleton set.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∈ n.primeFactors →
    ¬ 3 ∣ n → 4 ≤ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
    (∀ p ∈ S, B < p) →
    (∑ p ∈ S.filter (fun p => ∀ q ∈ S, ¬ q ∣ p + 1), 1 / ((p : ℚ) - 1)) ≤ 1 / 6

-- The geometric series bounds the elementary symmetric sums in the product.
def H3 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
    (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 3 →
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ 3 / 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2.H1 := by
  intro hcount ⟨B, hroots⟩ hprod
  refine ⟨B, ?_⟩
  intro n hn h5 h3 ha hlarge
  apply hprod
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  · have hr := hroots n hn h5 h3 ha (by
      intro p hp
      obtain ⟨hp, hr, he⟩ := Finset.mem_filter.mp hp
      exact hlarge p hp hr he)
    have hc := hcount n hn
    dsimp only at hc hr
    linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1
