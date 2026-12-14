import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1

/-- Expand the unitary divisor sum using the odd primes of multiplicity one. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ^ 2 ∣ n) →
    ∃ (a : ℕ) (S : Finset ℕ), 0 < a ∧
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧
      n = 2 ^ a * S.prod id ∧
      (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 * n

/-- Graham's prime-chain estimate excludes large dyadic exponents. -/
def H2 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 10 ≤ a → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) ≠ 2 * (2 ^ a * S.prod id)

/-- For small exponents, closing the prime divisors of the dyadic numerator
under odd divisors of their successors determines the entire support. -/
def H3 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 0 < a → a < 10 → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) = 2 * (2 ^ a * S.prod id) →
    (a = 1 ∧ S = {3}) ∨ (a = 2 ∧ S = {3, 5}) ∨
      (a = 6 ∧ S = {3, 5, 7, 13})

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2.H1 := by
  intro expand large small n hn hs
  obtain ⟨a, S, ha, hp, rfl, he⟩ := expand n hn hs
  have hlt : a < 10 := lt_of_not_ge (fun h => large a S h hp he)
  rcases small a S ha hlt hp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals decide

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R2_H1_R1
