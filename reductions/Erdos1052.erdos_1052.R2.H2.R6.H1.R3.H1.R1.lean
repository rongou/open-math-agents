import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1

/-- Bound the number of simple odd prime factors for a fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    3 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) →
    1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      S.card ≤ K

/-- Bounded-length products of abundancy factors give bounded exponents.
Along a putative unbounded sequence, pass to a subsequence on which each
ordered simple prime is constant or tends to infinity. The limiting
product of the constant factors would already attain the required ratio,
although every finite completion has the extra factor from the power of two. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c →
    ∀ K : ℕ, ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → S.card ≤ K →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) *
        (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3.H1 := by
  intro count height c hc hp hthree hmass
  obtain ⟨K, hK⟩ := count c hc hp hthree hmass
  obtain ⟨B, hB⟩ := height c hc K
  refine ⟨Finset.range (B + 1), ?_⟩
  intro a S ha hs hprime hbal r hr
  have hcard := hK a S ha hs hprime hbal
  have hab := hB a S ha hcard hprime hbal
  have hra := Nat.le_of_dvd (by omega : 0 < a) (Nat.dvd_of_mem_primeFactors hr)
  exact Finset.mem_range.mpr (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R3_H1_R1
