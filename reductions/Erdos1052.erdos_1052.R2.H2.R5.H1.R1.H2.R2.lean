import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R5.H1.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2

-- Every odd successor divisor outside the fixed core must occur in S and has multiplicity one.
def H1 : Prop :=
  ∀ (c a u : ℕ) (S : Finset ℕ),
    (∀ r ∈ S, r.Prime) →
    u * (∏ r ∈ S, (1 + r)) = (2 * (2 ^ a * c)) * ∏ r ∈ S, r →
    ∀ p ∈ S, ∀ q ∈ (1 + p).primeFactors.erase 2, q ∣ c ∨ (q ∈ S ∧ ¬ q ^ 2 ∣ 1 + p)

-- Bound an internal successor whose odd factors all occur among the simple primes.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      Odd a → (∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ a ∧ ∃ l j : ℕ, l.Prime ∧ l % 6 = 5 ∧ d = l ^ (j + 1)) →
        D.card ≤ c.primeFactors.card + c.factorization 3) →
      ∀ p ∈ S, let T := (1 + p).primeFactors.erase 2
               T.Nonempty → (∀ q ∈ T, q ∈ S ∧ ¬ q ^ 2 ∣ 1 + p) → (∀ q ∈ T, q % 3 = 1) → ∃ q ∈ T, q ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1.H2 := by
  intro support internal c hc powerful
  obtain ⟨B, bound⟩ := internal c hc powerful
  refine ⟨max c B, ?_⟩
  intro a S b u ha size interval primes balance odd layers p hp T nonempty residues
  by_cases inside : ∀ q ∈ T, q ∈ S ∧ ¬ q ^ 2 ∣ 1 + p
  · obtain ⟨q, hq, small⟩ := bound a S ha size interval primes balance odd layers p hp
      nonempty inside residues
    exact ⟨q, hq, small.trans (Nat.le_max_right _ _)⟩
  · simp only [not_forall] at inside
    obtain ⟨q, hq, outside⟩ := inside
    have divides := (support c a u S (fun r hr => (primes r hr).1) balance p hp q hq).resolve_right outside
    exact ⟨q, hq, (Nat.le_of_dvd hc.pos divides).trans (Nat.le_max_left _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2
