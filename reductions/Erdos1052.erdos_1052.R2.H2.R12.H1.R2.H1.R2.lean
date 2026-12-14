import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R2

-- A core-dependent cutoff for the two-adic orders of shifted primes.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → ∀ p ∈ S, (1+p).factorization 2 ≤ L

-- Bound the population at a prescribed two-adic order.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ j : ℕ, ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → (S.filter fun p => (1+p).factorization 2 = j).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2.H1 := by
  intro cutoff population c odd powerful
  obtain ⟨L, hL⟩ := cutoff c odd powerful
  choose K hK using population c odd powerful
  refine ⟨∑ j ∈ Finset.range (L+1), K j, ?_⟩
  intro a S even large b u card range primes balance
  let v := fun p : ℕ => (1+p).factorization 2
  have covers : ∀ p ∈ S, v p ∈ Finset.range (L+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hL a S even large card range primes balance p hp))
  rw [Finset.card_eq_sum_card_fiberwise covers]
  exact Finset.sum_le_sum fun j _ => hK j a S even large card range primes balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R2
