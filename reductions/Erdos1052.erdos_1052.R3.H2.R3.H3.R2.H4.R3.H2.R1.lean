import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1

/-- Control the largest seed divisor on balanced inputs with bounded seed support. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ≤ B

/-- Consecutive smooth numbers, specialized to a power of two and its successor. -/
def H2 : Prop :=
  ∀ B : ℕ, {a : ℕ | ∀ p ∈ (2 ^ a + 1).primeFactors, p ≤ B}.Finite

/-- Each odd prime power supplies an even factor to the balanced product. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3.H2 := by
  intro hprime hsmooth hbudget K
  obtain ⟨B, hB⟩ := hprime K
  obtain ⟨A, hA⟩ := (hsmooth B).bddAbove
  refine ⟨A + 1, ?_⟩
  intro n hn hbal hseed hcard _
  have ha : n.factorization 2 ≤ A := hA (hB n hn hbal hseed hcard)
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    ((hbudget n hn hbal).trans (Nat.add_le_add_right ha 1))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
