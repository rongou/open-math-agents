import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1

/-- Allocate the valuation of each prime between a divisor sum factor and its cofactor. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ d : ℕ, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →
    ∀ q ∈ (1 + p ^ d).primeFactors, n.factorization q ≤
      (1 + p ^ d).factorization q + (2 * n / (1 + p ^ d)).factorization q

def H2 : Prop := by
  classical
  exact ∀ j : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ d : ℕ, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →
    ((1 + p ^ d).primeFactors.filter (fun q => q ≠ 2 ∧
      (1 + q).factorization 2 = j ∧ 2 ≤ (1 + p ^ d).factorization q)).card ≤ C

def H3 : Prop := by
  classical
  exact ∀ j : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,
    ∀ d : ℕ, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →
    ((1 + p ^ d).primeFactors.filter (fun q => q ≠ 2 ∧
      (1 + q).factorization 2 = j ∧ 2 ≤ (2 * n / (1 + p ^ d)).factorization q)).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1.H2 := by
  classical
  intro hval hfactor hcofactor j
  obtain ⟨A, hA⟩ := hfactor j
  obtain ⟨B, hB⟩ := hcofactor j
  refine ⟨A + B, fun n hn hns p hp d hd => ?_⟩
  specialize hA n hn hns p hp d hd
  specialize hB n hn hns p hp d hd
  apply le_trans (Finset.card_le_card ?_) ((Finset.card_union_le _ _).trans (Nat.add_le_add hA hB))
  intro q hq
  obtain ⟨hm, hne, htwo, ⟨k, hk⟩, hj, _⟩ := Finset.mem_filter.mp hq
  have hv := hval n hn hns p hp d hd q hm
  by_cases hs : 2 ≤ (1 + p ^ d).factorization q
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hne, hj, hs⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hne, hj, by omega⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1
