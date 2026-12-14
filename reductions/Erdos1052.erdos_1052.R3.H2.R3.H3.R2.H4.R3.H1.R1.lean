import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H1_R1

/-- Bound the number of distinct multiplicative orders represented in the seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    ((2 ^ n.factorization 2 + 1).primeFactors.image
      (fun p => orderOf (2 : ZMod p))).card ≤ A

/-- Bound the multiplicity of one represented order among odd primes of n. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    ∀ q ∈ (2 ^ n.factorization 2 + 1).primeFactors,
      ((n.primeFactors.erase 2).filter
        (fun p => orderOf (2 : ZMod p) = orderOf (2 : ZMod q))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n hn heq hsub
  let s := (2 ^ n.factorization 2 + 1).primeFactors
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  apply le_trans (Finset.card_le_mul_card_image (f := f) s B ?_)
  · exact Nat.mul_le_mul_left B (hA n hn heq hsub)
  · intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hB n hn heq q hq)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H1_R1
