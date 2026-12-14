import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Odd valuations in the unitary divisor product.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors, q ≠ 2 →
    n.factorization q = ∑ r ∈ n.primeFactors, (r ^ n.factorization r + 1).factorization q

-- Primes receiving a large valuation from a single prime power.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      B < n.primeFactors.sup (fun r => (r ^ n.factorization r + 1).factorization q))).card ≤ B

-- Primes receiving a large aggregate valuation after discounting their largest contributor.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p % 8 = 1 → B < n.factorization p →
    (n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
      B < (∑ r ∈ n.primeFactors, (r ^ n.factorization r + 1).factorization q) -
        n.primeFactors.sup (fun r => (r ^ n.factorization r + 1).factorization q))).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro hval
  rintro ⟨A, hsingle⟩ ⟨B, hrest⟩
  refine ⟨A + B + 1, ?_⟩
  intro n hn hc p hp ho hm he
  specialize hsingle n hn hc p hp ho hm (by omega)
  specialize hrest n hn hc p hp ho hm (by omega)
  let v := fun r q : ℕ => (r ^ n.factorization r + 1).factorization q
  let peak := fun q => n.primeFactors.sup (fun r => v r q)
  let single := n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧ A < peak q)
  let rest := n.primeFactors.filter (fun q => q ≠ p ∧ q ≠ 2 ∧
    B < (∑ r ∈ n.primeFactors, v r q) - peak q)
  refine (Finset.card_le_card (t := (single ∪ rest) ∪ {2}) ?_).trans ?_
  swap
  · apply le_trans (Finset.card_union_le ..)
    apply le_trans (Nat.add_le_add_right (Finset.card_union_le ..) _)
    exact Nat.add_le_add (Nat.add_le_add hsingle hrest) (by simp)
  · intro q hq
    obtain ⟨hq, hqp, hexp⟩ := Finset.mem_filter.mp hq
    by_cases htwo : q = 2
    · exact Finset.mem_union_right _ (by simpa using htwo)
    apply Finset.mem_union_left _
    by_cases hs : A < n.primeFactors.sup (fun r => (r ^ n.factorization r + 1).factorization q)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqp, htwo, hs⟩)
    · apply Finset.mem_union_right _
      apply Finset.mem_filter.mpr
      refine ⟨hq, hqp, htwo, ?_⟩
      change B < (∑ r ∈ n.primeFactors, (r ^ n.factorization r + 1).factorization q) - n.primeFactors.sup (fun r => (r ^ n.factorization r + 1).factorization q)
      rw [← hval n hn q hq htwo]
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
