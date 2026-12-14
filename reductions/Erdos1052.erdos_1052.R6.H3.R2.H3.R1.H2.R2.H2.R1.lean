import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2

/-! Count prime-power successors at a fixed level by their contribution to an odd prime valuation. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1

/-- Removing selected successor factors from the unitary product leaves
enough copies of q to pay for every remaining multiple of q. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, Nat.Prime q → q ≠ 2 →
    ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      ((n.primeFactors \ S).filter (fun p => q ∣ 1 + p ^ n.factorization p)).card +
        (∑ p ∈ S, (1 + p ^ n.factorization p).factorization q) ≤ n.factorization q

/-- The successors outside a prescribed level, together with at most one
exceptional successor on that level, account for all but bounded
q-adic multiplicity. The exceptional prime may depend on n and q. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 → ∃ r : ℕ,
      n.factorization q ≤ B +
        ∑ p ∈ n.primeFactors.filter (fun p =>
          padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r),
          (1 + p ^ n.factorization p).factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2.H2 := by
  intro budget concentration j
  obtain ⟨B, hb⟩ := concentration j
  refine ⟨B + 1, ?_⟩
  intro n hn h3 h5 q hq hodd
  obtain ⟨r, hr⟩ := hb n hn h3 h5 q hq hodd
  let S := n.primeFactors.filter (fun p =>
    padicValNat 2 (1 + p ^ n.factorization p) ≠ j ∨ p = r)
  let T := (n.primeFactors \ S).filter (fun p => q ∣ 1 + p ^ n.factorization p)
  have hpay := budget n hn q hq hodd S (Finset.filter_subset _ _)
  change T.card + (∑ p ∈ S, (1 + p ^ n.factorization p).factorization q) ≤ _ at hpay
  change n.factorization q ≤ B + (∑ p ∈ S, (1 + p ^ n.factorization p).factorization q) at hr
  have sub : n.primeFactors.filter (fun p => padicValNat 2 (1 + p ^ n.factorization p) = j ∧
      q ∣ 1 + p ^ n.factorization p) ⊆ insert r T := by
    intro p hp
    obtain ⟨hp, hj, hd⟩ := Finset.mem_filter.mp hp
    by_cases he : p = r
    · exact Finset.mem_insert.mpr (Or.inl he)
    · have hs : p ∉ S := by simp [S, hj, he]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hp, hs⟩, hd⟩))
  have hcount := (Finset.card_le_card sub).trans (Finset.card_insert_le r T)
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1
