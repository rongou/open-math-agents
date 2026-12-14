import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H1_R1

-- Cover all nonunit cofactors by a bounded number of prime divisors.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    let D := S.image (fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2)
    ∃ Q : Finset ℕ, Q.card ≤ K ∧ (∀ q ∈ Q, Nat.Prime q) ∧
      ∀ d ∈ D, d ≠ 1 → ∃ q ∈ Q, q ∣ d

-- Bound the number of distinct cofactors drawing on a single prime divisor.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
    let D := S.image (fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2)
    ∀ q : ℕ, Nat.Prime q → (D.filter (fun d => q ∣ d)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L + 1, fun n hn => ?_⟩
  let S := n.primeFactors.filter
      (fun p => p % 12 = 7 ∧ 7 ≤ p ∧ n.factorization p = 1 ∧
        ¬ 5 ∣ 1 + p ∧ 2 ≤ (1 + p).factorization 2)
  let D := S.image (fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2)
  obtain ⟨Q, hQ, hprime, hcover⟩ := hK n hn
  let F := fun q : ℕ => D.filter (fun d => q ∣ d)
  have sub : D ⊆ insert 1 (Q.biUnion F) := by
    intro d hd
    by_cases h : d = 1
    · exact Finset.mem_insert.mpr (Or.inl h)
    obtain ⟨q, hq, hqd⟩ := hcover d hd h
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨q, hq, Finset.mem_filter.mpr ⟨hd, hqd⟩⟩))
  calc
    D.card ≤ (insert 1 (Q.biUnion F)).card := Finset.card_le_card sub
    _ ≤ (Q.biUnion F).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ q ∈ Q, (F q).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _q ∈ Q, L) + 1 := Nat.add_le_add_right
      (Finset.sum_le_sum fun q hq => hL n hn q (hprime q hq)) _
    _ ≤ K * L + 1 := by simpa using Nat.add_le_add_right (Nat.mul_le_mul_right L hQ) 1

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R2_H2_R1_H1_R1
