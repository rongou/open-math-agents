import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2_H2_R1

open Finset
open scoped Classical

/-- Bound the number of repeated components having a private primitive divisor. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let F := fun p : ℕ => S.filter (fun r =>
    r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p ∧
    ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1)
  4 ≤ S.card → (R.filter (fun p => (F p).Nonempty)).card ≤ C

/-- Bound the number of private primitive divisors at any one repeated component. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let F := fun p : ℕ => S.filter (fun r =>
    r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p ∧
    ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1)
  4 ≤ S.card → ∀ p ∈ R, (F p).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2.H2 := by
  classical
  intro ⟨A, support⟩ ⟨B, fiber⟩
  refine ⟨A * B, ?_⟩
  intro n hn S R four
  let F := fun p : ℕ => S.filter (fun r =>
    r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p ∧
    ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1)
  let T := R.filter (fun p => (F p).Nonempty)
  have hT : T.card ≤ A := support n hn four
  change (∑ p ∈ R, (F p).card) ≤ A * B
  calc
    _ = ∑ p ∈ T, (F p).card := by
      apply (sum_subset (filter_subset _ _) _).symm
      intro p hp hout
      have he : ¬ (F p).Nonempty := fun h => hout (mem_filter.mpr ⟨hp, h⟩)
      simp [not_nonempty_iff_eq_empty.mp he]
    _ ≤ ∑ _p ∈ T, B := by
      apply sum_le_sum
      intro p hp
      exact fiber n hn four p (mem_filter.mp hp).1
    _ = T.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B hT

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2_H2_R1
