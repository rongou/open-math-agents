import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1

open Finset
open scoped Classical

-- In a partial injection each pair meets at most two other pairs.
def H1 : Prop := ∀ (X : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (X : Set ℕ) →
  ∃ Y ⊆ X, X.card ≤ 3 * Y.card ∧
    ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → Disjoint ({p, f p} : Finset ℕ) {q, f q}

-- Bound collections of primitive-divisor pairs on mutually disjoint prime supports.
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let edge := fun p r : ℕ => r ∣ p^n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2*n.factorization p
    4 ≤ S.card → ∀ (Y : Finset ℕ) (f : ℕ → ℕ), Y ⊆ R →
      (∀ p ∈ Y, f p ∈ R ∧ edge p (f p)) →
      (∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → Disjoint ({p, f p} : Finset ℕ) {q, f q}) →
      Y.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2.H2 := by
  rintro extract ⟨K, bound⟩
  refine ⟨3 * K, ?_⟩
  intro n hn S R edge four X f sub inj edges
  obtain ⟨Y, hYX, size, separate⟩ := extract X f inj
  exact size.trans (Nat.mul_le_mul_left 3
    (bound n hn four Y f (hYX.trans sub) (fun p hp => edges p (hYX hp)) separate))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1
