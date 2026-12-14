import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Recover a Cunningham pair from its larger endpoint, then partition the endpoints. -/
-- Source: reductions/Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H1.R1.lean

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1_H1_R1

open Finset

/-- Larger endpoints supplied by the power-of-two component. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := S.filter (fun q => q % 12 = 1 ∧ (q + 1) / 2 ∈ S)
    (T.filter (fun q => q ∣ 1 + 2 ^ n.factorization 2)).card ≤ A

/-- Larger endpoints requiring a source among the odd components. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := S.filter (fun q => q % 12 = 1 ∧ (q + 1) / 2 ∈ S)
    (T.filter (fun q => ¬ q ∣ 1 + 2 ^ n.factorization 2)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n perfect S F _ _ pairs
  let T := S.filter (fun q => q % 12 = 1 ∧ (q + 1) / 2 ∈ S)
  let edge := fun q : ℕ => ({(q + 1) / 2, q} : Finset ℕ)
  have sub : F ⊆ T.image edge := by
    intro e he
    obtain ⟨p, hp, q, hq, _, _, _, modq, rel, rfl⟩ := pairs e he
    have half : (q + 1) / 2 = p := by omega
    refine mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, modq, half.symm ▸ hp⟩, ?_⟩
    simp only [edge, half]
  have total : T.card ≤ A + B := by
    rw [← card_filter_add_card_filter_not (s := T) (p := fun q => q ∣ 1 + 2 ^ n.factorization 2)]
    exact Nat.add_le_add (ha n perfect) (hb n perfect)
  exact (card_le_card sub).trans (card_image_le.trans total)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1_H1_R1
