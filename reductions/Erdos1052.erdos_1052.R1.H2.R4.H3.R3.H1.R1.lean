import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H1_R1

open Finset

/-- A bounded set of odd prime divisors meets all the alternating geometric quotients. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ P : Finset ℕ, P ⊆ n.primeFactors ∧ P.card ≤ A ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → q ^ 3 ∣ n → Odd (n.factorization q) →
        ∃ p ∈ P, p ≠ 2 ∧ p ∣ (q ^ n.factorization q + 1) / (q + 1)

/-- Bound the number of geometric quotients divisible by any one odd prime of n. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 →
      (n.primeFactors.filter (fun q => p ∣ (q ^ n.factorization q + 1) / (q + 1) ∧
        Odd (n.factorization q) ∧ q ≠ 2)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩
  refine ⟨A * D, fun n hn hs => ?_⟩
  obtain ⟨P, hP, hcard, hhit⟩ := hA n hn hs
  let S := P.erase 2
  let F := fun p : ℕ => n.primeFactors.filter (fun q =>
    p ∣ (q ^ n.factorization q + 1) / (q + 1) ∧ Odd (n.factorization q) ∧ q ≠ 2)
  apply (card_le_card (t := S.biUnion F) ?_).trans
  · calc
      (S.biUnion F).card ≤ ∑ p ∈ S, (F p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ S, D := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := mem_erase.mp hp
        exact hD n hn hs p (hP hmem) hne
      _ = S.card * D := by simp
      _ ≤ A * D := Nat.mul_le_mul_right D ((card_le_card (erase_subset 2 P)).trans hcard)
  · intro q hq
    obtain ⟨hq, hne, hcube, hodd⟩ := mem_filter.mp hq
    obtain ⟨p, hp, hpodd, hdvd⟩ := hhit q hq hne hcube hodd
    exact mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hpodd, hp⟩,
      mem_filter.mpr ⟨hq, hdvd, hodd, hne⟩⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H1_R1
