import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2

/-! Split digit failures at a logarithmic prime cutoff. -/
namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped Classical BigOperators

/-- Retain a fixed share after testing primes above the logarithmic cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ B : ℕ, k + 2 ≤ B → ∃ L : ℕ, ∀ Y ≥ L,
    let M := B.factorial ^ (k + 1)
    let S := (range (Y ^ 2)).filter fun t =>
      ∀ i ≤ k, ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ≤ Y
    let P := fun t : ℕ =>
      let n := M * (t + 1) - 1
      ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p → Nat.log 2 Y < p →
        ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)
    S.card ≤ C * (S.filter P).card

/-- The relative frequency of small-prime digit failures tends to zero. -/
def H2 : Prop :=
  ∀ k B : ℕ, k + 2 ≤ B → ∀ E : ℕ, ∃ L : ℕ, ∀ Y ≥ L,
    let M := B.factorial ^ (k + 1)
    let S := (range (Y ^ 2)).filter fun t =>
      ∀ i ≤ k, ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ≤ Y
    let Q := fun t : ℕ =>
      let n := M * (t + 1) - 1
      ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p → p ≤ Nat.log 2 Y →
        ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)
    E * (S.filter fun t => ¬ Q t).card ≤ S.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro hlarge hsmall k
  obtain ⟨C, hc⟩ := hlarge k
  refine ⟨2 * C, ?_⟩
  intro B hB
  obtain ⟨J, hj⟩ := hc B hB
  obtain ⟨K, hk⟩ := hsmall k B hB (2 * C)
  refine ⟨max J K, ?_⟩
  intro Y hY
  let M := B.factorial ^ (k + 1)
  let S := (range (Y ^ 2)).filter fun t =>
    ∀ i ≤ k, ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ≤ Y
  let P := fun t : ℕ =>
    let n := M * (t + 1) - 1
    ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p → Nat.log 2 Y < p →
      ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)
  let Q := fun t : ℕ =>
    let n := M * (t + 1) - 1
    ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p → p ≤ Nat.log 2 Y →
      ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)
  let G := S.filter fun t =>
    let n := M * (t + 1) - 1
    ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p →
      ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)
  let F := S.filter fun t => ¬ Q t
  change S.card ≤ 2 * C * G.card
  have a : S.card ≤ C * (S.filter P).card := hj Y ((le_max_left J K).trans hY)
  have b : 2 * C * F.card ≤ S.card := hk Y ((le_max_right J K).trans hY)
  have sub : S.filter P ⊆ G ∪ F := by
    intro t ht
    obtain ⟨hs, hp⟩ := mem_filter.mp ht
    by_cases hq : Q t
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hs, ?_⟩
      dsimp only
      intro i hi p hpf hb
      rcases le_or_gt p (Nat.log 2 Y) with h | h
      · exact hq i hi p hpf hb h
      · exact hp i hi p hpf hb h
    · exact mem_union_right _ (mem_filter.mpr ⟨hs, hq⟩)
  have d := (card_le_card sub).trans (card_union_le G F)
  have e := a.trans (Nat.mul_le_mul_left C d)
  rw [Nat.mul_add] at e
  rw [Nat.mul_assoc] at b ⊢
  omega

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2_H2_R1
