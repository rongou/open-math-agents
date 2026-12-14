import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/- Bipartite rectangle supersaturation on the two outer strips. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∀ a t b : ℝ, a < t → t < b → ∀ C : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∃ p ∈ T, p ∈ L ∧ p 0 < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b < p 0)) →
    (∀ p ∈ T, ε * T.card ≤ ((C.filter fun L => p ∈ L).card : ℝ)) →
    let E := fun (x y : ℝ²) => x 0 < a ∧ b < y 0 ∧ ∃ L ∈ C, x ∈ L ∧ y ∈ L
    let P := T ×ˢ T
    let Q := (P ×ˢ P).filter fun z =>
      z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
      E z.1.1 z.2.1 ∧ E z.1.1 z.2.2 ∧ E z.1.2 z.2.1 ∧ E z.1.2 z.2.2
    δ * (T.card : ℝ)^4 ≤ Q.card

/- Count pairs of left endpoints with two distinct common right endpoints,
where each of the four joining lines has both middle witnesses. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    (∀ p ∈ T, ∀ i : Fin 2, IsAlgebraic ℚ (p i)) →
    NonCollinearFor 5 (T : Set ℝ²) →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    ∀ a t b : ℝ, a < t → t < b → ∀ C : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∃ p ∈ T, p ∈ L ∧ p 0 < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b < p 0)) →
    let E := fun (x y : ℝ²) => x 0 < a ∧ b < y 0 ∧ ∃ L ∈ C, x ∈ L ∧ y ∈ L
    let P := T ×ˢ T
    let Q := (P ×ˢ P).filter fun z =>
      z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
      E z.1.1 z.2.1 ∧ E z.1.1 z.2.2 ∧ E z.1.2 z.2.1 ∧ E z.1.2 z.2.2
    (Q.card : ℝ) < ε * (T.card : ℝ)^4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro many few ε hε
  obtain ⟨δ, hδ, N, lower⟩ := many ε hε
  obtain ⟨M, upper⟩ := few δ hδ
  refine ⟨max N M, ?_⟩
  intro T hT alg cap inj a t b ha hb C hC
  by_contra! dense
  exact (upper T (le_trans (le_max_right _ _) hT) alg cap inj a t b ha hb C hC).not_ge
    (lower T (le_trans (le_max_left _ _) hT) cap a t b ha hb C hC dense)

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
