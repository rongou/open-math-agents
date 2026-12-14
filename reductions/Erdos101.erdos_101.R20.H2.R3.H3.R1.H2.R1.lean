import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/- Partition each side into consecutive blocks of nearly equal size.
Lines with two points in a single block are charged to distinct pairs
within blocks. Pigeonholing the remaining block quadruples gives cuts
a and b that retain a positive density of transversal lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    ∀ t : ℝ, ∀ B : Finset (AffineSubspace ℝ ℝ²),
    δ * (T.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      2 ≤ (T.filter fun p => p ∈ L ∧ p 0 < t).card ∧
      2 ≤ (T.filter fun p => p ∈ L ∧ t < p 0).card) →
    ∃ a b : ℝ, a < t ∧ t < b ∧ ∃ C : Finset (AffineSubspace ℝ ℝ²),
      ε * (T.card : ℝ)^2 ≤ C.card ∧ ∀ L ∈ C,
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∃ p ∈ T, p ∈ L ∧ p 0 < a) ∧
        (∃ p ∈ T, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
        (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
        (∃ p ∈ T, p ∈ L ∧ b < p 0)

/- Four ordered vertical strips, with one incidence in each strip. -/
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
    (C.card : ℝ) < ε * (T.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1.H2 := by
  intro extract bound δ hδ
  obtain ⟨ε, hε, N, he⟩ := extract δ hδ
  obtain ⟨M, hm⟩ := bound ε hε
  refine ⟨max N M, ?_⟩
  intro T hT alg cap inj t B hB
  by_contra! dense
  obtain ⟨a, b, ha, hb, C, many, strips⟩ :=
    he T ((le_max_left ..).trans hT) inj t B dense hB
  exact (hm T ((le_max_right ..).trans hT) alg cap inj a t b ha hb C strips).not_ge many

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R1
