import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1

open EuclideanGeometry
open scoped Classical

/- Order the points by abscissa. Each four-point line has a distinct middle
pair. Few pairs have short index gap, while a long middle gap contributes
to many cuts. Averaging gives one cut with many two-sided secants. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ t : ℝ, ∃ B : Finset (AffineSubspace ℝ ℝ²), δ * (T.card : ℝ)^2 ≤ B.card ∧
      ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        2 ≤ (T.filter fun p => p ∈ L ∧ p 0 < t).card ∧
        2 ≤ (T.filter fun p => p ∈ L ∧ t < p 0).card

/- Geometric core: bound common secants of the point sets on opposite
sides of a vertical separator, uniformly in its position. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    (∀ p ∈ T, ∀ i : Fin 2, IsAlgebraic ℚ (p i)) →
    NonCollinearFor 5 (T : Set ℝ²) →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    ∀ t : ℝ, ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        2 ≤ (T.filter fun p => p ∈ L ∧ p 0 < t).card ∧
        2 ≤ (T.filter fun p => p ∈ L ∧ t < p 0).card) →
      (B.card : ℝ) < δ * (T.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3.H3 := by
  intro cut bound η hη D
  obtain ⟨δ, hδ, N, extract⟩ := cut η hη
  obtain ⟨M, estimate⟩ := bound δ hδ
  refine ⟨max N M, ?_⟩
  intro T hT alg cap dense k v c sep _ _ _ _
  obtain ⟨t, B, many, secants⟩ := extract T ((le_max_left ..).trans hT) cap sep dense
  exact ((estimate T ((le_max_right ..).trans hT) alg cap sep t B secants).not_ge many).elim

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1
