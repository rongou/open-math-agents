import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/- Peel points of degree below half the original average line count per
point, discarding incident lines. Fewer than half the lines can be lost.
Surviving lines have distinct pairs of outer witnesses, so the remaining
point set has unbounded size as the input size grows. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    ∀ a t b : ℝ, a < t → t < b → ∀ C : Finset (AffineSubspace ℝ ℝ²),
    ε * (T.card : ℝ)^2 ≤ C.card →
    (∀ L ∈ C, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∃ p ∈ T, p ∈ L ∧ p 0 < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ T, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b < p 0)) →
    ∃ S ⊆ T, M ≤ S.card ∧ ∃ D : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (∃ p ∈ S, p ∈ L ∧ p 0 < a) ∧
      (∃ p ∈ S, p ∈ L ∧ a < p 0 ∧ p 0 < t) ∧
      (∃ p ∈ S, p ∈ L ∧ t < p 0 ∧ p 0 < b) ∧
      (∃ p ∈ S, p ∈ L ∧ b < p 0)) ∧
      ∀ p ∈ S, (ε / 2) * (S.card : ℝ) ≤ (D.filter fun L => p ∈ L).card

/- A local incidence bound in the four strips. -/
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
    ∃ p ∈ T, ((C.filter fun L => p ∈ L).card : ℝ) < ε * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2.H2 := by
  intro peel sparse ε hε
  obtain ⟨M, hM⟩ := sparse (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := peel ε hε M
  refine ⟨N, ?_⟩
  intro T hT alg cap inj a t b ha hb C hC
  by_contra! dense
  obtain ⟨S, sub, large, D, strips, deg⟩ := hN T hT a t b ha hb C dense hC
  have capS : NonCollinearFor 5 (S : Set ℝ²) := by
    intro U hU
    exact cap U (hU.trans sub)
  obtain ⟨p, hp, low⟩ := hM S large (fun p hp => alg p (sub hp)) capS
    (inj.mono sub) a t b ha hb D strips
  exact low.not_ge (deg p hp)

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H2_R1
