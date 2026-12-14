import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Three clean blocks would give a collinear triple of intersections on
twelve independent anchors. Thus two distinct points use exceptional secants. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (P : Fin 4 → Finset ℝ²),
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∃ q : Fin 4 → ℝ², Function.Injective q ∧
          ∀ i, q i ∈ U ∧ q i ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, ∃ c ∈ P i, ∃ d ∈ P i,
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
            line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
            q i ∈ line[ℝ, a, b] ∧ q i ∈ line[ℝ, c, d]) →
      ∀ D : Finset ℝ²,
        AlgebraicIndependent ℚ
          (fun z : ↥((univ.biUnion P \ D) ×ˢ (univ : Finset (Fin 2))) => z.val.1 z.val.2) →
        ∀ L ∈ A, 2 ≤ (({q ∈ U | ∃ i, ∃ a ∈ (P i ∩ D), ∃ b ∈ P i,
          a ≠ b ∧ q ∈ line[ℝ, a, b]}).filter (fun q => q ∈ L)).card

/-- Each ordered exceptional-anchor pair covers at most two points. -/
def H2 : Prop :=
  ∀ (U : Finset ℝ²) (P : Fin 4 → Finset ℝ²) (D : Finset ℝ²),
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    ({q ∈ U | ∃ i, ∃ a ∈ (P i ∩ D), ∃ b ∈ P i,
          a ≠ b ∧ q ∈ line[ℝ, a, b]}).card ≤
      2 * ∑ i, (P i).card * ((P i) ∩ D).card

/-- Each line contributes two marked incidences and each marked point uses
three distinct other points per incident line. -/
def H3 : Prop :=
  ∀ (U B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)), B ⊆ U →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    (∀ L ∈ A, 2 ≤ (B.filter (fun q => q ∈ L)).card) →
    6 * A.card ≤ (U.card - 1) * B.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3.H1 := by
  classical
  intro generic cover count U P disj apart cap A lines D independent
  let B := {q ∈ U | ∃ i, ∃ a ∈ (P i ∩ D), ∃ b ∈ P i,
          a ≠ b ∧ q ∈ line[ℝ, a, b]}
  have sub : B ⊆ U := filter_subset _ _
  have h := count U B A sub (fun L hL => (lines L hL).1)
    (generic U P disj apart cap A lines D independent)
  have k := h.trans (Nat.mul_le_mul_left (U.card - 1) (cover U P D apart cap))
  rw [← Nat.mul_assoc, Nat.mul_comm (U.card - 1) 2, Nat.mul_assoc] at k
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R1_H2_R3_H1_R1
