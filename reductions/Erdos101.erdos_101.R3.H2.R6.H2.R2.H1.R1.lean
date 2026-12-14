import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2

/-! Count rich four-cliques and extract their opposite sides. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Each four-point line supplies an edge-disjoint clique in the graph of
rich pairs. Four-clique removal upgrades their quadratic packing to
quartic density of four-element cliques, including degenerate ones. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ d N : ℕ, 0 < d ∧ ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    let R := linesWithPointsFor 4 (T : Set ℝ²)
    T.card ^ 2 ≤ s * R.ncard →
    let Q := (T.powersetCard 4).filter (fun A =>
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q → line[ℝ,p,q] ∈ R)
    T.card ^ 4 ≤ d * Q.card

/-- At most cubically many cliques contain a collinear triple. Group
the remaining cliques by an ordered baseline pair and the opposite line.
Four points on each rich line bound the multiplicities in both averages. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k P : ℕ, 0 < k ∧ ∀ T : Finset ℝ², P ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    let R := linesWithPointsFor 4 (T : Set ℝ²)
    let Q := (T.powersetCard 4).filter (fun A =>
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q → line[ℝ,p,q] ∈ R)
    T.card ^ 4 ≤ d * Q.card →
    ∃ F : Finset (AffineSubspace ℝ ℝ²), (↑F : Set _) ⊆ R ∧
      T.card ^ 2 ≤ k * F.card ∧ ∀ L ∈ F,
      ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      ∃ G : Finset (AffineSubspace ℝ ℝ²), (↑G : Set _) ⊆ R ∧
        T.card ^ 2 ≤ k * G.card ∧ ∀ M ∈ G,
          2 ≤ (T.filter (fun x => x ∈ M ∧ x ∉ L ∧
            line[ℝ,p,x] ∈ R ∧ line[ℝ,q,x] ∈ R)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2.H1 := by
  intro count extract s hs
  obtain ⟨d, N, hd, many⟩ := count s hs
  obtain ⟨k, P, hk, sides⟩ := extract d hd
  refine ⟨k, max N P, hk, ?_⟩
  intro T hT cap R dense
  exact sides T ((le_max_right _ _).trans hT) cap
    (many T ((le_max_left _ _).trans hT) cap dense)

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H1_R1
