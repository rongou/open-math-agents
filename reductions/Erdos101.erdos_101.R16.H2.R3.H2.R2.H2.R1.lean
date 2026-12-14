import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3_H2_R2

/-! Coordinate doubling reduces rich-triangle sparsity to an octahedron count. -/

namespace OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

-- Three applications of Cauchy-Schwarz, doubling one coordinate at a time.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (F : Finset (ℝ² × ℝ² × ℝ²)) (d : ℝ), 0 < d →
    F ⊆ S ×ˢ S ×ˢ S → d * (S.card : ℝ) ^ 3 ≤ (F.card : ℝ) →
    let P := S ×ˢ S
    d ^ 8 * (S.card : ℝ) ^ 6 ≤
    (((P ×ˢ P ×ˢ P).filter (fun q =>
      ∀ a ∈ ({q.1.1, q.1.2} : Finset ℝ²),
      ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset ℝ²),
      ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset ℝ²), (a, b, c) ∈ F)).card : ℝ)

-- Count ordered octahedra with all eight faces supported by rich lines.
-- Endpoints of an opposite pair may coincide.
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    let F := (S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let P := S ×ˢ S
    (((P ×ˢ P ×ˢ P).filter (fun q =>
      ∀ a ∈ ({q.1.1, q.1.2} : Finset ℝ²),
      ∀ b ∈ ({q.2.1.1, q.2.1.2} : Finset ℝ²),
      ∀ c ∈ ({q.2.2.1, q.2.2.2} : Finset ℝ²), (a, b, c) ∈ F)).card : ℝ) < e * (S.card : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2.H2 := by
  intro double sparse d hd
  obtain ⟨N, bound⟩ := sparse (d ^ 8) (pow_pos hd 8)
  refine ⟨N, ?_⟩
  intro S hn cap
  let F := (S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  apply lt_of_not_ge
  intro dense
  exact (bound S hn cap).not_ge (double S F d hd (Finset.filter_subset _ _) dense)

end OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2_H2_R1
