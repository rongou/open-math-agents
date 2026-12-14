import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3_H1_R2

/-! Reduce the low-degree point claim to two counts of noncollinear triangles. -/

namespace OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2_H1_R1

open EuclideanGeometry
open scoped Classical

-- Each four-point line supplies an edge-disjoint triangle. Triangle removal
-- gives cubically many triangles, of which only quadratically many lie on one line.
def H1 : Prop :=
  ∀ u : ℝ, 0 < u → ∃ v : ℝ, 0 < v ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → (∀ b ∈ T, u * T.card ≤ ((T.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)) →
    v * (T.card : ℝ) ^ 3 ≤ (((T ×ˢ T ×ˢ T).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)

-- Bound the number of noncollinear triangles whose three sides are four-point lines.
def H2 : Prop :=
  ∀ v : ℝ, 0 < v → ∃ M : ℕ, ∀ T : Finset ℝ²,
    M ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (((T ×ˢ T ×ˢ T).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ) < v * (T.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2.H1 := by
  intro many few u hu
  obtain ⟨v, hv, N, hN⟩ := many u hu
  obtain ⟨M, hM⟩ := few v hv
  refine ⟨max N M, ?_⟩
  intro T hT hcap
  by_contra! hd
  exact (not_lt_of_ge (hN T ((le_max_left N M).trans hT) hcap hd))
    (hM T ((le_max_right N M).trans hT) hcap)

end OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2_H1_R1
