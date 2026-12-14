import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3

namespace OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2

open EuclideanGeometry
open scoped Classical

-- The geometric step asks for a single point incident to few four-point lines.
def H1 : Prop :=
  ∀ u : ℝ, 0 < u → ∃ M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → ∃ b ∈ T,
      ((T.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ) < u * T.card

-- Peel low-degree points, charging the loss of each four-point line to its first deletion.
def H2 : Prop :=
  ∀ t e : ℝ, 0 < t → 0 < e → ∀ M : ℕ, ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    e * S.card ≤ ((S.filter (fun b =>
      t * (S.card : ℝ) ≤ ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) →
    ∃ T ⊆ S, M ≤ T.card ∧ NonCollinearFor 5 (T : Set ℝ²) ∧ ∀ b ∈ T,
      t * e / 8 * T.card ≤ ((T.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18_H2_R3.H1 := by
  intro sparse peel t e ht he
  obtain ⟨M, hM⟩ := sparse (t * e / 8) (by positivity)
  obtain ⟨N, hN⟩ := peel t e ht he M
  refine ⟨N, ?_⟩
  intro S hS hcap
  by_contra! hd
  obtain ⟨T, _, hsize, hcapT, hdeg⟩ := hN S hS hcap hd
  obtain ⟨b, hb, hlow⟩ := hM T hsize hcapT
  exact (not_lt_of_ge (hdeg b hb)) hlow

end OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2
