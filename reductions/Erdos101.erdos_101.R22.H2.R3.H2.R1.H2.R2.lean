import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

-- Encode each transversal by its two extreme points.
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ), a < b → b < c →
    let E := (T ×ˢ T).filter (fun e => f e.1 < a ∧ c ≤ f e.2 ∧
      (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ b ≤ f p ∧ f p < c))
    (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
      (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
      (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}).ncard : ℝ) ≤ (E.card : ℝ)

-- Supersaturation of injective four-cycles in a dense bipartite graph.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (E : Finset (ℝ² × ℝ²)), N ≤ T.card → E ⊆ T ×ˢ T →
    η * (T.card : ℝ)^2 ≤ E.card →
    δ * (T.card : ℝ)^4 ≤ ((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter (fun r =>
      r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2 ∧
      (r.1.1, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧
      (r.1.2, r.2.1) ∈ E ∧ (r.1.2, r.2.2) ∈ E)).card : ℝ)

-- Geometric core: few quadrangles with both intermediate strips
-- supplying a point on every one of the four cross-lines.
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ T : Finset ℝ², K ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → ∀ (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ),
    a < b → b < c →
    let E := (T ×ˢ T).filter (fun e => f e.1 < a ∧ c ≤ f e.2 ∧
      (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ line[ℝ, e.1, e.2] ∧ b ≤ f p ∧ f p < c))
    ((((T ×ˢ T) ×ˢ (T ×ˢ T)).filter (fun r =>
      r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2 ∧
      (r.1.1, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧
      (r.1.2, r.2.1) ∈ E ∧ (r.1.2, r.2.2) ∈ E)).card : ℝ) < δ * (T.card : ℝ)^4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1.H2 := by
  intro encode cycles sparse η hη
  obtain ⟨δ, hδ, N, hN⟩ := cycles η hη
  obtain ⟨K, hK⟩ := sparse δ hδ
  refine ⟨max N K, ?_⟩
  intro T hsize hfree f a b c hab hbc
  by_contra! hdense
  have hedges := le_trans hdense (encode T f a b c hab hbc)
  have hlower := hN T _ (le_trans (le_max_left _ _) hsize)
    (Finset.filter_subset _ _) hedges
  exact (not_lt_of_ge hlower)
    (hK T (le_trans (le_max_right _ _) hsize) hfree f a b c hab hbc)

end OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1_H2_R2
