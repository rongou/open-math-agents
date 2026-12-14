import OMAReductions.R_Erdos101_erdos_101_R22_H2_R3

namespace OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1

open EuclideanGeometry

-- Sort along a generic projection and cut into m almost equal blocks.
-- A line using a block twice consumes a pair there, costing O(n²/m)
-- lines in total. Pigeonhole the survivors by their four block indices.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T, δ * T.card ≤
      (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | p ∈ L}).ncard : ℝ)) →
    ∃ (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ), a < b ∧ b < c ∧
      η * (T.card : ℝ)^2 ≤
        (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
          (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
          (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
          (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
          (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}).ncard : ℝ)

-- Ordered transversal problem: each counted line visits each strip once.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ T : Finset ℝ², K ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → ∀ (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ),
    a < b → b < c →
    (({L ∈ linesWithPointsFor 4 (T : Set ℝ²) |
      (∃ p ∈ T, p ∈ L ∧ f p < a) ∧
      (∃ p ∈ T, p ∈ L ∧ a ≤ f p ∧ f p < b) ∧
      (∃ p ∈ T, p ∈ L ∧ b ≤ f p ∧ f p < c) ∧
      (∃ p ∈ T, p ∈ L ∧ c ≤ f p)}).ncard : ℝ) < η * (T.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22_H2_R3.H2 := by
  intro extract bound δ hδ
  obtain ⟨η, hη, N, hN⟩ := extract δ hδ
  obtain ⟨K, hK⟩ := bound η hη
  refine ⟨max N K, ?_⟩
  intro T hsize hf
  by_contra! hdense
  obtain ⟨f, a, b, c, hab, hbc, hmany⟩ :=
    hN T (le_trans (le_max_left _ _) hsize) hf hdense
  exact (not_lt_of_ge hmany)
    (hK T (le_trans (le_max_right _ _) hsize) hf f a b c hab hbc)

end OMA.R_Erdos101_erdos_101_R22_H2_R3_H2_R1
