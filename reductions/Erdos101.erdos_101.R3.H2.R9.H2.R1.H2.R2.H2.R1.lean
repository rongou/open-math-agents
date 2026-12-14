import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

-- Count closed walks of length four in the graph joining points on a common line.
-- With no five collinear, each incident four-point line supplies three distinct neighbors.
def H1 : Prop :=
  ∀ (n s k : ℕ) (U' : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
    NonCollinearFor 5 (U' : Set ℝ²) →
    (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²)) →
    U'.card ≤ n → n ≤ k * U'.card →
    (∀ p ∈ U', n ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card) →
    let V := fun p : ℝ² => U'.filter (fun q => p ≠ q ∧ ∃ L ∈ A', p ∈ L ∧ q ∈ L)
    n ^ 4 ≤ (4 * s * k) ^ 4 * (∑ p ∈ U', ∑ q ∈ U', ((V p ∩ V q).card) ^ 2)

-- Geometric fourth-moment estimate, with no minimum-degree assumption.
def H2 : Prop :=
  ∀ C D m : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) →
        let V := fun p : ℝ² => U'.filter (fun q => p ≠ q ∧ ∃ L ∈ A', p ∈ L ∧ q ∈ L)
        m * (∑ p ∈ U', ∑ q ∈ U', ((V p ∩ V q).card) ^ 2) < T.card ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2.H2 := by
  intro lower upper s C D k hs
  obtain ⟨N, bound⟩ := upper C D ((4 * s * k) ^ 4)
  refine ⟨N, ?_⟩
  intro T B
  dsimp only
  intro hN hnc hBT hsize hgen hD U hU A hA hmin
  have hUT : U ⊆ T := hU.trans Finset.sdiff_subset
  have hncU : NonCollinearFor 5 (U : Set ℝ²) := by
    intro X hX
    exact hnc X (fun p hp => hUT (hX hp))
  by_contra! hlarge
  have lo := lower T.card s k U A hncU (fun L hL => (hA L hL).1)
    (Finset.card_le_card hUT) hlarge hmin
  exact (Nat.not_lt_of_ge lo) (bound T B hN hnc hBT hsize hgen hD U hU A hA)

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1
