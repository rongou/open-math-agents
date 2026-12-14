import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Select one irreducible factor by counting secants and then exterior points. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
    ∀ V T : Finset ℝ², 0 < V.card → NonCollinearFor 5 (V : Set ℝ²) →
    T ⊆ V → a * (V.card : ℝ) ≤ T.card →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F ≠ 0) →
    (∀ p ∈ T, ∃ C : Finset (AffineSubspace ℝ ℝ²), a * (V.card : ℝ) ≤ C.card ∧
      ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ q ∈ V, q ∈ L ∧ eval (fun i => q i) F = 0) →
    ∃ P : MvPolynomial (Fin 2) ℝ, Irreducible P ∧ P ∣ F ∧ P.totalDegree ≤ d ∧
      ∃ U ⊆ T, b * (V.card : ℝ) ≤ U.card ∧
      (∀ p ∈ U, ∃ C : Finset (AffineSubspace ℝ ℝ²), b * (V.card : ℝ) ≤ C.card ∧
      ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ q ∈ V, q ∈ L ∧ eval (fun i => q i) P = 0)

/-- Curve capture for secants meeting a single irreducible seed. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ a : ℝ, 0 < a → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V T : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    T ⊆ V → a * (V.card : ℝ) ≤ T.card →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → F.totalDegree ≤ d →
    (∀ p ∈ T, eval (fun i => p i) F ≠ 0) →
    (∀ p ∈ T, ∃ C : Finset (AffineSubspace ℝ ℝ²), a * (V.card : ℝ) ≤ C.card ∧
      ∀ L ∈ C, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ q ∈ V, q ∈ L ∧ eval (fun i => q i) F = 0) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      c * (V.card : ℝ) ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2.H2 := by
  intro selectFactor capture d a ha
  obtain ⟨b, hb, select⟩ := selectFactor d a ha
  obtain ⟨e, c, hc, N, cap⟩ := capture d b hb
  refine ⟨e, c, hc, max 1 N, ?_⟩
  intro V T hN hnc hTV hT F hF hd haway hsec
  obtain ⟨P, hirr, hdiv, hdeg, U, hUT, hU, hlines⟩ :=
    select V T (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hN))
      hnc hTV hT F hF hd haway hsec
  obtain ⟨Q, rfl⟩ := hdiv
  obtain ⟨G, hG, he, hmass⟩ := cap V U ((le_max_right ..).trans hN) hnc
    (hUT.trans hTV) hU P hirr hdeg (by
      intro p hp hz
      exact haway p (hUT hp) (by simp [hz])) hlines
  refine ⟨G, hG, he, hmass.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hUT)

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R2_H2_R1
