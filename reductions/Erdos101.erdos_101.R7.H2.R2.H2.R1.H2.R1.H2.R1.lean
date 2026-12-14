import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1

/-! Reduction from dense ordered secants to triangles supported on four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

/-- Choose one triangle on each counted secant. Distinct secants give
edge-disjoint triangles, so triangle removal forces cubically many triangles
in their union. Only quadratically many can lie on a single rich line when
summed over all rich lines, since each contains at most four points. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (W : Finset ℝ²) (X : Finset ℝ) (f : ℝ → ℝ),
      M ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      (∀ x ∈ X, !₂[x, f x] ∈ W) →
      ∀ a b c : ℝ, a < b → b < c →
      ε * (W.card : ℝ) ^ 2 ≤ (((X ×ˢ X).filter (fun ab => ab.1 < a ∧ c ≤ ab.2 ∧
        ∃ y ∈ X, a ≤ y ∧ y < b ∧ ∃ z ∈ X, b ≤ z ∧ z < c ∧
          ∀ t ∈ ({y, z} : Finset ℝ), (ab.2 - ab.1) * (f t - f ab.1) =
            (f ab.2 - f ab.1) * (t - ab.1))).card : ℝ) →
      ∃ T : Finset (Fin 3 → ℝ²), η * (W.card : ℝ) ^ 3 ≤ T.card ∧
        ∀ v ∈ T, (∀ i, v i ∈ W) ∧ ¬ Collinear ℝ (Set.range v) ∧
          ∀ i j : Fin 3, i ≠ j → ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²),
            v i ∈ L ∧ v j ∈ L

/-- Sparsity of noncollinear triangles with three four-point sides in a
configuration supporting four rich parallel pencils. -/
def H2 : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ N : ℕ,
    ∀ U W : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      δ * (U.card : ℝ) ≤ W.card →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
      (∀ j : Fin 4,
        let π : Fin 4 → ℝ² → ℝ := ![fun p => p 0, fun p => p 1,
          fun p => p 0 + p 1, fun p => p 1 - lam * p 0]
        ∃ C : Finset ℝ, δ * (U.card : ℝ) ≤ C.card ∧
          ∀ c ∈ C, 3 ≤ (U.filter (fun p => π j p = c)).card) →
      (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      ∀ T : Finset (Fin 3 → ℝ²), (∀ v ∈ T, (∀ i, v i ∈ W) ∧ ¬ Collinear ℝ (Set.range v) ∧
          ∀ i j : Fin 3, i ≠ j → ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²),
            v i ∈ L ∧ v j ∈ L) →
        (T.card : ℝ) < ε * (W.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1.H2 := by
  intro htri hsparse δ ε hδ hε
  obtain ⟨η, hη, M, hM⟩ := htri ε hε
  obtain ⟨N, hN⟩ := hsparse δ η hδ hη
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / δ)
  refine ⟨max K N, ?_⟩
  intro U W hU hWU hnc hsize lam hl0 hl1 hproj hdeg X f hg _ _ _ a b c hab hbc
  have hk : (K : ℝ) ≤ U.card := by
    exact_mod_cast (le_max_left K N).trans hU
  have hm : M ≤ W.card := by
    have h := (div_lt_iff₀ hδ).mp hK
    exact_mod_cast (show (M : ℝ) ≤ W.card by
      nlinarith [mul_le_mul_of_nonneg_left hk hδ.le])
  by_contra! hbad
  have hnW : NonCollinearFor 5 (W : Set ℝ²) := by
    intro S hS hc
    exact hnc S (hS.trans (show (W : Set ℝ²) ⊆ U from hWU)) hc
  obtain ⟨T, hmany, hT⟩ := hM W X f hm hnW hg a b c hab hbc hbad
  exact (not_lt_of_ge hmany) (hN U W ((le_max_right K N).trans hU) hWU hnc hsize
    lam hl0 hl1 hproj hdeg T hT)

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H2_R1
