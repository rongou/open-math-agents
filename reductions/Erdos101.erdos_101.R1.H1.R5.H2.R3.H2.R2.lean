import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3

/-! Extraction of a lower-regular pair for the inverse secant problem. -/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Dense pairs contain a linear-sized lower-regular pair, by bipartite regularity. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ (n : ℕ) (A B : Finset ℝ²) (E : ℝ² × ℝ² → Prop), N ≤ n →
    A.card ≤ n → B.card ≤ n →
    δ * n ^ 2 ≤ ((A ×ˢ B).filter E).card →
    ∃ X ⊆ A, ∃ Y ⊆ B, γ * n ≤ X.card ∧ γ * n ≤ Y.card ∧
      ∀ U ⊆ X, ∀ V ⊆ Y,
        (X.card : ℝ) / 2 ≤ U.card → (Y.card : ℝ) / 2 ≤ V.card →
        δ / 2 * U.card * V.card ≤ ((U ×ˢ V).filter E).card

/-- Algebraic capture on the first side of a lower-regular secant pair. -/
def H2 : Prop :=
  ∀ δ γ : ℝ, 0 < δ → 0 < γ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S A B C D : Finset ℝ², N ≤ S.card → A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    [A, B, C, D].Nodup →
    (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) →
    ∀ X ⊆ A, ∀ Y ⊆ B, γ * S.card ≤ X.card → γ * S.card ≤ Y.card →
    (∀ U ⊆ X, ∀ V ⊆ Y,
      (X.card : ℝ) / 2 ≤ U.card → (Y.card : ℝ) / 2 ≤ V.card →
      δ * U.card * V.card ≤ ((U ×ˢ V).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))).card) →
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ d ∧
      c * S.card ≤ (X.filter (fun p => eval (fun i => p i) f = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H2 := by
  intro regular capture δ hδ
  obtain ⟨γ, hγ, n, extract⟩ := regular δ hδ
  obtain ⟨d, c, hc, m, curve⟩ := capture (δ / 2) γ (by positivity) hγ
  refine ⟨d, c, hc, max n m, ?_⟩
  intro S A B C D hN ha hb hC hd hnc hx hdistinct hsep hcount
  obtain ⟨X, hX, Y, hY, hsizeX, hsizeY, hreg⟩ := extract S.card A B
    (fun ab => ∃ u ∈ C, ∃ v ∈ D, Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))
    ((le_max_left _ _).trans hN) (Finset.card_le_card ha) (Finset.card_le_card hb) (by
      convert hcount using 1 <;> congr 1 <;> congr 1 <;> ext ab <;> simp)
  obtain ⟨f, hf, hdeg, hmass⟩ := curve S A B C D ((le_max_right _ _).trans hN)
    ha hb hC hd hnc hx hdistinct hsep X hX Y hY hsizeX hsizeY (by
      intro U hU V hV hu hv
      convert hreg U hU V hV hu hv using 1 <;> congr 1 <;> congr 1 <;> ext ab <;> simp)
  refine ⟨f, hf, hdeg, hmass.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hX)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2
