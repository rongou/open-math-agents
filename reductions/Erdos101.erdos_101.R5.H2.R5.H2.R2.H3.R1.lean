import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Supersaturation of ordered bipartite four-cycles, with distinct vertices
in each part. Two applications of the common-neighbor count suffice. -/
def H1 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (V : Finset ℝ²) (X : Fin 4 → Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
      N ≤ V.card → (∀ i, X i ⊆ V) → E ⊆ (X 0) ×ˢ (X 3) →
      κ * (V.card : ℝ) ^ 2 ≤ E.card →
      δ * (V.card : ℝ) ^ 4 ≤ (((((X 0) ×ˢ (X 0)) ×ˢ ((X 3) ×ˢ (X 3))).filter (fun z =>
        z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
        (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧
        (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)).card : ℝ)

/-- Count ordered endpoint quadrilaterals whose four cross-segments all
pass through both interior blocks in order, with the given focal packing. -/
def H2 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ (V : Finset ℝ²) (X : Fin 4 → Finset ℝ²)
    (k : Fin 4) (t : ℝ) (u v w : ℝ²), N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) → u ∈ V → v ∈ V → w ∈ V →
    ¬ Collinear ℝ ({u, v, w} : Set ℝ²) →
    (∀ i, X i ⊆ V) →
    (∀ i j, i < j → ∀ p ∈ X i, ∀ r ∈ X j, p 0 + t * p 1 < r 0 + t * r 1) →
    ∀ e : (↥(X k) × Option (Fin 3 × Bool)) ↪ ℝ²,
      (∀ a, e a ∈ V ∧ e a ∉ ({u, v, w} : Set ℝ²)) →
      (∀ p : X k, e (p, none) = ↑p) →
      (∀ (p : X k) (i : Fin 3) (b : Bool),
        e (p, some (i, b)) ∈ line[ℝ, ![u, v, w] i, (p : ℝ²)]) →
      let E := ((X 0) ×ˢ (X 3)).filter (fun z : ℝ² × ℝ² => ∃ a b : ℝ,
        0 < a ∧ a < b ∧ b < 1 ∧ AffineMap.lineMap z.1 z.2 a ∈ X 1 ∧
          AffineMap.lineMap z.1 z.2 b ∈ X 2)
      (((((X 0) ×ˢ (X 0)) ×ˢ ((X 3) ×ˢ (X 3))).filter (fun z =>
        z.1.1 ≠ z.1.2 ∧ z.2.1 ≠ z.2.2 ∧
        (z.1.1, z.2.1) ∈ E ∧ (z.1.1, z.2.2) ∈ E ∧
        (z.1.2, z.2.1) ∈ E ∧ (z.1.2, z.2.2) ∈ E)).card : ℝ) < κ * (V.card : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2.H3 := by
  intro many few κ hκ
  obtain ⟨δ, hδ, M, lower⟩ := many κ hκ
  obtain ⟨N, upper⟩ := few δ hδ
  refine ⟨max M N, ?_⟩
  intro V X k t u v w hsize h5 hu hv hw htri hXV hord e he hp hr
  by_contra! hdense
  exact (upper V X k t u v w ((le_max_right _ _).trans hsize) h5 hu hv hw htri
    hXV hord e he hp hr).not_ge (lower V X _ ((le_max_left _ _).trans hsize)
      hXV (Finset.filter_subset _ _) hdense)

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2_H3_R1
