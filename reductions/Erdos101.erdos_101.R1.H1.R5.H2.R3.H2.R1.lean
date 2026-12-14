import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Dense four-point secants force singular square evaluation matrices
with positive density at some bounded bidegree. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S A B C D : Finset ℝ², N ≤ S.card → A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    [A, B, C, D].Nodup →
    (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) →
    δ * S.card ^ 2 ≤ ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        Collinear ℝ ({ab.1, ab.2, u, v} : Set ℝ²))).card →
    c * (S.card : ℝ) ^ ((d + 1) ^ 2) ≤
      ((Finset.univ : Finset ((Fin (d + 1) × Fin (d + 1)) → A)).filter (fun t =>
        ¬ LinearIndependent ℝ (fun j (k : (Fin (d + 1) × Fin (d + 1))) =>
          ((t j : ℝ²) 0) ^ k.1.val * ((t j : ℝ²) 1) ^ k.2.val))).card

/-- Expose the rows of the evaluation matrix in order. At the first
failure of independence the next row lies in a proper hyperplane,
whose pullback is a curve of total degree at most twice the bidegree. -/
def H2 : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ c : ℝ, 0 < c ∧
    ∀ S A : Finset ℝ², A ⊆ S →
    η * (S.card : ℝ) ^ ((d + 1) ^ 2) ≤
      ((Finset.univ : Finset ((Fin (d + 1) × Fin (d + 1)) → A)).filter (fun t =>
        ¬ LinearIndependent ℝ (fun j (k : (Fin (d + 1) × Fin (d + 1))) =>
          ((t j : ℝ²) 0) ^ k.1.val * ((t j : ℝ²) 1) ^ k.2.val))).card →
    ∃ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 2 * d ∧
      c * S.card ≤ (A.filter (fun p => eval (fun i => p i) f = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H2 := by
  intro incidence concentrate δ hδ
  obtain ⟨d, η, hη, N, h⟩ := incidence δ hδ
  obtain ⟨c, hc, bound⟩ := concentrate d η hη
  refine ⟨2 * d, c, hc, N, ?_⟩
  intro S A B C D hn ha hb hC hd hnc hx hdistinct hsep hedges
  exact bound S A ha (h S A B C D hn ha hb hC hd hnc hx hdistinct hsep hedges)

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R1
