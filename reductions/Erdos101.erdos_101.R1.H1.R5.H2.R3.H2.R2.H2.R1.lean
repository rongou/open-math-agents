import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Iterated polynomial ham-sandwich bisection. In the absence of a heavy
zero set, the points on each bisector contribute only a small imbalance. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (X : Finset ℝ²),
    γ * n ≤ X.card →
    (∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 → f.totalDegree ≤ 10 * 2 ^ k →
      ((X.filter (fun p => eval (fun j => p j) f = 0)).card : ℝ) < c * n) →
    ∃ P : Fin (2 * k) → MvPolynomial (Fin 2) ℝ,
      (∀ i, (P i).totalDegree ≤ 10 * 2 ^ k) ∧
      ∀ b : Fin (2 * k) → Bool,
        ((X.filter (fun p => ∀ i, decide (0 < eval (fun j => p j) (P i)) = b i)).card : ℝ)
          ≤ 2 * X.card / 4 ^ k

/-- Inverse incidence core in sign-cell form. A dense secant pair obstructs
a balanced partition of its first side at some fixed scale. -/
def H2 : Prop :=
  ∀ δ γ : ℝ, 0 < δ → 0 < γ → ∃ k N : ℕ,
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
    ∀ P : Fin (2 * k) → MvPolynomial (Fin 2) ℝ,
      (∀ i, (P i).totalDegree ≤ 10 * 2 ^ k) →
      ∃ b : Fin (2 * k) → Bool,
        2 * (X.card : ℝ) / 4 ^ k <
          (X.filter (fun p => ∀ i, decide (0 < eval (fun j => p j) (P i)) = b i)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2.H2 := by
  classical
  intro partition obstruction δ γ hδ hγ
  obtain ⟨k, N, blocked⟩ := obstruction δ γ hδ hγ
  obtain ⟨c, hc, split⟩ := partition k γ hγ
  refine ⟨10 * 2 ^ k, c, hc, N, ?_⟩
  intro S A B C D hn ha hb hC hd hnc hx hnd hs X hX Y hY hsizeX hsizeY hreg
  by_contra! hthin
  obtain ⟨P, hdeg, hbal⟩ := split S.card X hsizeX hthin
  obtain ⟨b, hbig⟩ := blocked S A B C D hn ha hb hC hd hnc hx hnd hs X hX Y hY
    hsizeX hsizeY hreg P hdeg
  exact (not_lt_of_ge (hbal b)) hbig

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H2_R2_H2_R1
