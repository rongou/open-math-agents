import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial

/- Dense triple lines force arbitrarily large finite samples on one cubic. -/
def H1 : Prop :=
  ∀ (d m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
    (∀ P ∈ [F, G, H], Irreducible P ∧ 2 ≤ P.totalDegree ∧ P.totalDegree ≤ d) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ B.card →
    (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
      eval (fun k => x k) F = 0 ∧ eval (fun k => y k) G = 0 ∧ eval (fun k => z k) H = 0) →
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 3 ∧
      ∀ P ∈ [F, G, H], ∃ T : Finset ℝ², m < T.card ∧
        ∀ x ∈ T, eval (fun i => x i) P = 0 ∧ eval (fun i => x i) Q = 0

/- Finite intersection certificate for the unique nonlinear factor of a cubic.
The quadratic term in the threshold also excludes finite real zero loci. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Q : MvPolynomial (Fin 2) ℝ), Q ≠ 0 → Q.totalDegree ≤ 3 →
    ∀ A : List (MvPolynomial (Fin 2) ℝ), A ≠ [] →
    (∀ P ∈ A, Irreducible P ∧ 2 ≤ P.totalDegree ∧ P.totalDegree ≤ d) →
    (∀ P ∈ A, ∃ T : Finset ℝ², d * (d + 3) < T.card ∧
      ∀ x ∈ T, eval (fun i => x i) P = 0 ∧ eval (fun i => x i) Q = 0) →
    ∃ C : MvPolynomial (Fin 2) ℝ, Irreducible C ∧ C.totalDegree ≤ 3 ∧
      ∀ P ∈ A, Set.Infinite {x : ℝ² |
        eval (fun i => x i) P = 0 ∧ eval (fun i => x i) C = 0}

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2.H1 := by
  intro incidence component d δ hδ
  obtain ⟨N, bound⟩ := incidence d (d * (d + 3)) δ hδ
  refine ⟨N, ?_⟩
  intro S hS F G H hP B hB hlines
  obtain ⟨Q, hQ, degree, samples⟩ := bound S hS F G H hP B hB hlines
  exact component d Q hQ degree [F, G, H] (by simp) hP samples

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R2_H1_R1
