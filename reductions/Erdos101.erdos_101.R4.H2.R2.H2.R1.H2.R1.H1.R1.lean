import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Pointwise

/-- A dense family of mixed triple lines yields a common cubic through
arbitrarily many sample points of each of the first two curves. -/
def H1 : Prop :=
  ∀ d k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
            eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
            eval (fun i => z i) H = 0 ∧ line[ℝ,x,y] = L ∧ z ∈ L) →
          ε * (n : ℝ)^2 < (A.card : ℝ) →
            ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 3 ∧
              ∀ P ∈ [F, G], ∃ T : Finset ℝ², T ⊆ S ∧ k < T.card ∧
                ∀ p ∈ T, eval (fun i => p i) P = 0 ∧ eval (fun i => p i) Q = 0

/-- Affine Bézout bound for an irreducible plane polynomial and a nonmultiple. -/
def H2 : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) ℝ, Irreducible P → ¬ P ∣ Q →
    ∀ T : Finset ℝ²,
      (∀ p ∈ T, eval (fun i => p i) P = 0 ∧ eval (fun i => p i) Q = 0) →
      T.card ≤ P.totalDegree * Q.totalDegree

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1.H1 := by
  intro hinc hbez d ε hε
  obtain ⟨N, hN⟩ := hinc d (d * 3) ε hε
  refine ⟨N, ?_⟩
  intro n hn S hS F G H hF hG hH hFG dF dG dH A hA hdense
  obtain ⟨Q, hQ, dQ, hmany⟩ := hN n hn S hS F G H hF hG hH dF dG dH A hA hdense
  have factor (P) (hP : Irreducible P) (hm : P ∈ [F, G]) (hd : P.totalDegree ≤ d) :
      P ∣ Q := by
    by_contra h
    obtain ⟨T, _, hsize, hzero⟩ := hmany P hm
    exact (not_le_of_gt hsize) ((hbez P Q hP h T hzero).trans (Nat.mul_le_mul hd dQ))
  have hrel := hF.isRelPrime_iff_not_dvd.mpr (fun h => hFG (hF.associated_of_dvd hG h))
  have hdvd := hrel.mul_dvd (factor F hF (by simp) dF) (factor G hG (by simp) dG)
  exact (totalDegree_le_of_dvd_of_isDomain hdvd hQ).trans dQ

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1
