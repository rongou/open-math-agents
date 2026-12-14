import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Finite point form of triple-line rigidity. For any prescribed sample size,
a single cubic meets each component in that many sample points. -/
def H1 : Prop :=
  ∀ (d k : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
          eval (fun i => z i) H = 0) →
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
          ∀ Q ∈ [F, G, H], ∃ T : Finset ℝ², T ⊆ S ∧ k ≤ T.card ∧
            ∀ p ∈ T, eval (fun i => p i) Q = 0 ∧ eval (fun i => p i) P = 0

/-- Affine Bézout bound with one irreducible input. -/
def H2 : Prop :=
  ∀ (Q P : MvPolynomial (Fin 2) ℝ) (T : Finset ℝ²),
    Irreducible Q → P ≠ 0 → Q.totalDegree * P.totalDegree < T.card →
    (∀ p ∈ T, eval (fun i => p i) Q = 0 ∧ eval (fun i => p i) P = 0) → Q ∣ P

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2.H2 := by
  intro h₁ h₂ d δ hδ
  obtain ⟨N, hN⟩ := h₁ d (d * 3 + 1) δ hδ
  refine ⟨N, ?_⟩
  intro S hn F G H hF hG hH f₂ g₂ h₂deg fd gd hd B hcount hlines
  obtain ⟨P, hP, hpdeg, samples⟩ :=
    hN S hn F G H hF hG hH f₂ g₂ h₂deg fd gd hd B hcount hlines
  have factor (Q : MvPolynomial (Fin 2) ℝ) (hm : Q ∈ [F, G, H])
      (hi : Irreducible Q) (hq : Q.totalDegree ≤ d) : Q ∣ P := by
    obtain ⟨T, _, ht, hz⟩ := samples Q hm
    exact h₂ Q P T hi hP (lt_of_le_of_lt (Nat.mul_le_mul hq hpdeg) (by omega)) hz
  have hFP := factor F (by simp) hF fd
  have assoc (Q : MvPolynomial (Fin 2) ℝ) (hq : Irreducible Q)
      (q₂ : 2 ≤ Q.totalDegree) (hQP : Q ∣ P) : Associated F Q := by
    by_contra hne
    obtain ⟨U, hu⟩ := hFP
    rw [hu] at hQP
    have hnot : ¬ Q ∣ F := fun h => hne (hq.associated_of_dvd hF h).symm
    obtain ⟨V, hv⟩ := (hq.prime.dvd_mul.mp hQP).resolve_left hnot
    have hprod : F * Q ∣ P := ⟨V, by rw [hu, hv, mul_assoc]⟩
    have hdeg := totalDegree_le_of_dvd_of_isDomain hprod hP
    rw [totalDegree_mul_of_isDomain hF.ne_zero hq.ne_zero] at hdeg
    omega
  exact ⟨assoc G hG g₂ (factor G (by simp) hG gd),
    assoc H hH h₂deg (factor H (by simp) hH hd),
    (totalDegree_le_of_dvd_of_isDomain hFP hP).trans hpdeg⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R1
