import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ P0 P1 P2 P3 Q : Finset ℝ²,
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q : ℝ², (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      12 * Q.card ≤ U.card * (U.card - 1) →
      ρ * (U.card : ℝ) ≤ P0.card → ρ * (U.card : ℝ) ≤ P1.card →
      ρ * (U.card : ℝ) ≤ P2.card → ρ * (U.card : ℝ) ≤ P3.card →
      (∀ q ∈ Q,
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∃ Q' : Finset ℝ², Q' ⊆ Q ∧ δ * (U.card : ℝ) ^ 2 ≤ Q'.card ∧
          ∀ q ∈ Q', ∀ p ∈ P0 ∪ P1 ∪ P2, p 0 * q 0 + p 1 * q 1 = 1 →
            MvPolynomial.eval (fun i => p i) F = 0

def H2 : Prop :=
  ∀ (D : ℕ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (A B C Q : Finset ℝ²) (n : ℕ) (G : MvPolynomial (Fin 2) ℝ),
      N ≤ n → (A ∪ B ∪ C).card ≤ n →
      Disjoint A B → Disjoint A C → Disjoint B C →
      (∀ q ∈ Q,
        (A.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (B.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (C.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      η * (n : ℝ) ^ 2 ≤ Q.card → G ≠ 0 → G.totalDegree ≤ D →
      (∀ q ∈ Q, ∀ p ∈ A ∪ B ∪ C, p 0 * q 0 + p 1 * q 1 = 1 →
        MvPolynomial.eval (fun i => p i) G = 0) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        ∃ S : Finset ℝ², S ⊆ Q ∧ δ * (n : ℝ) ^ 2 ≤ S.card ∧
          ∀ q ∈ S, ∀ p ∈ A ∪ B ∪ C, p 0 * q 0 + p 1 * q 1 = 1 →
            MvPolynomial.eval (fun i => p i) F = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R1.H1 := by
  intro hcurve hcubic ρ hρ
  obtain ⟨D, η, hη, N, hN⟩ := hcurve ρ hρ
  obtain ⟨δ, hδ, M, hM⟩ := hcubic D η hη
  refine ⟨δ, hδ, max N M, ?_⟩
  intro A B C E Q U hn ab ac ae bc be ce hfour hpack ha hb hc he hr hd hq
  obtain ⟨G, hG, hD, T, ht, hsize, hinc⟩ :=
    hN A B C E Q ((le_max_left _ _).trans hn) ab ac ae bc be ce hfour hpack
      ha hb hc he hr hd hq
  obtain ⟨F, hF, hdeg, S, hs, hbig, hall⟩ :=
    hM A B C T U.card G ((le_max_right _ _).trans hn)
      (Finset.card_le_card (Finset.subset_union_left)) ab ac bc
      (fun q h => ⟨(hr q (ht h)).1, (hr q (ht h)).2.1, (hr q (ht h)).2.2.1⟩)
      hsize hG hD hinc
  exact ⟨F, hF, hdeg, S, hs.trans ht, hbig, hall⟩

end OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R1_H1_R1
