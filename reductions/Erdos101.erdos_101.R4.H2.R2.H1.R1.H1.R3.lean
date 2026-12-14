import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 W : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V → W ⊆ V1 →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      (0 : ℝ²) ∈ V0 → EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ V0 →
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V0 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      (η ^ 4 / 2) * (V.card : ℝ) ≤ W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W, p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 1 ∧
          line[ℝ, (0 : ℝ²), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ), p] ∈ A ∧
          line[ℝ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ), p] ∈ A) →
        c * (V.card : ℝ) ^ ((d + 1) ^ 2) ≤ ((Fintype.piFinset (fun _ : Fin ((d + 1) ^ 2) => V1)).filter
          (fun t => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ i, eval (fun j => t i j) F = 0)).card

def H2 : Prop :=
  ∀ (d : ℕ) (c : ℝ), 0 < c → ∃ b : ℝ, 0 < b ∧
    ∀ (n : ℕ) (T : Finset ℝ²), T.card ≤ n →
      c * (n : ℝ) ^ ((d + 1) ^ 2) ≤ ((Fintype.piFinset (fun _ : Fin ((d + 1) ^ 2) => T)).filter
          (fun t => ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            ∀ i, eval (fun j => t i j) F = 0)).card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        b * (n : ℝ) ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1.H1 := by
  intro hgeom hrank η hη
  obtain ⟨d, c, hc, N, h⟩ := hgeom η hη
  obtain ⟨b, hb, extract⟩ := hrank d c hc
  refine ⟨d, b, hb, N, ?_⟩
  intro V V0 V1 V2 V3 W hn hnc h0 h1 h2 h3 hW
    h01 h02 h03 h12 h13 h23 he0 he1 he2 hs0 hs1 hs2 hs3 hsW A hA hlines hdeg hfocal
  apply extract V.card V1 (Finset.card_le_card h1)
  exact h V V0 V1 V2 V3 W hn hnc h0 h1 h2 h3 hW
    h01 h02 h03 h12 h13 h23 he0 he1 he2 hs0 hs1 hs2 hs3 hsW A hA hlines hdeg hfocal

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H1_R3
