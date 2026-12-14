import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Split the dense marked set problem by the number of marked points on each line. -/
-- Source: reductions/Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R1.lean

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Lines of `G'` carry exactly three marked points. -/
def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      16 ≤ B.card → n < 2 * V.card →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', (V.filter (fun p => p ∈ L)).card = 3) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

/-- Lines of `G'` carry at least four marked points. -/
def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      16 ≤ B.card → n < 2 * V.card →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', 4 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

/-- Filter split with a cardinality bound (avoids lemma-name drift). -/
private lemma split_finset {α : Type*} (S : Finset α) (q : α → Prop) :
    ∃ S₁ S₂ : Finset α, S₁ ⊆ S ∧ S₂ ⊆ S ∧ (∀ a ∈ S₁, q a) ∧
      (∀ a ∈ S₂, ¬ q a) ∧ S.card ≤ S₁.card + S₂.card := by
  classical
  refine ⟨S.filter q, S.filter (fun a => ¬ q a), Finset.filter_subset _ _,
    Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2,
    fun a ha => (Finset.mem_filter.1 ha).2, ?_⟩
  have hsub : S ⊆ S.filter q ∪ S.filter (fun a => ¬ q a) := by
    intro a ha
    by_cases h : q a
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  delta OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2
  intro s C hs hC
  obtain ⟨d₁, c₁, hc₁, N₁, hN₁⟩ := h1 (2 * s) C (by omega) hC
  obtain ⟨d₂, c₂, hc₂, N₂, hN₂⟩ := h2 (2 * s) C (by omega) hC
  refine ⟨max d₁ d₂, min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, ?_⟩
  intro n hn T V B hT hBV hVT hNC hBC hB16 hV W χ G' hG' hW h3 lines
  obtain ⟨G3, G4, hG3, hG4, hq3, hq4, hcard⟩ :=
    split_finset G' (fun L => (V.filter (fun p => p ∈ L)).card = 3)
  rcases le_total G4.card G3.card with h | h
  · -- Case A: at least half of G' has exactly three marked points
    have key : n ^ 2 ≤ 2 * s * G3.card := by
      have e1 := Nat.mul_le_mul_left s hcard
      have e2 := Nat.mul_le_mul_left s h
      linarith only [e1, e2, hG']
    obtain ⟨P, hP0, hPd, hPc⟩ :=
      hN₁ n (le_trans (le_max_left _ _) hn) T V B hT hBV hVT hNC hBC hB16 hV
        W χ G3 key hW (fun L hL => hq3 L hL) (fun L hL => lines L (hG3 hL))
    refine ⟨P, hP0, hPd.trans (le_max_left _ _), ?_⟩
    calc
      (min c₁ c₂) * (n : ℝ) ≤ c₁ * n :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ _ := hPc
  · -- Case B: at least half of G' has ≥ 4 marked points
    have key : n ^ 2 ≤ 2 * s * G4.card := by
      have e1 := Nat.mul_le_mul_left s hcard
      have e2 := Nat.mul_le_mul_left s h
      linarith only [e1, e2, hG']
    have h4 : ∀ L ∈ G4, 4 ≤ (V.filter (fun p => p ∈ L)).card := by
      intro L hL
      have a : 3 ≤ (V.filter (fun p => p ∈ L)).card := h3 L (hG4 hL)
      have b : ¬ (V.filter (fun p => p ∈ L)).card = 3 := hq4 L hL
      omega
    obtain ⟨P, hP0, hPd, hPc⟩ :=
      hN₂ n (le_trans (le_max_right _ _) hn) T V B hT hBV hVT hNC hBC hB16 hV
        W χ G4 key hW h4 (fun L hL => lines L (hG4 hL))
    refine ⟨P, hP0, hPd.trans (le_max_right _ _), ?_⟩
    calc
      (min c₁ c₂) * (n : ℝ) ≤ c₂ * n :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ _ := hPc

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
