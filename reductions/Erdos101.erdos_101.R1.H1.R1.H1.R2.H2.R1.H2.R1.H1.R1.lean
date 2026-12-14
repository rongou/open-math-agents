import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-! Count ordered pairs of marked points to sharpen the sparse regime. -/
-- Source: reductions/Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R1.lean

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Pair count: ≥3 marked points on each genuine line of G'. -/
def H1 : Prop :=
  ∀ (T V : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
    6 * G'.card ≤ V.card * (V.card - 1)

/-- Polynomial conclusion for s ≥ 25. -/
def H2 : Prop :=
  ∀ s C : ℕ, 25 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      9 * n ≤ s * V.card → 16 ≤ B.card → 2 * V.card ≤ n →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

private theorem arith (s n v g : ℕ) (hs : s ≤ 24) (_hn : 1 ≤ n) (hv : 1 ≤ v)
    (h6 : 6 * g ≤ v * (v - 1)) (h2 : 2 * v ≤ n) (hsq : n ^ 2 ≤ s * g) :
    False := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have h6' : 6 * g ≤ (w + 1) * w := by
    have e : w + 1 - 1 = w := by omega
    rw [e] at h6; exact h6
  have h4 : 4 * ((w + 1) * (w + 1)) ≤ n ^ 2 := by
    have hm := Nat.mul_le_mul h2 h2
    calc 4 * ((w + 1) * (w + 1)) = (2 * (w + 1)) * (2 * (w + 1)) := by ring
      _ ≤ n * n := hm
      _ = n ^ 2 := by ring
  have hsg : s * g ≤ 24 * g := Nat.mul_le_mul_right g hs
  linarith only [h6', h4, hsq, hsg, Nat.zero_le w]

theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro hPair hRes s C hs hC
  by_cases h25 : 25 ≤ s
  · exact hRes s C h25 hC
  · refine ⟨0, 1, one_pos, 1, ?_⟩
    intro n hn T V B hT hBV hVT hNC hB hpen hB16 hsparse W χ G' hsq hW hmark hG
    exfalso
    have hpair := hPair T V G' (fun L hL => (hG L hL).1) hmark
    have hv : 1 ≤ V.card := by
      by_contra hzero
      have hv0 : V.card = 0 := by omega
      rw [hv0, Nat.mul_zero] at hpen
      omega
    exact arith s n V.card G'.card (by omega) hn hv hpair hsparse hsq

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
