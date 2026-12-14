import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-! Separate high line density by counting ordered pairs of points. -/
-- Source: reductions/Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H2.R1.lean

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- The polynomial conclusion for `η < 1/12`. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', 4 ≤ (W.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ A', (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Lines with at least four points of `W` give disjoint ordered pairs. -/
def H2 : Prop :=
  ∀ (W : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A', ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q]) →
    (∀ L ∈ A', 4 ≤ (W.filter (fun p => p ∈ L)).card) →
    12 * A'.card ≤ W.card * (W.card - 1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 C hC η hη _hη6
  by_cases hsmall : η < 1 / 12
  · exact h1 C hC η hη hsmall
  · have hlarge : (1 : ℝ) / 12 ≤ η := le_of_not_gt hsmall
    refine ⟨0, 1, one_pos, 1, ?_⟩
    intro W B hN _ _ _ _ A' hA hA4 hA'
    exfalso
    have hlines : ∀ L ∈ A', ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q] := by
      intro L hL
      obtain ⟨-, -, p₁, -, p₂, -, p₃, -, h12, -, -, hL', -⟩ := hA' L hL
      exact ⟨p₁, p₂, h12, hL'⟩
    have hcnt := h2 W A' hlines hA4
    have hW1 : 1 ≤ W.card := hN
    have hsub : ((W.card - 1 : ℕ) : ℝ) = (W.card : ℝ) - 1 := by
      rw [Nat.cast_sub hW1, Nat.cast_one]
    have h' : (12 : ℝ) * (A'.card : ℝ) ≤ (W.card : ℝ) * ((W.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcnt
    rw [hsub] at h'
    have hW1R : (1 : ℝ) ≤ W.card := by exact_mod_cast hW1
    have hη' : (1 / 12 : ℝ) * (W.card : ℝ) ^ 2 ≤ η * (W.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    nlinarith only [hη', hW1R, h', hA]

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1_H2_R1
