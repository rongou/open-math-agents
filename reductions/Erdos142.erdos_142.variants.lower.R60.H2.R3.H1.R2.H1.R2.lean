import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2

open Real

/-- Count progression-free elements in each dyadic interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
        ((A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
          C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d)

/-- Summing the dyadic count bounds with reciprocal weights loses one power. -/
def H2 : Prop :=
  ∀ d C : ℝ, 0 < d → 0 < C → ∃ B : ℝ, 0 < B ∧ ∀ A : Finset ℕ,
    (∀ j : ℕ,
      ((A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
        C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d)) →
    ∀ t : ℝ, 1 ≤ t →
      ∑ n ∈ A.filter (fun n : ℕ => t ≤ log (n : ℝ)), (n : ℝ)⁻¹ ≤ B / t ^ d

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2.H1 := by
  intro counts sumBounds k hk hmod
  obtain ⟨d, C, hd, hC, bound⟩ := counts k hk hmod
  obtain ⟨B, hB, tail⟩ := sumBounds d C hd hC
  exact ⟨d, B, hd, hB, fun A hA => tail A (bound A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2
