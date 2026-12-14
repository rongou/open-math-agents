import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1

open Real

/-- A fifth-power saving in the number of points in each dyadic interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ D : ℝ, 0 ≤ D ∧ ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        D * (2 : ℝ) ^ j / (j + 1 : ℝ) ^ 5

/-- For arbitrary finite sets the dyadic count estimate controls the weighted sum.
The shell contributions are bounded by a constant times the inverse squares. -/
def H2 : Prop :=
  ∃ B : ℝ, ∀ D : ℝ, 0 ≤ D → ∀ A : Finset ℕ,
    (∀ j : ℕ, ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
      D * (2 : ℝ) ^ j / (j + 1 : ℝ) ^ 5) →
    ∑ a ∈ A, (log (a : ℝ)) ^ 3 / (a : ℝ) ≤ B * D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3.H1 := by
  intro hcount hsum k hk
  obtain ⟨D, hD, hbound⟩ := hcount k hk
  obtain ⟨B, hB⟩ := hsum
  exact ⟨B * D, fun A hA => hB D hD A (hbound A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1
