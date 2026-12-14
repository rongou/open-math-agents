import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2

/-- An inverse-square saving in the dyadic scale index for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : Finset ℕ),
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2

/-- Summing the shell counts with the reciprocal of the left endpoint gives
a uniform bound, since the sum of the inverse squares is at most two. -/
def H2 : Prop :=
  ∀ (D : ℝ), 0 ≤ D → ∀ A : Finset ℕ,
    (∀ j : ℕ, ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
      (2 : ℝ) ^ j * D / (j + 1 : ℝ) ^ 2) →
    ∑ n ∈ A, (1 : ℝ) / n ≤ 2 * D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1.H1 := by
  intro counts sumBound k hk
  obtain ⟨D, hD, hcounts⟩ := counts k hk
  exact ⟨2 * D, fun A hA ↦ sumBound D hD A (hcounts A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R2
