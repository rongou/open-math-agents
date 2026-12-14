import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1

open Real

/-- A fifth-power saving in the dyadic scale for progression-free sets. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ D : ℝ, 0 ≤ D ∧ ∀ A : Finset ℕ,
    (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
    ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
      D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 5

/-- On a dyadic block the weight is bounded by the cube of the upper
logarithm divided by the lower endpoint. Summing leaves an inverse square. -/
def H2 : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∀ A : Finset ℕ,
    (∀ j : ℕ, ((A ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
      D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 5) →
    ∑ n ∈ A, log (n : ℝ) ^ 3 / n ≤
      D * log 2 ^ 3 * (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2.H1 := by
  intro hcount hsum k hk hmod
  obtain ⟨D, hD, hblocks⟩ := hcount k hk hmod
  refine ⟨_, fun A hA ↦ hsum D hD A (hblocks A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R1_H1_R2_H1_R1
