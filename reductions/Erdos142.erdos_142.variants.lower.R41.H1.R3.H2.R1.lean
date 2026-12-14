import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1

open Real
open scoped Pointwise

/-- A logarithmic specialization of polynomial Balog-Szemeredi-Gowers extraction. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    C * (A.card : ℝ) ^ 3 < (Finset.addEnergy A A : ℝ) * log (A.card : ℝ) ^ 3 →
    ∃ B ⊆ A, M ≤ B.card ∧
      ((B + B).card : ℝ) ≤ (B.card : ℝ) * log (B.card : ℝ) ^ 40

/-- Large integer sets with polylogarithmic doubling contain a ten-term progression. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ B : Finset ℕ, M ≤ B.card →
    ((B + B).card : ℝ) ≤ (B.card : ℝ) * log (B.card : ℝ) ^ 40 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 10, a + i * d ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3.H2 := by
  rintro extract ⟨M, progress⟩
  obtain ⟨C, hC, hExtract⟩ := extract M
  refine ⟨C, hC, fun A hFree => le_of_not_gt ?_⟩
  intro h
  obtain ⟨B, hBA, hSize, hSum⟩ := hExtract A h
  obtain ⟨a, d, hd, hi⟩ := progress B hSize hSum
  exact hFree ⟨a, d, hd, fun i hlt => hBA (hi i hlt)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1
