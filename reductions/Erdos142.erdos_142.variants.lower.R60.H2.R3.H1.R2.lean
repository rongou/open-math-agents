import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3

/-! Reciprocal tails and logarithmic moments of progression-free sets. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2

open Real

/-- Power decay of the unweighted reciprocal mass above a logarithmic cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ A : Finset ℕ,
      (A : Set ℕ).IsAPOfLengthFree k → ∀ t : ℝ, 1 ≤ t →
        ∑ n ∈ A.filter (fun n : ℕ => t ≤ log (n : ℝ)), (n : ℝ)⁻¹ ≤ B / t ^ d

/-- A power tail on log n controls its moment of half the tail exponent,
by summing over the shells between successive powers of two. -/
def H2 : Prop :=
  ∀ d B : ℝ, 0 < d → 0 < B → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    (∀ t : ℝ, 1 ≤ t →
      ∑ n ∈ A.filter (fun n : ℕ => t ≤ log (n : ℝ)), (n : ℝ)⁻¹ ≤ B / t ^ d) →
    ∑ n ∈ A, log (n : ℝ) ^ (d / 2) / n ≤ C

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3.H1 := by
  intro htail hmoment k hk hres
  obtain ⟨d, B, hd, hB, h⟩ := htail k hk hres
  obtain ⟨C, hC, bound⟩ := hmoment d B hd hB
  exact ⟨d / 2, C, by positivity, hC, fun A hA => bound A (h A hA)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2
