import OMAReductions.R_arxiv_2404_04085_R1

-- Reduction arxiv-2404.04085.R1.H1.R1 of step arxiv-2404.04085.R1.H1
-- Credit: @fsoad

namespace OMA.R_arxiv_2404_04085_R1_H1_R1

open OMA.S_arxiv_2404_04085

/-- The constant term of the depth-one level-two magnetic candidate vanishes. -/
def H1 : Prop := PowerSeries.coeff 0 candidateFour = 0

/-- The coefficients of the depth-one candidate admit a common positive denominator
    making D * coefficient(n) an integer multiple of n for every n > 0. -/
def H2 : Prop := ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
    ∃ a : ℤ, (D : ℚ) * PowerSeries.coeff n candidateFour = (a : ℚ) * (n : ℚ) ^ (1 : ℕ)

theorem main : H1 → H2 → OMA.R_arxiv_2404_04085_R1.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2404_04085_R1_H1_R1
