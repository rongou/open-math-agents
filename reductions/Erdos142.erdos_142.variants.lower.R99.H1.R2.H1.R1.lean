import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1

open Real Erdos142

/-- A fourth-power logarithmic saving in the count of progression-free
points in a dyadic shell. This follows from the quasipolynomial bound
at the upper endpoint of the shell. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 7 ≤ 3 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (B : Finset ℕ), (B : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
        D * 2 ^ j / ((j : ℝ) + 1) ^ 4

/-- Dyadic summation for arbitrary finite sets. On shell j the weight
is at most the square of (j+1) times log(2), squared on the log factor
as well, divided by the lower endpoint. The residual series is a p-series. -/
def H2 : Prop :=
  ∃ K : ℝ, ∀ (D : ℝ), 0 ≤ D → ∀ B : Finset ℕ,
    (∀ j : ℕ,
      ((B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
        D * 2 ^ j / ((j : ℝ) + 1) ^ 4) →
    (∑ n ∈ B, (log (n : ℝ)) ^ 2 / n) ≤ K * D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2.H1 := by
  intro hcount hsum k hk hm
  obtain ⟨D, hD, hdensity⟩ := hcount k hk hm
  obtain ⟨K, hK⟩ := hsum
  exact ⟨K * D, fun B hf => hK D hD B (hdensity B hf)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R1
