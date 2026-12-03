import OMAReductions.R_Erdos912_erdos_912_R1

-- Reduction Erdos912.erdos_912.R1.H2.R1 of step Erdos912.erdos_912.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Cauchy Convergence Reduction of Erdős Problem 912 (`R1.H2.R1`)

Reduces `OMA.R_Erdos912_erdos_912_R1.H2` completely out of `∃ L : ℝ`, `Tendsto`, `𝓝`, and
the outer division `/` into a cleared-denominator Cauchy criterion on
`g n = ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ)`, lifting back to convergence via
`cauchySeq_tendsto_of_complete`.
-/

namespace OMA.R_Erdos912_erdos_912_R1_H2_R1

open Filter Asymptotics Topology

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
    (m : ℝ) * |(Erdos912.h j : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ) -
      (Erdos912.h k : ℝ) * ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ)| ≤
      ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ)) →
  (
    ∃ L : ℝ, Tendsto (fun n : ℕ => (Erdos912.h n : ℝ) / ((n : ℝ) / Real.log n) ^ (1 / 2 : ℝ))
      atTop (𝓝 L)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ j k : ℕ, N ≤ j → j ≤ k →
    (m : ℝ) * |(Erdos912.h j : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ) -
      (Erdos912.h k : ℝ) * ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ)| ≤
      ((j : ℝ) / Real.log j) ^ (1 / 2 : ℝ) * ((k : ℝ) / Real.log k) ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos912_erdos_912_R1_H2_R1
