import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1

-- Reduction Erdos935.erdos_935.parts.iii.R1.H2.R1 of step Erdos935.erdos_935.parts.iii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator & Product-Unfolded Reduction of Erdős Problem 935 part (iii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos935_erdos_935_parts_iii_R1.H2` completely out of `Tendsto`, `nhds 0`, `ℝ`,
division, and `Finset.Icc`: unfolds `∏ m ∈ Finset.Icc n (n + 2), m = n * (n + 1) * (n + 2)` and
clears denominators into the pure-`ℕ` inequality
`k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3` for every `k ≥ 1` and all sufficiently large `n`.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3) →
  (
    Tendsto
      (fun n : ℕ => ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 2), m) : ℕ) : ℝ) / (n : ℝ) ^ 3)
      atTop (nhds 0)
  )

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    k * Erdos367.B 2 (n * (n + 1) * (n + 2)) ≤ n ^ 3

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1
