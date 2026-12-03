import OMAReductions.R_Erdos950_erdos_950_parts_ii_R1

-- Reduction Erdos950.erdos_950.parts.ii.R1.H2.R1 of step Erdos950.erdos_950.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Prime-Shift Reduction of Erdős Problem 950(ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos950_erdos_950_parts_ii_R1.H2` completely out of `ℚ` and rational division
`/`: for `S = (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))`, every `d ∈ S` satisfies
`1 ≤ d`, so `P = ∏ d ∈ S, d > 0` and `d ∣ P`. Clearing denominators reduces
`(M : ℚ) ≤ ∑ d ∈ S, (1 : ℚ) / d` losslessly to the pure-`ℕ` inequality
`M * (∏ d ∈ S, d) ≤ ∑ d ∈ S, (∏ e ∈ S, e) / d`.
-/

namespace OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1

open Finset

def H1 : Prop :=
  (∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))
    M * (∏ d ∈ S, d) ≤ ∑ d ∈ S, (∏ e ∈ S, e) / d) →
  (
    ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (M : ℚ) ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)
  )

def H2 : Prop :=
  ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))
    M * (∏ d ∈ S, d) ≤ ∑ d ∈ S, (∏ e ∈ S, e) / d

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_ii_R1_H2_R1
