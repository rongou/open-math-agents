import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1

-- Reduction Erdos950.erdos_950.parts.iii.R1.H2.R1 of step Erdos950.erdos_950.parts.iii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Prime-Shift Reduction of Erdős Problem 950(iii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos950_erdos_950_parts_iii_R1.H2` completely out of `ℚ` and rational division
`/`: for `S = (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))`, every `d ∈ S` satisfies
`1 ≤ d`, so `P = ∏ d ∈ S, d > 0` and `d ∣ P`. Clearing denominators reduces
`(m : ℚ) * ∑ d ∈ S, (1 : ℚ) / d ≤ Nat.log 2 (Nat.log 2 n)` losslessly to the pure-`ℕ` inequality
`m * ∑ d ∈ S, (∏ e ∈ S, e) / d ≤ Nat.log 2 (Nat.log 2 n) * ∏ d ∈ S, d`.
-/

namespace OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1

open Finset

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))
    m * (∑ d ∈ S, (∏ e ∈ S, e) / d) ≤ Nat.log 2 (Nat.log 2 n) * (∏ d ∈ S, d)) →
  (
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (m : ℚ) * (∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)) ≤
        (Nat.log 2 (Nat.log 2 n) : ℚ)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d))
    m * (∑ d ∈ S, (∏ e ∈ S, e) / d) ≤ Nat.log 2 (Nat.log 2 n) * (∏ d ∈ S, d)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1
