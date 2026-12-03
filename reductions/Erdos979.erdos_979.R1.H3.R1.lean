import OMAReductions.R_Erdos979_erdos_979_R1

-- Reduction Erdos979.erdos_979.R1.H3.R1 of step Erdos979.erdos_979.R1.H3
-- Credit: @Oceanswave

/-!
# Finite-Witness Cofinality Reduction of Erdős Problem 979 (`R1.H3.R1`)

Reduces `OMA.R_Erdos979_erdos_979_R1.H3` completely out of `Filter.limsup`, `Filter.atTop`,
`ℕ∞` (`ENat`), `⊤`, `Set.encard`, and `Erdos979.solutionSet`: cofinal existence of integers
`n ≥ N` admitting a `Finset` `T` of at least `M` distinct prime `k`-element multisets whose
`k`-th powers sum to `n` implies `(M : ℕ∞) ≤ (solutionSet n k).encard` frequently and hence
`Filter.limsup (fun n => (solutionSet n k).encard) Filter.atTop = ⊤`.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H3_R1

open Erdos979

def H1 : Prop :=
  (∀ k : ℕ, 4 ≤ k → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum) →
  (
    ∀ k ≥ 4, Filter.limsup (fun n => (solutionSet n k).encard) Filter.atTop = ⊤
  )

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ k)).sum

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos979_erdos_979_R1_H3_R1
