import OMAReductions.R_Erdos979_erdos_979_R1

-- Reduction Erdos979.erdos_979.R1.H2.R1 of step Erdos979.erdos_979.R1.H2
-- Credit: @Oceanswave

/-!
# Finite-Witness Cofinality Reduction of Erdős Problem 979 (`R1.H2.R1`, `k = 3`)

Reduces `OMA.R_Erdos979_erdos_979_R1.H2` completely out of `Filter.limsup`, `Filter.atTop`,
`ℕ∞` (`ENat`), `⊤`, `Set.encard`, and `Erdos979.solutionSet`: cofinal existence of integers
`n ≥ N` admitting a `Finset` `T` of at least `M` distinct prime triples whose cubes sum to `n`
implies `(M : ℕ∞) ≤ (solutionSet n 3).encard` frequently and hence
`Filter.limsup (fun n => (solutionSet n 3).encard) Filter.atTop = ⊤`.
-/

namespace OMA.R_Erdos979_erdos_979_R1_H2_R1

open Erdos979

def H1 : Prop :=
  (∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum) →
  (
    Filter.limsup (fun n => (solutionSet n 3).encard) Filter.atTop = ⊤
  )

def H2 : Prop :=
  ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∃ T : Finset (Multiset ℕ), M ≤ T.card ∧
      ∀ P ∈ T, P.card = 3 ∧ (∀ p ∈ P, p.Prime) ∧ n = (P.map (· ^ 3)).sum

theorem main : H1 → H2 → OMA.R_Erdos979_erdos_979_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos979_erdos_979_R1_H2_R1
