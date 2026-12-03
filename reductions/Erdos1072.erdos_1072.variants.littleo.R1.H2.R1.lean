import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1

-- Reduction Erdos1072.erdos_1072.variants.littleo.R1.H2.R1 of step Erdos1072.erdos_1072.variants.littleo.R1.H2
-- Credit: @Oceanswave

/-!
# Cleared-Denominator Finset Cardinality Reduction of Erdős Problem 1072 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1072_erdos_1072_variants_littleo_R1.H2` completely out of `=o[atTop]`,
`Filter.atTop`, `Set.ncard`, `Set.Icc`, and division `/` into the cleared-denominator Finset
cardinality bound
`(m : ℝ) * (((Finset.range (x + 1)).filter P).card : ℝ) * Real.log x ≤ x`
for all `m ≥ 1` and all `x ≥ N` (`2 ≤ N`).
-/

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1

open Asymptotics Filter Finset Nat Set
open scoped Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →
    (m : ℝ) * (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
        (k ! : ZMod p) ≠ (-1) ^ k)).card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)) →
  (
    (fun x : ℕ ↦ (({p : ℕ | p.Prime ∧ p % 4 = 3 ∧
      (∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
        (k ! : ZMod p) ≠ (-1) ^ k)} ∩ Set.Icc 0 x).ncard : ℝ)) =o[atTop]
      (fun x ↦ x / Real.log x)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 2 ≤ N ∧ ∀ x : ℕ, N ≤ x →
    (m : ℝ) * (((Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
        (k ! : ZMod p) ≠ (-1) ^ k)).card : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1
