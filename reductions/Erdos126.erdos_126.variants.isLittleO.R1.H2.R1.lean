import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1

-- Reduction Erdos126.erdos_126.variants.isLittleO.R1.H2.R1 of step Erdos126.erdos_126.variants.isLittleO.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 126 (`o(n / log n)`, `R1.H2.R1`)

Reduces `OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2` completely out of `ℝ`, `ε > 0`,
division, and `Filter.atTop` into the pure-`ℕ` inequality
`m * k * (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤ 2 ^ k` for `A.card = 2 ^ k`,
every `m ≥ 1`, and all `k ≥ K ≥ 1`.
-/

namespace OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

open Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      m * k * (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤ 2 ^ k) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ A : Finset ℕ, A.card = 2 ^ k ∧
        (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
          ε * (2 ^ k : ℝ) / (k : ℝ)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ A : Finset ℕ, A.card = 2 ^ k ∧
      m * k * (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card ≤ 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos126_erdos_126_variants_isLittleO_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1
