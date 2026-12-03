import OMAReductions.R_Erdos935_erdos_935_parts_i_R1

-- Reduction Erdos935.erdos_935.parts.i.R1.H2.R1 of step Erdos935.erdos_935.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 935 part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos935_erdos_935_parts_i_R1.H2` completely out of `ℝ`, `Real.rpow`, `ε > 0`,
and `Filter.atTop` into the pure-`ℕ` strict power inequality
`(∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)` for every `r ≥ 1`, `ℓ ≥ 1`,
and all sufficiently large `n`, lifting back via `r = max 1 ⌈1 / ε⌉₊` and `r`-th roots.
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)
  )

def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ ℓ : ℕ, 1 ≤ ℓ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m) ^ r < n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1
