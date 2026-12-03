import OMAReductions.R_Erdos1158_erdos_1158_R1

-- Reduction Erdos1158.erdos_1158.R1.H3.R1 of step Erdos1158.erdos_1158.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power & Negative-`rpow` Elimination Reduction of Erdős Problem 1158 (`R1.H3.R1`)

Reduces `OMA.R_Erdos1158_erdos_1158_R1.H3` completely out of `ℝ`, negative real exponents
`(r : ℝ) ^ (1 - (t : ℝ))`, `Real.rpow`, `Filter.atTop`, and `ε > 0` into the pure-`ℕ`
polynomial-power bound
`n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤ (Hypergraph.partiteExtremalNumber n t r) ^ (m * r ^ (t - 1))`,
lifting back via `(r : ℝ) ^ (1 - (t : ℝ)) = 1 / (r ^ (t - 1) : ℝ)`, `m = max 1 ⌈1 / ε⌉₊`,
and `(m * r ^ (t - 1))`-th roots.
-/

namespace OMA.R_Erdos1158_erdos_1158_R1_H3_R1

open Filter Asymptotics

def H1 : Prop :=
  (∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤
        (Hypergraph.partiteExtremalNumber n t r) ^ (m * r ^ (t - 1))) →
  (
    ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤
          (Hypergraph.partiteExtremalNumber n t r : ℝ)
  )

def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →
    ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤
        (Hypergraph.partiteExtremalNumber n t r) ^ (m * r ^ (t - 1))

theorem main : H1 → H2 → OMA.R_Erdos1158_erdos_1158_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1158_erdos_1158_R1_H3_R1
