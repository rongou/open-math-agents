import Mathlib

/-!
# MathOverflow 149232: Minimum of the product of linear forms over a lattice

Question URL: https://mathoverflow.net/questions/149232

For `n = 2`, the best constant `c₂` in `inf_{x ∈ ℤ² \ {0}} |y₁ y₂| ≤ c₂ |det A|`
satisfies `c₂ ≥ 1 / √5` (matching Siegel's sharp value `c₂ = 1 / √5`):
there exists a nonsingular `2 × 2` real matrix `A` such that for every nonzero
`x : Fin 2 → ℤ`, `|det A| / √5 ≤ |(A x)₀ · (A x)₁|`.
-/

namespace OMA.S_mo_149232

theorem main :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.det ≠ 0 ∧
      ∀ x : Fin 2 → ℤ, x ≠ 0 →
        |A.det| / Real.sqrt 5 ≤
          |(∑ k : Fin 2, A 0 k * (x k : ℝ)) * (∑ k : Fin 2, A 1 k * (x k : ℝ))| := by
  sorry

end OMA.S_mo_149232
