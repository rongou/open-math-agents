import Mathlib

/-!
# Repulsivity of the first Darboux potential for the `φ⁸` kink

Source: arXiv:2203.13468 (Cuccagna–Maeda, asymptotic stability of kinks with internal modes),
the section on the `φ⁸` model (the repulsivity fact there is attributed to Kowalczyk–Martel–
Muñoz–Van den Bosch): for the potential
`W_ε(u) = (1/4)(1 + ε)² (u² - 1)² (ε u² - 1)²` with `0 ≤ ε < 1`, the first Darboux potential
`V(u) = -W''(u) + W'(u)²/W(u)` satisfies `u V'(u) ≤ 0` for all `u ∈ (-1, 1)` if and only if
`ε ≥ 2 - √3`.
Credit: @yhay81

`W` and `V` are given by their defining equations; `W'`, `W''`, `V'` are `deriv`. On `(-1, 1)`
the potential `W` is positive, so `V` is the stated rational expression there.

Not stated here: the kink, the Darboux factorization and the asymptotic stability theorem.
-/

namespace OMA.S_arxiv_2203_13468

/-- `u V'(u) ≤ 0` on `(-1, 1)` iff `ε ≥ 2 - √3`, for the `φ⁸` potential. -/
theorem main : ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ W V : ℝ → ℝ,
    (∀ u, W u = (1 / 4) * (1 + ε) ^ 2 * (u ^ 2 - 1) ^ 2 * (ε * u ^ 2 - 1) ^ 2) →
    (∀ u, V u = -deriv (deriv W) u + deriv W u ^ 2 / W u) →
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, u * deriv V u ≤ 0) ↔ 2 - Real.sqrt 3 ≤ ε) := by
  sorry

end OMA.S_arxiv_2203_13468
