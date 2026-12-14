import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

/-!
# Disproof that `γ_2(3τ) = (j')^{1/3}` lies in the level-3 modular function field `ℂ(h)`

Source: https://mathoverflow.net/questions/307791
Credit: @yhay81

For the modular curve `X_0(3)`, the function field is `ℂ(h)` where
`h = (η(τ) / η(3τ))^12`, and the modular invariant `j' = j(3τ)` is given by
`j' = (h + 3)^3 (h + 27) / h`. As noted in Noam Elkies's comment on the original level-3
version of the question, `γ_2(3τ) = (j')^{1/3}` does not lie in `ℂ(h)` (requiring level 9
instead).

We state the claim that `j' = (X + 3)^3 (X + 27) / X` is a cube in `ℂ(X)` — equivalently,
that there exist polynomials `p, q ∈ ℂ[X]` with `q ≠ 0` satisfying
`(X + 3)^3 * (X + 27) * q^3 = X * p^3` — and prove `OMA.disproof`.
-/

namespace OMA.S_mo_307791

/-- Proposed level-3 cube relation `(X + 3)^3 (X + 27) q^3 = X p^3` in `ℂ[X]` (disproved by
`OMA.disproof`, showing `(j')^{1/3} ∉ ℂ(h)`). -/
theorem main :
    ∃ p q : Polynomial ℂ,
      q ≠ 0 ∧
      (Polynomial.X + 3) ^ 3 * (Polynomial.X + 27) * q ^ 3 = Polynomial.X * p ^ 3 := by
  sorry

end OMA.S_mo_307791
