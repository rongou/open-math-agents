import Mathlib.Analysis.Complex.Trigonometric

/-!
# Unitary characters of ℝ do not vanish at infinity

Source: https://mathoverflow.net/questions/379113 (comment on the question).
Conventions: For `ξ : ℝ`, the unitary character `x ↦ exp(i ξ x)` on `ℝ` is
`fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))`. Vanishing at infinity (`C_0(ℝ)`) is
`Filter.Tendsto _ (Filter.cocompact ℝ) (nhds 0)`. This formalizes the comment's observation that
even for `G = ℝ`, the matrix coefficients of irreducible unitary representations (the characters
`χ_ξ`) have constant modulus `1` and therefore do not belong to `C_0(ℝ)`.
Credit: @yhay81

Not stated here: the Plancherel theorem for unimodular type I locally compact groups and the
non-density of characters in `C_b(ℝ)`.
-/

namespace OMA.S_mo_379113

/-- Every unitary character `x ↦ exp(i ξ x)` of `ℝ` has norm `1` everywhere and does not vanish at
infinity (does not tend to `0` along `Filter.cocompact ℝ`). -/
theorem main :
    ∀ ξ : ℝ,
      (∀ x : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1) ∧
      ¬ Filter.Tendsto (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
          (Filter.cocompact ℝ) (nhds 0) := by
  sorry

end OMA.S_mo_379113
