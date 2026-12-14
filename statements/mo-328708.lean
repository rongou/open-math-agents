import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Pythagorean identity and resolvent lower bound for `D + i`

Source: https://mathoverflow.net/questions/328708 (question body).

In considering the bounded inverse `(D + i)^{-q}` of a self-adjoint operator `D`, we state the
fundamental Hilbert-space estimate ensuring injectivity and boundedness of `(D + i)⁻¹`: for any
complex inner product space `H` and symmetric linear operator `D : H →ₗ[ℂ] H`
(`∀ x y, inner ℂ (D x) y = inner ℂ x (D y)`), every `x : H` satisfies the Pythagorean identity
`‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2`, hence `‖x‖ ≤ ‖D x + Complex.I • x‖`, and
`fun x => D x + Complex.I • x` is injective.

Credit: @yhay81

Not stated here: essential self-adjointness of first-order elliptic differential operators on
`L²(ℝⁿ)`, Schwartz kernels `k_q` of `(D + i)^{-q}`, or off-diagonal continuity for `q = 1`.
-/

namespace OMA.S_mo_328708

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (D : H →ₗ[ℂ] H),
      (∀ x y : H, inner ℂ (D x) y = inner ℂ x (D y)) →
      (∀ x : H, ‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2) ∧
      (∀ x : H, ‖x‖ ≤ ‖D x + Complex.I • x‖) ∧
      Function.Injective (fun x : H => D x + Complex.I • x) := by
  sorry

end OMA.S_mo_328708
