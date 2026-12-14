import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic

/-!
# Duality of the confluent hypergeometric differential equation

Source: https://mathoverflow.net/questions/195122 (question body and first two comments).
Credit: @yhay81

The question considers the confluent hypergeometric equation
`z * y'' + (c - z) * y' - a * y = 0` and its dual equation
`z * u'' + ((2 - c) - z) * u' - (1 + a - c) * u = 0`, noting that solutions `u` of the
dual equation correspond to solutions `w(z) = z^(1 - c) * u(z)` of the original equation.
The first comment writes the parameter transformation `(1, a, c) ↦ (1, 1 + a - c, 2 - c)`
as the `3 × 3` integer matrix `M = !![1, 0, 0; 1, 1, -1; 2, 0, -1]` and notes that `M`
is its own inverse (`M * M = 1`).

Here we formalize both facts:
1. For any `a c : ℝ` and any twice-differentiable function `u : ℝ → ℝ` on `(0, ∞)` with
   first and second derivatives `u', u''`, the function `w(z) = z^(1 - c) * u(z)` is twice
   differentiable on `(0, ∞)` and satisfies
   `z * w''(z) + (c - z) * w'(z) - a * w(z) = z^(1 - c) * (z * u''(z) + ((2 - c) - z) * u'(z) - (1 + a - c) * u(z))`.
2. The parameter transformation matrix `paramMatrix` satisfies `paramMatrix * paramMatrix = 1`.

Not stated here: the main question's inquiry about generalizing this duality to other
Fuchsian differential equations.
-/

namespace OMA.S_mo_195122

/-- The parameter transformation matrix `(1, a, c) ↦ (1, 1 + a - c, 2 - c)`. -/
def paramMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 1, 1, -1; 2, 0, -1]

theorem main :
    (∀ (a c : ℝ) (u u' u'' : ℝ → ℝ),
      (∀ z > 0, HasDerivAt u (u' z) z) →
      (∀ z > 0, HasDerivAt u' (u'' z) z) →
      ∃ w' w'' : ℝ → ℝ,
        (∀ z > 0, HasDerivAt (fun t => t ^ (1 - c) * u t) (w' z) z) ∧
        (∀ z > 0, HasDerivAt w' (w'' z) z) ∧
        (∀ z > 0, z * w'' z + (c - z) * w' z - a * (z ^ (1 - c) * u z) =
          z ^ (1 - c) * (z * u'' z + ((2 - c) - z) * u' z - (1 + a - c) * u z))) ∧
    paramMatrix * paramMatrix = 1 := by
  sorry

end OMA.S_mo_195122
