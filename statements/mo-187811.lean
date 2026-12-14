import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exponential change of variables transforms the torsional Alfven wave ODE to Fuchsian form

Source: https://mathoverflow.net/questions/187811 (question body and comment 5).
The question asks for eigenvalues of the torsional Alfven wave ODE
`(1 - m^2 e^{-α z}) y''(z) + (4π i m e^{-α z} - 1/h) y'(z) + (1/(4h^2) + 4π^2 ω^2 e^{-α z}) y(z) = 0`,
and comment 5 observes that the substitution `u = exp(-α z)` transforms it into a hypergeometric
(Fuchsian) ODE in `u`. We formalize this exact transformation identity for any parameters
`α, m, h, ω : ℂ`, any twice-differentiable function `w : ℂ → ℂ` (`Differentiable ℂ w`,
`Differentiable ℂ (deriv w)`), and `y(z) := w (Complex.exp (-α * z))`: for every `z : ℂ` with
`u := Complex.exp (-α * z)`,
`(1 - m^2 * u) * deriv (deriv y) z + (4 * Real.pi * Complex.I * m * u - 1 / h) * deriv y z +
  (1 / (4 * h^2) + 4 * (Real.pi : ℂ)^2 * ω^2 * u) * y z =
 α^2 * u^2 * (1 - m^2 * u) * deriv (deriv w) u +
  α * u * (α * (1 - m^2 * u) - 4 * Real.pi * Complex.I * m * u + 1 / h) * deriv w u +
  (1 / (4 * h^2) + 4 * (Real.pi : ℂ)^2 * ω^2 * u) * w u`.
Credit: @yhay81

Not stated here: numerically computing the eigenvalues `ω_1, ω_2` and eigenfunctions `y_1, y_2`
for the boundary conditions `y(0) = y(1) = 0` at `h = 0.23, α = 1.84, m = 0.25`.
-/

namespace OMA.S_mo_187811

theorem main :
    ∀ (α m h ω : ℂ) (w : ℂ → ℂ),
      Differentiable ℂ w →
      Differentiable ℂ (deriv w) →
      let y : ℂ → ℂ := fun z => w (Complex.exp (-α * z))
      ∀ z : ℂ,
        let u : ℂ := Complex.exp (-α * z)
        (1 - m ^ 2 * u) * deriv (deriv y) z +
          (4 * (Real.pi : ℂ) * Complex.I * m * u - 1 / h) * deriv y z +
          (1 / (4 * h ^ 2) + 4 * (Real.pi : ℂ) ^ 2 * ω ^ 2 * u) * y z =
        α ^ 2 * u ^ 2 * (1 - m ^ 2 * u) * deriv (deriv w) u +
          α * u * (α * (1 - m ^ 2 * u) - 4 * (Real.pi : ℂ) * Complex.I * m * u + 1 / h) *
            deriv w u +
          (1 / (4 * h ^ 2) + 4 * (Real.pi : ℂ) ^ 2 * ω ^ 2 * u) * w u := by
  sorry

end OMA.S_mo_187811
