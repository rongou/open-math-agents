import Mathlib

/-!
# The exponential substitution that linearizes y y'' − y'² = 0

The question asks when a nonlinear ODE is equivalent to a linear one, with the example: 'For example,
the non-linear second-order ODE y(x)y''(x)-y'(x)^2=0 becomes the linear ODE u''(x)=0 through
y(x)=e^{u(x)}, and thus has solutions y(x)=e^{c_1x+c_0}.'

Reading choices: `u : ℝ → ℝ` is differentiable with differentiable derivative; derivatives are Mathlib's
`deriv`; `e^{2u}` is written `(e^u)²`.

Formalized here: (1) the substitution: for `y = e^u`, `y y'' − (y')² = (e^u)² u''` at every point, so,
as `(e^u)² > 0`, `y` solves the nonlinear equation exactly where `u'' = 0`; (2) the stated solutions:
`y(x) = e^{c_1 x + c_0}` satisfies `y y'' − (y')² = 0` for all real `c_0, c_1`.

Source: https://mathoverflow.net/questions/486875
-/

namespace OMA.S_mo_486875

theorem main : (∀ u : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ (deriv u) → ∀ x : ℝ,
      Real.exp (u x) * deriv (deriv (fun t => Real.exp (u t))) x -
          deriv (fun t => Real.exp (u t)) x ^ 2 =
        Real.exp (u x) ^ 2 * deriv (deriv u) x) ∧
    ∀ c₀ c₁ x : ℝ,
      Real.exp (c₁ * x + c₀) * deriv (deriv (fun t => Real.exp (c₁ * t + c₀))) x -
        deriv (fun t => Real.exp (c₁ * t + c₀)) x ^ 2 = 0 := by
  sorry

end OMA.S_mo_486875
