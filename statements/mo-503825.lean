import Mathlib

/-! # A naturally occurring higher-order ODE: the symmetric square of the harmonic oscillator

Source: https://mathoverflow.net/questions/503825
-/
namespace OMA.S_mo_503825

/-- Products of classical harmonic oscillator solutions satisfy a homogeneous third-order ODE. -/
theorem main : ∀ u v : ℝ → ℝ, Differentiable ℝ u → Differentiable ℝ v →
    (∀ x, HasDerivAt (deriv u) (-u x) x) →
    (∀ x, HasDerivAt (deriv v) (-v x) x) →
    ∀ x, deriv (deriv (deriv (u * v))) x + 4 * deriv (u * v) x = 0 := by sorry

end OMA.S_mo_503825
