import Mathlib
/-! # Drift Laplacian as an Euler–Lagrange equation
https://mathoverflow.net/questions/504227

Test the proposed necessity on the flat unit circle, using periodic lifts to ℝ,
Δu=u'', θ=dx and f=1. L(y,v) is an autonomous first-order density for
∫₀¹ L(u,u') dx. The Euler expression below is d/dx L_v - L_y in jet coordinates.
We allow a nowhere-zero factor, so that the Euler equation is the same equation.
-/
namespace OMA.S_mo_504227
noncomputable def EL (L : ℝ → ℝ → ℝ) (y v a : ℝ) : ℝ :=
  deriv (fun z => deriv (L z) v) y * v + deriv (fun w => deriv (L y) w) v * a - deriv (fun z => L z v) y

theorem main : (∃ L : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry L) ∧
    ∃ m : ℝ → ℝ → ℝ, ∀ y v a, m y v ≠ 0 ∧ EL L y v a = m y v * (a + v - 1)) →
    ∃ φ : ℝ → ℝ, Function.Periodic φ 1 ∧ ∀ x, HasDerivAt φ 1 x := by sorry
end OMA.S_mo_504227
