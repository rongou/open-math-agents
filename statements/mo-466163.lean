import Mathlib

/-!
# Smoothness of the Fréchet Function

Source: https://mathoverflow.net/questions/466163
Credit: @pankajarm

What is stated: the Fréchet function of a probability measure with continuous density need not
be smooth. Already on the circle of length 2π (a compact Riemannian manifold) there is a
continuous probability density ρ whose Fréchet function F(x) = ∫ d(x,y)^2 ρ(y) dy is not C^3.
Reading choices: the circle is modelled by 2π-periodic functions on the real line; a density
is a continuous, nonnegative, 2π-periodic function with integral 1 over one period. The
geodesic distance from x to x + t for t in [-π, π] is |t|, so F(x) = ∫ over t in [-π, π] of
t^2 ρ(x + t).
Asks left out: a full description of the regularity of F on general manifolds; this settles
only that smoothness can fail (in this example F is in fact C^2, which is not proved here).
How it is settled: proved; F' (x) = 2x - 2 ∫ over [x-π, x+π] of s ρ(s), so a C^3 function F
would force ρ to be differentiable, which fails for ρ = |sin|/4 at 0.
-/

namespace OMA.S_mo_466163

theorem main : ∃ ρ : ℝ → ℝ, Continuous ρ ∧ Function.Periodic ρ (2 * Real.pi) ∧
    (∀ y, 0 ≤ ρ y) ∧ (∫ y in (0 : ℝ)..2 * Real.pi, ρ y) = 1 ∧
    ¬ ContDiff ℝ 3 (fun x => ∫ t in (-Real.pi)..Real.pi, t ^ 2 * ρ (x + t)) := by sorry

end OMA.S_mo_466163
