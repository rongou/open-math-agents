import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Harmonicity of the 2D Poisson Kernel and Unimodularity of Disk Automorphisms

Source: https://mathoverflow.net/questions/71455 (question body).
In defining the integral operator `G(z, w) = ∫_{S¹} ((h(t) - w) / (1 - w̄ h(t))) p(z, t) |dt|`
into the closed unit disk `D̄`, the question relies on two basic properties:
1. For `(a, b) ∈ S¹` (`a² + b² = 1`) and `(x, y) ≠ (a, b)`, the 2D Poisson kernel
   `p(x, y) = (1 - x² - y²) / ((x - a)² + (y - b)²)` is harmonic (`∂²p/∂x² + ∂²p/∂y² = 0`).
2. For `w, u ∈ ℂ` with `‖w‖ < 1` and `‖u‖ = 1`, the Möbius disk automorphism maps `u` to
   the unit circle: `‖(u - w) / (1 - star w * u)‖ = 1`.

Conventions: partial derivatives in `x` and `y` are iterated 1D derivatives `deriv` on `ℝ`,
and complex conjugation is `star`.

Credit: @yhay81

Not stated here: higher-order derivative regularity (`L^p`, `C^1`) of `G(z, w)` in terms of
regularity of the circle homeomorphism `h`.
-/

namespace OMA.S_mo_71455

/-- The unnormalized 2D Poisson kernel `(1 - x² - y²) / ((x - a)² + (y - b)²)`. -/
noncomputable def poissonKernel (a b x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) / ((x - a) ^ 2 + (y - b) ^ 2)

/-- The 2D Poisson kernel is harmonic away from `(a, b) ∈ S¹`, and the Möbius factor
`(u - w) / (1 - star w * u)` has norm `1` for `‖w‖ < 1` and `‖u‖ = 1`. -/
theorem main :
    (∀ a b x y : ℝ, a ^ 2 + b ^ 2 = 1 → (x, y) ≠ (a, b) →
      deriv (fun s => deriv (fun t => poissonKernel a b t y) s) x +
      deriv (fun s => deriv (fun t => poissonKernel a b x t) s) y = 0) ∧
    (∀ w u : ℂ, ‖w‖ < 1 → ‖u‖ = 1 →
      ‖(u - w) / (1 - star w * u)‖ = 1) := by
  sorry

end OMA.S_mo_71455
