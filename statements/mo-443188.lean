import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# All L^p L^q estimates for the heat equation on ℝ (with gain of derivatives)

Source: https://mathoverflow.net/questions/443188 (question body).
Credit: @yhay81

In the setup of the question, the author introduces the 1D heat kernel
`G(t, x) = (4 * π * t)^(-1/2) * exp (-x^2 / (4 * t))`
for the heat equation `u_t - Δ u = f` on `ℝ`. We state the two fundamental properties of `G`
that make it the heat kernel on `ℝ`:
1. For every `t > 0`, `∫ x : ℝ, G t x = 1`.
2. For every `t > 0` and `x : ℝ`, `G` satisfies the 1D heat equation
   `deriv (fun s => G s x) t = deriv (fun y => deriv (G t) y) x`.

We write `(4 * π * t)^(-1/2)` as `(Real.sqrt (4 * Real.pi * t))⁻¹`, which is equivalent for
`t > 0`.

Not stated here: the open problem asking for all quadruples `(p, q, r, σ)` satisfying the
mixed `L^p L^q` Strichartz-type smoothing estimate for `|∂_x|^s Γ f`.
-/

namespace OMA.S_mo_443188

/-- The 1-dimensional heat kernel `G(t, x) = (4πt)^(-1/2) exp(-x²/(4t))`. -/
noncomputable def heatKernel (t x : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (4 * t))

/-- The 1D heat kernel has total mass 1 and solves the heat equation `∂_t G = ∂_x² G`
for all `t > 0` and `x : ℝ`. -/
theorem main :
    (∀ t : ℝ, 0 < t → ∫ x : ℝ, heatKernel t x = 1) ∧
    (∀ t : ℝ, 0 < t → ∀ x : ℝ,
      deriv (fun s => heatKernel s x) t = deriv (fun y => deriv (heatKernel t) y) x) := by
  sorry

end OMA.S_mo_443188
