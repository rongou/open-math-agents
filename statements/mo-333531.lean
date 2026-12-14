import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The norm squared of a moment map

Source: https://mathoverflow.net/questions/333531
Credit: @yhay81

The question studies the norm-squared function `f = ‖μ‖^2` of a moment map
`μ : M → g*` with respect to an inner product on `g*`, its gradient / critical
points, and the zero level set `μ⁻¹(0)`. We formalize the Fréchet derivative
and critical-point characterization of `x ↦ ‖x‖^2` on a real inner product
space `E`, together with the chain-rule formula for `‖μ‖^2` showing that every
zero of `μ` is a critical point of `‖μ‖^2`:
1. `HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x` for all `x : E`,
   and `2 • innerSL ℝ x = 0 ↔ x = 0`.
2. For any `HasFDerivAt μ μ' p` (`μ : M → E`),
   `HasFDerivAt (fun q => ‖μ q‖ ^ 2) (2 • (innerSL ℝ (μ p)).comp μ') p`, and
   if `μ p = 0` then `fderiv ℝ (fun q => ‖μ q‖ ^ 2) p = 0`.
-/

namespace OMA.S_mo_333531

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E),
      HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x ∧
      ((2 : ℝ) • innerSL ℝ x = 0 ↔ x = 0)) ∧
    (∀ (M E : Type) [NormedAddCommGroup M] [NormedSpace ℝ M]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ : M → E) (μ' : M →L[ℝ] E) (p : M),
      HasFDerivAt μ μ' p →
      HasFDerivAt (fun q => ‖μ q‖ ^ 2) ((2 : ℝ) • (innerSL ℝ (μ p)).comp μ') p ∧
      (μ p = 0 → fderiv ℝ (fun q => ‖μ q‖ ^ 2) p = 0)) := by
  sorry

end OMA.S_mo_333531
