import Mathlib
/-!
# A cusp in the displayed heat-kernel formula
For dimension one, x = t = 1, the expression displayed in the question
(with its absolute values unsquared) is not differentiable at y = 1,
which is an interior point of the half-line. The positive constant
prefactor does not affect differentiability. Thus the displayed expression
cannot be a classical heat kernel as written.
Source: https://mathoverflow.net/questions/327887
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_327887

noncomputable def displayed (y : ℝ) : ℝ := Real.exp (-|1-y|/4) + Real.exp (-|1+y|/4)

theorem main : ¬ DifferentiableAt ℝ displayed 1 := by sorry
end OMA.S_mo_327887