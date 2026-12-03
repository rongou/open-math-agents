import Mathlib
/-! # On elliptic operators on non-compact manifolds
https://mathoverflow.net/questions/476058

Completeness alone does not ensure L² solvability: this records the real-line
first-derivative obstruction in weak form.
-/
namespace OMA.S_mo_476058
open MeasureTheory
open scoped ContDiff
 theorem main : ¬ (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ u : ℝ → ℝ, MemLp u 2 volume ∧ ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * φ x) = -(∫ x, u x * deriv φ x)) := by sorry
end OMA.S_mo_476058
