import Mathlib

namespace OMA.S_mo_203822

/-- At `p = 1`, the exponent in MathOverflow 203822 is zero, so its
integral equation has precisely the two real solutions `±√2/2`, provided
the original denominator is nonzero. The result allows an arbitrary
function in place of `erfc` because the zeroth power removes its value.
The large-`p` and small-`B` limits are not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (E : ℝ → ℝ) (B R σ : ℝ), 1 < R → σ ≠ 0 →
    ((σ^2 = (∫ x in (0 : ℝ)..1,
      (((1/2 : ℝ) * E ((x+B)/(Real.sqrt (2*(R-1))*σ)) +
         (1/2 : ℝ) * E ((x-B)/(Real.sqrt (2*(R-1))*σ)))^((1 : ℕ)-1)) * x)) ↔
      (σ = Real.sqrt 2 / 2 ∨ σ = -Real.sqrt 2 / 2)) := by
  sorry

end OMA.S_mo_203822