import Mathlib

/-!
# How well do continuously differentiable functions behave from R^2 to R^2 ?

Source: https://mathoverflow.net/questions/94884
Credit: @marcusbuffett
-/

namespace OMA.S_mo_94884

open scoped BigOperators

open Set Filter

/-- Continuously differentiable complex-valued functions of two real variables
lack unique continuation. One can prescribe any value off the closure of a
region while leaving the function unchanged throughout that region. -/
theorem main :
    ∀ (U : Set ℂ) (x z : ℂ) (f : ℂ → ℂ),
      Uᶜ ∈ nhds x → ContDiff ℝ 1 f →
      ∃ g : ℂ → ℂ, ContDiff ℝ 1 g ∧ EqOn g f U ∧ g x = z := by sorry

end OMA.S_mo_94884
