import Mathlib

namespace OMA.S_mo_451607

/--
Title: What is the state of the art for rough path regularity on coefficients?
Source: https://mathoverflow.net/questions/451607

Continuity of the drift alone does not guarantee uniqueness, even in the
zero-noise special case: there is a bounded continuous drift with two
different solutions having the same initial value. Setting the diffusion
coefficient to zero reduces the rough differential equation to this ODE.
-/
theorem main :
    ∃ b : ℝ → ℝ, Continuous b ∧
      (∀ y : ℝ, 0 ≤ b y ∧ b y ≤ 2) ∧
      ∃ y₁ y₂ : ℝ → ℝ,
        y₁ 0 = y₂ 0 ∧ y₁ 1 ≠ y₂ 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₁ (b (y₁ t)) t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt y₂ (b (y₂ t)) t) := by
  sorry

end OMA.S_mo_451607
