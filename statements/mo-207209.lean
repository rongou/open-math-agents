import Mathlib

namespace OMA.S_mo_207209

/-- https://mathoverflow.net/questions/207209
For one prescribed level, multiplication by a positive smooth factor preserves
the level set and preserves nonzero derivatives at its points. This is a local
construction relevant to the relative perturbation question; it does not
assert the existence of a global Morse perturbation.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (f g : ℝ → ℝ) (c x a b : ℝ),
    HasDerivAt f a x → HasDerivAt g b x → f x = c → a ≠ 0 →
    (∀ z, c + (f z - c) * Real.exp (g z) = c ↔ f z = c) ∧
    HasDerivAt (fun z => c + (f z - c) * Real.exp (g z))
      (a * Real.exp (g x)) x ∧ a * Real.exp (g x) ≠ 0 := by
  sorry

end OMA.S_mo_207209