import Mathlib.Analysis.Complex.Norm

/-!
# Root number modulus and sign from the functional equation of a completed L-function

Source: https://mathoverflow.net/questions/264220, fifth comment on the question
("The correct functional equation is `Λ(s) = ω * conj(Λ(1 - conj(s)))`... This implies `|ω| = 1`.
If the L-function is self-dual (i.e. equals its dual), then `ω` is either `+1` or `-1`.").

We formalize both algebraic consequences for any function `Λ : ℂ → ℂ` that is not identically
zero (`∃ s₀, Λ s₀ ≠ 0`) and any `ω : ℂ`:
1. If `∀ s, Λ s = ω * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))`, then `‖ω‖ = 1`.
2. If `∀ s, Λ (1 - s) = ω * Λ s`, then `ω = 1 ∨ ω = -1`.

Credit: @yhay81

Not stated here: the question's main discussion of moments of derivatives of L-functions,
conductor factors, and Dirichlet characters.
-/

namespace OMA.S_mo_264220

/-- Algebraic constraints on the root number `ω` in the functional equation of a non-identically-zero
function `Λ : ℂ → ℂ`. -/
theorem main :
    ∀ (Λ : ℂ → ℂ) (ω : ℂ), (∃ s₀ : ℂ, Λ s₀ ≠ 0) →
      ((∀ s : ℂ, Λ s = ω * starRingEnd ℂ (Λ (1 - starRingEnd ℂ s))) → ‖ω‖ = 1) ∧
      ((∀ s : ℂ, Λ (1 - s) = ω * Λ s) → ω = 1 ∨ ω = -1) := by
  sorry

end OMA.S_mo_264220
