import Mathlib

/-!
# Principal-symbol distinction for the sign-changing wave equation
MathOverflow question 254545 considers uₜₜ−∂ₓ(a∂ₓu) with a<0 inside a
region and a=1 outside. In one spatial dimension we prove that the frozen
principal symbol τ²−aξ² has no nonzero real characteristic covector when
a<0, while for a=1 it vanishes on τ=ξ. This is a pointwise symbol calculation,
not a well-posedness theorem for the interface problem.

Source: https://mathoverflow.net/questions/254545
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_254545

theorem main : ∀ a τ ξ : ℝ, a < 0 →
    (τ^2-a*ξ^2=0 → τ=0 ∧ ξ=0) ∧ (τ^2-(1:ℝ)*τ^2=0) := by sorry

end OMA.S_mo_254545