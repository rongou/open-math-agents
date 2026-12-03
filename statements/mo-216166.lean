import Mathlib

/-!
Source: https://mathoverflow.net/questions/216166
Formalization: AI-generated with Codex, submitted by @Genbox.

In the affine coordinate on the projective line, the polynomial vector fields with coefficients 1, X, and X² have the indicated brackets. This is the three-dimensional sl₂ example; the theorem formalizes the polynomial bracket computations only.
-/
namespace OMA.S_mo_216166

open Polynomial

theorem main :
    let bracket := fun p q : Polynomial ℂ => p * q.derivative - q * p.derivative
    bracket 1 X = 1 ∧ bracket X (X ^ 2) = X ^ 2 ∧ bracket 1 (X ^ 2) = 2 * X := by sorry

end OMA.S_mo_216166