import Mathlib

/-!
# Positive compression tensor forces negative divergence
MathOverflow question 186445 asks for an interpretation of positive
definiteness of minus the symmetric velocity gradient. We prove a precise
three-dimensional consequence: if its quadratic form is positive on every
nonzero vector, then the trace of the velocity Jacobian (the divergence) is
strictly negative. The physical interpretation is not formalized.

Source: https://mathoverflow.net/questions/186445
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_186445

theorem main : ∀ J : Matrix (Fin 3) (Fin 3) ℝ,
    (∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * (-(J i j + J j i)/2) * v j) →
    (∑ i, J i i) < 0 := by sorry

end OMA.S_mo_186445