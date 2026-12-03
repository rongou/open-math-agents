import Mathlib

/-!
Source: https://mathoverflow.net/questions/365106
Formalization: AI-generated with Codex, submitted by @Genbox.

These commuting nilpotent matrices realize the relations x² = y² ≠ 0 and xy = 0. They illustrate why nonzero monomials need not be linearly independent in an algebra with non-monomial admissible relations. The Frobenius property and a quotient presentation are not formalized here.
-/
namespace OMA.S_mo_365106

theorem main :
    let X : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,1,0,0]
    let Y : Matrix (Fin 4) (Fin 4) ℚ := !![0,0,0,0; 0,0,0,0; 1,0,0,0; 0,0,1,0]
    X ^ 2 = Y ^ 2 ∧ X ^ 2 ≠ 0 ∧ X * Y = 0 ∧ Y * X = 0 ∧ X ^ 3 = 0 ∧ Y ^ 3 = 0 := by sorry

end OMA.S_mo_365106