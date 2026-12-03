import Mathlib

/-!
# A necessary trace condition for P = AB and Q = BA
The question asks for solutions of P = AB and Q = BA with rectangular A and
B. A necessary condition is that P and Q have the same trace, even when
their sizes differ.

Source: https://mathoverflow.net/questions/162066
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_162066

theorem main : ∀ (p q : ℕ) (P : Matrix (Fin p) (Fin p) ℂ)
    (Q : Matrix (Fin q) (Fin q) ℂ),
    (∃ (A : Matrix (Fin p) (Fin q) ℂ) (B : Matrix (Fin q) (Fin p) ℂ),
      P = A*B ∧ Q = B*A) → Matrix.trace P = Matrix.trace Q := by sorry

end OMA.S_mo_162066