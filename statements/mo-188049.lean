import Mathlib

/-!
# The rotation factor in the unitary parametrization
The question writes a 2 by 2 unitary matrix as diagonal phase factors and
a real rotation. The middle factor is orthogonal for every real angle.

Source: https://mathoverflow.net/questions/188049
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_188049

noncomputable def R (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a]

theorem main : ∀ a : ℝ, Matrix.transpose (R a) * R a = 1 := by sorry

end OMA.S_mo_188049