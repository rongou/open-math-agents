import Mathlib

/-!
# Is every 4-dimensional ℚ-algebra a quaternion algebra?

Source: https://mathoverflow.net/questions/376361, question body: "Let's restrict A to be a
4-dimensional Q-algebra, i.e. A is a quaternion algebra."

The body states the restriction to 4-dimensional ℚ-algebras as the same thing as the restriction
to quaternion algebras. We state the literal equivalence in the direction it asserts: every
(associative, unital) ℚ-algebra of dimension 4 is isomorphic, as a ℚ-algebra, to a quaternion
algebra `ℍ[ℚ, a, b]` with `a, b ≠ 0` (Mathlib's `QuaternionAlgebra ℚ a 0 b`, with
`i² = a`, `j² = b`, `ij = -ji`). Dimension is `Module.finrank ℚ A`.

Credit: @yhay81

Not covered: the question's main point (when the class set of a maximal order is a group); the
"i.e." is a side remark, and the asker plainly means to restrict to quaternion algebras.
-/

namespace OMA.S_mo_376361

theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℚ A], Module.finrank ℚ A = 4 →
      ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ Nonempty (A ≃ₐ[ℚ] QuaternionAlgebra ℚ a 0 b) := by
  sorry

end OMA.S_mo_376361
