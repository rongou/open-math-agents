import Mathlib

/-!
# No canonical commutation relation `ba - ab = 1` in a normed algebra

Source: https://mathoverflow.net/questions/198658 (Inductive/Projective Limits of Topological
Algebras), the only answer. It argues that the algebra of entire functions with the topology
of compact convergence admits no algebra norm defining that topology: the creation operator
`a : f ↦ z f` and the annihilation operator `b : f ↦ f'` would then be bounded with
`[b, a] = Id`, but it is impossible to get such a pair in a (non zero) Banach algebra.

This file states that last fact (the Wintner–Wielandt theorem) for any non-zero real normed
algebra, complete or not: there are no `a, b` with `b * a - a * b = 1`. Complex normed algebras
are real normed algebras by restriction of scalars, and a Banach algebra is a complete normed
algebra, so this covers the answer's claim. Conventions: `[NormedRing A] [NormedAlgebra ℝ A]
[Nontrivial A]`; the norm is submultiplicative and `‖1‖ = 1` is not assumed.

Credit: @yhay81

Not stated: the answer's conclusion about the algebra of entire functions, its spectral
argument with the coherent states `e^{ta}`, and the question's general request for references
on limits of topological algebras.
-/

namespace OMA.S_mo_198658

theorem main : ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [Nontrivial A] (a b : A),
    b * a - a * b ≠ 1 := by
  sorry

end OMA.S_mo_198658
