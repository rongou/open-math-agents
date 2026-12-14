import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The absolute Galois group of `ℚ` has an element of order two

Source: https://mathoverflow.net/questions/467791, second comment on the question ("The
absolute Galois group of the rationals has an element of order two, so it has infinite
cohomological dimension.").

In Mathlib, the absolute Galois group of `ℚ` is the group of `ℚ`-algebra automorphisms
`AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ`. We state that it contains an element `σ`
of order 2, i.e., `σ ≠ 1` and `σ * σ = 1`.

Credit: @yhay81

Not stated here: infinite cohomological dimension of the absolute Galois group of `ℚ` or
the question's main problem on bounding `dim H^i(G, V)` for `p`-adic representations.
-/

namespace OMA.S_mo_467791

theorem main :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, σ ≠ 1 ∧ σ * σ = 1 := by
  sorry

end OMA.S_mo_467791
