import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Nonexistence of a Tensor Cube Root of ℚ ⊕ ℚ in ℚ-Vector Spaces

Source: https://mathoverflow.net/questions/474584 (first comment on the question).
In discussing whether one can formally adjoin smash `n`-th roots to spectra while preserving
cohomology theories with a Künneth isomorphism, the first comment notes that a smash cube root
of `S⁰ ∨ S⁰` would produce a `ℚ`-vector space `V` whose third tensor power `V ⊗ V ⊗ V` is
isomorphic to `ℚ ⊕ ℚ`, which does not exist in ordinary `ℚ`-vector spaces.

Conventions: we state the existence of a `ℚ`-vector space `V : Type` with
`((V ⊗[ℚ] V) ⊗[ℚ] V) ≃ₗ[ℚ] (ℚ × ℚ)`, so that `OMA.disproof` refutes its existence by
comparing cardinal dimensions (`(rank V)³ ≠ 2`).

Credit: @yhay81

Not stated here: formal adjunction of smash roots to spectra or localization of categories
of vector spaces.
-/

open scoped TensorProduct

namespace OMA.S_mo_474584

/-- Refuted claim: there exists a `ℚ`-vector space `V` whose third tensor power
`(V ⊗[ℚ] V) ⊗[ℚ] V` is `ℚ`-linearly isomorphic to `ℚ × ℚ`. -/
theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V),
      Nonempty (((V ⊗[ℚ] V) ⊗[ℚ] V) ≃ₗ[ℚ] (ℚ × ℚ)) := by
  sorry

end OMA.S_mo_474584
