import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Existence and uniqueness up to isomorphism of algebraic closures

Source: https://mathoverflow.net/questions/233891 (question body).

In asking whether there is an explicit field that cannot be proven to have an algebraic closure
in ZF, the question opens by recalling the classical theorem (using the axiom of choice) that
every field has a unique (up to isomorphism) algebraic closure.

This formalization states that in Lean/Mathlib (with `Classical.choice`), every field `K` admits
an algebraic closure `L` (`IsAlgClosure K L`), and any two algebraic closures `L₁, L₂` of `K` are
isomorphic as `K`-algebras (`Nonempty (L₁ ≃ₐ[K] L₂)`).

Credit: @yhay81

Not stated here: the main question in ZF without the axiom of choice on whether an explicit field
has no ZF-constructible algebraic closure.
-/

namespace OMA.S_mo_233891

/-- Every field `K` has an algebraic closure, and any two algebraic closures of `K` are
isomorphic as `K`-algebras. -/
theorem main :
    (∀ (K : Type) [Field K],
      ∃ (L : Type) (_ : Field L) (_ : Algebra K L), IsAlgClosure K L) ∧
    (∀ (K L₁ L₂ : Type) [Field K] [Field L₁] [Field L₂]
      [Algebra K L₁] [Algebra K L₂] [IsAlgClosure K L₁] [IsAlgClosure K L₂],
      Nonempty (L₁ ≃ₐ[K] L₂)) := by
  sorry

end OMA.S_mo_233891
