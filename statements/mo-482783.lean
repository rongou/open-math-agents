import Mathlib

/-!
# Functional algebras for powerset intersection

Source: https://mathoverflow.net/questions/482783

The question asks for a characterization when the algebra relation is the graph
of a function. The characterization is that the carrier has exactly one element.
A disproof would give a carrier on which existence of a functional algebra and
having exactly one element differ.

Formalization notes:
* A total single-valued relation from the powerset of `X` to `X` is given by
  `f : Set X → X`. The unit equation is `f {x} = x`.
* For a family `U : Set (Set X)`, its intersection is `⋂₀ U` and the family of
  its values is the direct image `f '' U`. The multiplication equation compares
  `f (⋂₀ U)` and `f (f '' U)` for every family.
* Each value of the graph relation is a singleton, so either inclusion between
  two such values is equivalent to equality. Thus the stated equations also
  express the lax and oplax laws in the functional case.
-/

namespace OMA.S_mo_482783

universe u

theorem main : ∀ X : Type u,
    (∃ f : Set X → X, (∀ x : X, f {x} = x) ∧
      (∀ U : Set (Set X), f (⋂₀ U) = f (f '' U))) ↔ Nonempty X ∧ Subsingleton X := by
  sorry

end OMA.S_mo_482783
