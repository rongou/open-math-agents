import Mathlib

namespace OMA.S_mo_376110

open CategoryTheory HomotopicalAlgebra

universe u

/--
Source: https://mathoverflow.net/questions/376110
Asker: Praphulla Koushik
Credit: @evnsnclr

Given a category C, is there a model structure on Cat/C in which a category over C
is fibered if and only if it is fibrant?

The opening sentence takes C as arbitrary and defines an object over C by its
structure functor to C. Here Cat consists of small categories, with objects and
arrows in the same arbitrary universe. The phrase 'Consider the category Cat/C'
uses the ordinary slice, whose morphisms are strictly commuting functors over C.
The question refers to Vistoli's Definition 3.5. Mathlib's Functor.IsFibered is its
equivalent formulation by cartesian lifts and closure under composition.
The asker's reply at https://mathoverflow.net/questions/376110#comment953735_376110
confirms the biconditional. The parenthetical 'interesting/non-trivial' supplies
no extra axiom for the model structure, so the existence claim uses Mathlib's
model category axioms.

For the finite control, I enumerated composites and cartesian lifts over the
walking arrow 0 → 1. Both total categories have one object over each endpoint,
the monoid {0, 1} under minimum over 0, and only the identity over 1. The arrows
over 0 → 1 have labels {0, 1} in the first category and {0} in the second, with
composition also given by minimum. Both have one cartesian lift over each
identity. Over 0 → 1 the first has one cartesian lift and the second has none.
The enumeration also checked that inclusion and collapse of the two labels to 0
give a retraction over the base. Fibrant objects are closed under retracts.
The comment at https://mathoverflow.net/questions/376110#comment953643_376110
links to Loregian and Riehl, whose Remark 2.2.6 identifies this obstruction to
retract closure (https://arxiv.org/pdf/1806.06129#page=6).

Not stated here: The final question about terminology asks about the relationship
between the terms and gives no separate mathematical assertion.
-/
theorem main :
    ∀ C : Cat.{u, u}, ∃ M : ModelCategory (Over C),
      letI := M
      ∀ X : Over C, X.hom.toFunctor.IsFibered ↔ IsFibrant X := by
  sorry

end OMA.S_mo_376110
