import Mathlib

/-!
# Lifting paths along group quotients relative to a base, part (a)

Source: https://mathoverflow.net/questions/446351

Does a group action over a topological base admit a topological quotient over
the same base with the universal property for invariant maps over the base?

Formalization notes

* Objects of `Over S` are spaces with a continuous map to the base. It uses
  the Cartesian monoidal structure given by fiber products.
* `GrpObj G` makes `G` a group object over the base. `ModObj G X` is a left
  action of that group object on `X`.
* Invariance means agreement after composing the action map and the second
  projection with the candidate invariant map. The quotient map has the
  quotient topology and gives unique factorizations in `Over S`.
* This answers part (a) for all actions. The question asks which conditions
  are needed for the quotient to exist, and freeness and proper
  discontinuity are unnecessary for this existence claim.
-/

open CategoryTheory CategoryTheory.CartesianMonoidalCategory Topology

namespace OMA.S_mo_446351

theorem main :
    ∀ (S : TopCat),
    letI := Over.cartesianMonoidalCategory S
    ∀ (G X : Over S) [GrpObj G] [ModObj G X],
      ∃ (Q : Over S) (q : X ⟶ Q),
        IsQuotientMap q.left ∧
        ModObj.smul (M := G) (X := X) ≫ q = snd G X ≫ q ∧
        ∀ (Y : Over S) (f : X ⟶ Y),
          ModObj.smul (M := G) (X := X) ≫ f = snd G X ≫ f →
          ∃! d : Q ⟶ Y, q ≫ d = f := by
  sorry

end OMA.S_mo_446351
