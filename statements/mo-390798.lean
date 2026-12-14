import Mathlib

/-!
# The acyclic cofibration step in the covariant equivalence argument

https://mathoverflow.net/questions/390798

The question asks why the pushout and coproduct step in HTT 2.1.4.6
preserves the relevant equivalence. The pushout of an acyclic cofibration
in any model category is an acyclic cofibration. In particular, taking
the coproduct of the map with an identity is such a pushout. In HTT,
the map of cones over the base is a pushout of an inner horn inclusion,
which is an acyclic cofibration in the Joyal model structure.
-/

namespace OMA.S_mo_390798

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

theorem main :
    ∀ (C : Type*) [Category C] [ModelCategory C],
      (∀ {A B A' B' : C} {i : A ⟶ B} {a : A ⟶ A'} {j : A' ⟶ B'} {b : B ⟶ B'},
        IsPushout a i j b → trivialCofibrations C i → trivialCofibrations C j) ∧
      (∀ {A B : C} (i : A ⟶ B) (X : C),
        trivialCofibrations C i → trivialCofibrations C (coprod.map i (𝟙 X))) := by
  sorry

end OMA.S_mo_390798
