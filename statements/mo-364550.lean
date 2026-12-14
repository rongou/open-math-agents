import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.EpiMono

/-!
# An epimorphism with a left inverse is an isomorphism

Source: https://mathoverflow.net/questions/364550 (comment 3: there is a morphism
f : A -> U such that id_U = f o a, hence a is an isomorphism).

In any small category `C`, a morphism `a : U ⟶ A` that is both an epimorphism (`Epi a`)
and a split monomorphism (there exists `f : A ⟶ U` with `a ≫ f = 𝟙 U`) is an isomorphism
with inverse `f`.

Credit: @yhay81

Not stated here: log Calabi-Yau varieties or the quasi-Albanese morphism.
-/

open CategoryTheory

namespace OMA.S_mo_364550

theorem main :
    ∀ (C : Type) [SmallCategory C] (U A : C) (a : U ⟶ A) (f : A ⟶ U),
      Epi a → a ≫ f = 𝟙 U → IsIso a ∧ f ≫ a = 𝟙 A := by
  sorry

end OMA.S_mo_364550
