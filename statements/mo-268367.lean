import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Algebras on representable presheaves for an extended monad

Source: https://mathoverflow.net/questions/268367 (question body).

Given a monad `T` on a category `C` and a monad `T_hat` on the presheaf category `Cᵒᵖ ⥤ Type`
extending `T` along the Yoneda embedding `y : C ⥤ (Cᵒᵖ ⥤ Type)` via a monad-compatible natural
isomorphism `e : T ⋙ y ≅ y ⋙ T_hat`, the question states that `T`-algebras embed into
`T_hat`-algebras via Yoneda, meaning that a `T_hat`-algebra structure on a representable presheaf
`y A` corresponds uniquely to a `T`-algebra structure `a : T A ⟶ A` on `A` via `e.inv.app A ≫ y.map a`.

This formalization states this canonical bijection (`Function.Bijective`) between `T`-algebra
structures on `A` and `T_hat`-algebra structures on `yoneda.obj A` for any small category `C`.

Credit: @yhay81

Not stated here: the main question on generation properties of `T`-Alg inside `T_hat`-Alg,
`V`-enriched categories, and the specific `Cat`/prederivator example.
-/

namespace OMA.S_mo_268367

open CategoryTheory

/-- The type of `T`-algebra structures on an object `A` of a category `C`. -/
def AlgStruct {C : Type} [SmallCategory C] (T : Monad C) (A : C) : Type :=
  {a : T.obj A ⟶ A // T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a}

/-- The type of `T_hat`-algebra structures on a presheaf `F : Cᵒᵖ ⥤ Type`. -/
def PresheafAlgStruct {C : Type} [SmallCategory C] (T_hat : Monad (Cᵒᵖ ⥤ Type))
    (F : Cᵒᵖ ⥤ Type) : Type :=
  {α : T_hat.obj F ⟶ F // T_hat.η.app F ≫ α = 𝟙 F ∧ T_hat.μ.app F ≫ α = T_hat.map α ≫ α}

/-- For a monad `T` on a small category `C` and a monad `T_hat` on `Cᵒᵖ ⥤ Type` extending `T`
along `yoneda` via a natural isomorphism `e : T.toFunctor ⋙ yoneda ≅ yoneda ⋙ T_hat.toFunctor`
compatible with `η` and `μ`, every `T_hat`-algebra structure on `yoneda.obj A` arises uniquely
from a `T`-algebra structure on `A` via `a ↦ e.inv.app A ≫ yoneda.map a`. -/
theorem main :
    ∀ {C : Type} [SmallCategory C] (T : Monad C) (T_hat : Monad (Cᵒᵖ ⥤ Type))
      (e : T.toFunctor ⋙ yoneda ≅ yoneda ⋙ T_hat.toFunctor),
      (∀ A : C, yoneda.map (T.η.app A) ≫ e.hom.app A = T_hat.η.app (yoneda.obj A)) →
      (∀ A : C, yoneda.map (T.μ.app A) ≫ e.hom.app A =
        e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A)) →
      ∀ A : C,
        (∀ a : AlgStruct T A,
          T_hat.η.app (yoneda.obj A) ≫ (e.inv.app A ≫ yoneda.map a.1) = 𝟙 (yoneda.obj A) ∧
          T_hat.μ.app (yoneda.obj A) ≫ (e.inv.app A ≫ yoneda.map a.1) =
            T_hat.map (e.inv.app A ≫ yoneda.map a.1) ≫ (e.inv.app A ≫ yoneda.map a.1)) ∧
        (∀ α : PresheafAlgStruct T_hat (yoneda.obj A),
          ∃! a : AlgStruct T A, α.1 = e.inv.app A ≫ yoneda.map a.1) := by
  sorry

end OMA.S_mo_268367
