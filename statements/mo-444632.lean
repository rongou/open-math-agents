import Mathlib

namespace OMA.S_mo_444632

open CategoryTheory CategoryTheory.Limits

/--
Answer to MO-444632 ("Formal properties of limits of ∞-categories"):
Given a diagram of categories `D i` with transition functors `T f : D i ⥤ D j`,
a category `C` with limits of shape `J`, and functors `F i : C ⥤ D i` compatible
with `T` that admit right adjoints `G i : D i ⥤ C`, any compatible family of
objects `M i : D i` with transition isomorphisms `φ f : (T f).obj (M i) ≅ M j`
whose induced diagram `diag : J ⥤ C` has `diag.obj i = (G i).obj (M i)` and
`diag.map f` given by the adjunct of `(compat f).inv ≫ T f (counit_i) ≫ φ f`
satisfies the right-adjoint universal property: compatible families of morphisms
`α i : (F i).obj X ⟶ M i` are in bijection with morphisms `X ⟶ limit diag`.
-/
theorem main :
    ∀ (J : Type) [Category.{0} J]
      (C : Type) [Category.{0} C] [HasLimitsOfShape J C]
      (D : J → Type) [∀ i, Category.{0} (D i)]
      (T : ∀ {i j : J}, (i ⟶ j) → (D i ⥤ D j))
      (F : ∀ i, C ⥤ D i)
      (G : ∀ i, D i ⥤ C)
      (adj : ∀ i, F i ⊣ G i)
      (compat : ∀ {i j : J} (f : i ⟶ j), F i ⋙ T f ≅ F j)
      (M : ∀ i, D i)
      (φ : ∀ {i j : J} (f : i ⟶ j), (T f).obj (M i) ≅ M j)
      (diag : J ⥤ C)
      (hobj : ∀ i, diag.obj i = (G i).obj (M i))
      (_ : ∀ {i j : J} (f : i ⟶ j),
        eqToHom (hobj i).symm ≫ diag.map f ≫ eqToHom (hobj j) =
          (adj j).homEquiv ((G i).obj (M i)) (M j)
            ((compat f).inv.app ((G i).obj (M i)) ≫
              (T f).map ((adj i).counit.app (M i)) ≫ (φ f).hom))
      (X : C),
      Nonempty
        ({ α : ∀ i, (F i).obj X ⟶ M i //
            ∀ {i j : J} (f : i ⟶ j),
              (T f).map (α i) ≫ (φ f).hom = (compat f).hom.app X ≫ α j } ≃
          (X ⟶ limit diag)) := by
  sorry

end OMA.S_mo_444632
