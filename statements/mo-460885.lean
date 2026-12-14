import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Right adjoint of a monoidal functor is lax monoidal and preserves monoid objects

Source: https://mathoverflow.net/questions/460885 (comment by Maxime Ramzi on the unanswered
question).

Explaining why $\operatorname{coev}(k)$ acquires an algebra structure via the right adjoint of
a monoidal functor, the comment notes: "Since $\operatorname{coev}$ is monoidal, its right
adjoint is lax monoidal, and so sends $\operatorname{coev}(k)$ to an algebra."

Here `C` and `D` are monoidal categories, `adj : L ⊣ R` is an adjunction with `L : C ⥤ D`
strong monoidal (`[L.Monoidal]`), and we state that:
1. `R` admits a lax monoidal structure (`Nonempty R.LaxMonoidal`);
2. for every monoid object `X : D` (`[MonObj X]`), `R.obj X` admits a monoid object structure
   (`Nonempty (MonObj (R.obj X))`);
3. in particular, `R.obj (L.obj (𝟙_ C))` admits a monoid object structure
   (`Nonempty (MonObj (R.obj (L.obj (𝟙_ C))))`).

Credit: @yhay81

Not stated here: dualizable DG categories, $\operatorname{DGCat}_k$, Tannakian reconstruction,
or the module category over the resulting algebra.
-/

namespace OMA.S_mo_460885

open CategoryTheory MonoidalCategory

/-- If `adj : L ⊣ R` is an adjunction between monoidal categories and `L` is monoidal, then
`R` admits a lax monoidal structure, maps every monoid object `X : D` to a monoid object
`R.obj X`, and in particular endows `R.obj (L.obj (𝟙_ C))` with a monoid object structure. -/
theorem main :
    ∀ {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
      {L : C ⥤ D} {R : D ⥤ C} (_ : L ⊣ R) [L.Monoidal],
      Nonempty R.LaxMonoidal ∧
      (∀ (X : D) [MonObj X], Nonempty (MonObj (R.obj X))) ∧
      Nonempty (MonObj (R.obj (L.obj (𝟙_ C)))) := by
  sorry

end OMA.S_mo_460885
