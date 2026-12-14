import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Additivity and cyclicity of the categorical trace of dualizable objects

Source: https://mathoverflow.net/questions/356848 (question body and comment by the author on
the unanswered question).

In the question and comments, the author discusses traces of endomorphisms of dualizable
objects defined via $\mathrm{Tr}(f) = \mathrm{ev} \circ (f \otimes \mathrm{id}) \circ \mathrm{coev}$
(with braiding), highlighting two fundamental properties:
1. additivity on endomorphisms, $\mathrm{Tr}_X(f + g) = \mathrm{Tr}_X(f) + \mathrm{Tr}_X(g)$;
2. cyclicity, $\mathrm{Tr}_Y(g \circ f) = \mathrm{Tr}_X(f \circ g)$ for $f \colon X \to Y$ and
   $g \colon Y \to X$.

Here `C` is a preadditive symmetric monoidal category (`[Category C] [Preadditive C]
[MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]`), dualizable objects are
objects with a right dual `[HasRightDual X]`, and the categorical trace of `f : X ⟶ X` is
`catTrace f := η_ X (Xᘁ) ≫ f ▷ Xᘁ ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ) : 𝟙_ C ⟶ 𝟙_ C`.

Credit: @yhay81

Not stated here: topological Hochschild homology $\mathrm{THH}(A)$, Waldhausen $K$-theory,
the Dennis trace map for stable $\infty$-categories, or higher cyclic coherence conditions.
-/

namespace OMA.S_mo_356848

open CategoryTheory MonoidalCategory BraidedCategory

/-- The categorical trace of an endomorphism `f : X ⟶ X` of a dualizable object `[HasRightDual X]`
in a braided (in particular symmetric) monoidal category. -/
noncomputable def catTrace {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    {X : C} [HasRightDual X] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ) ≫ f ▷ (Xᘁ) ≫ (β_ X (Xᘁ)).hom ≫ ε_ X (Xᘁ)

/-- In any preadditive symmetric monoidal category, the categorical trace on dualizable objects
is additive (`catTrace (f + g) = catTrace f + catTrace g`) and cyclic
(`catTrace (f ≫ g) = catTrace (g ≫ f)`). -/
theorem main :
    ∀ {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [SymmetricCategory C]
      [MonoidalPreadditive C],
      (∀ {X : C} [HasRightDual X] (f g : X ⟶ X),
        catTrace (f + g) = catTrace f + catTrace g) ∧
      (∀ {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) (g : Y ⟶ X),
        catTrace (f ≫ g) = catTrace (g ≫ f)) := by
  sorry

end OMA.S_mo_356848
