import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Overcategory of a terminal object and pullbacks over a terminal object as binary products

Source: https://mathoverflow.net/questions/422140, question body ("Recall that a morphism
$f : X \to Y$ in a category $\mathcal{C}$ with pullbacks is called exponentiable if the
pullback functor $f^\ast : \mathcal{C}/Y \to \mathcal{C}/X$ has a right adjoint. If $Y$ is
a terminal object, this is equivalent to the existence of exponential objects $[X, -]$.").

We formalize the two categorical facts identifying the `Y = T` (terminal) case with binary
products:
1. For any category `C` and terminal object `T` (`Limits.IsTerminal T`), the slice category
   `Over T` is equivalent to `C` (`Nonempty (Over T ≌ C)`).
2. When `C` has binary products (`Limits.HasBinaryProducts C`), for any objects `X, Y : C`
   and morphisms `f : X ⟶ T`, `g : Y ⟶ T`, the binary product `X ⨯ Y` with its projections
   forms a pullback square over `T` (`IsPullback Limits.prod.fst Limits.prod.snd f g`).

Credit: @yhay81

Not stated here: the main algebraic-geometry question characterizing exponentiable morphisms
of schemes.
-/

namespace OMA.S_mo_422140

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type) [Category.{0} C] (T : C),
      IsTerminal T →
        Nonempty (Over T ≌ C) ∧
        ([HasBinaryProducts C] →
          ∀ (X Y : C) (f : X ⟶ T) (g : Y ⟶ T),
            IsPullback (Limits.prod.fst (X := X) (Y := Y))
              (Limits.prod.snd (X := X) (Y := Y)) f g) := by
  sorry

end OMA.S_mo_422140
