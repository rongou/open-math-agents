import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Symmetric monoidal structure on categorical nerves

Source: https://mathoverflow.net/questions/401697

The question asks whether categorical nerve functors admit symmetric monoidal structures
with respect to the Cartesian product. At the 1-categorical level (from which the higher
categorical formulations follow), the nerve functor `nerveFunctor : Cat ⥤ SSet` is a right
adjoint, hence preserves all limits and in particular all finite Cartesian products. It
therefore canonically carries a symmetric (braided) monoidal functor structure with
respect to the Cartesian monoidal structures on `Cat` and `SSet`.

Credit: @yhay81
-/

namespace OMA.S_mo_401697

open CategoryTheory CategoryTheory.Limits

/-- The 1-categorical nerve functor `nerveFunctor : Cat.{0, 0} ⥤ SSet.{0}` preserves all
limits (in particular all finite Cartesian products) and admits a symmetric (braided)
monoidal functor structure with respect to the Cartesian monoidal structures on
`Cat.{0, 0}` and `SSet.{0}`. -/
theorem main :
    PreservesLimits nerveFunctor.{0, 0} ∧
    ∀ [CartesianMonoidalCategory Cat.{0, 0}],
      letI : BraidedCategory Cat.{0, 0} := .ofCartesianMonoidalCategory
      letI : BraidedCategory SSet.{0} := .ofCartesianMonoidalCategory
      Nonempty nerveFunctor.{0, 0}.Braided := by
  sorry

end OMA.S_mo_401697
