import Mathlib

/-!
# Symplectic manifolds as locally ringed spaces

Source: https://mathoverflow.net/questions/56833

The first question asks whether symplectic manifolds and symplectomorphisms admit a fully
faithful functor to locally ringed spaces which commutes with the forgetful functors to
topological spaces, up to natural isomorphism.

We state the necessary restriction to finite zero-dimensional symplectic manifolds.
Each finite discrete space has a unique smooth zero-dimensional structure and a unique
symplectic form: the zero form is closed and nondegenerate on zero tangent spaces.
Its symplectomorphisms are exactly the homeomorphisms. Thus the source of the restricted
problem is the full subcategory of the core of topological spaces on finite discrete spaces.
A disproof for this subcategory rules out the functor in the first question.
-/

namespace OMA.S_mo_56833

open AlgebraicGeometry CategoryTheory

universe u

def finiteDiscrete : ObjectProperty (Core TopCat.{u}) :=
  fun X => Finite X.of ∧ DiscreteTopology X.of

abbrev FiniteZeroSymp := finiteDiscrete.FullSubcategory

def underlying : FiniteZeroSymp.{u} ⥤ TopCat.{u} :=
  finiteDiscrete.ι ⋙ Core.inclusion TopCat.{u}

theorem main :
    ∃ F : FiniteZeroSymp.{u} ⥤ LocallyRingedSpace.{u},
      F.Full ∧ F.Faithful ∧ Nonempty (F ⋙ LocallyRingedSpace.forgetToTop ≅ underlying) := by
  sorry

end OMA.S_mo_56833
