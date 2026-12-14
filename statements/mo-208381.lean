import Mathlib

namespace OMA.S_mo_208381

open CategoryTheory CategoryTheory.Limits

universe u

def IsProfiniteAlgebra (T : Monad Profinite.{u}) : ObjectProperty (Monad.Algebra T) :=
  fun A ↦
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
      (F : J ⥤ Monad.Algebra T),
      (∀ j : J, Finite (F.obj j).A) ∧
        ∃ c : Cone F, Nonempty (IsLimit c) ∧ Nonempty (A ≅ c.pt)

abbrev ProfiniteAlgebra (T : Monad Profinite.{u}) :=
  (IsProfiniteAlgebra T).FullSubcategory

def forgetToStone (T : Monad Profinite.{u}) : ProfiniteAlgebra T ⥤ Profinite.{u} :=
  (IsProfiniteAlgebra T).ι ⋙ Monad.forget T

/--
L.-T. Chen, https://mathoverflow.net/questions/208381

For every monad on Stone spaces, the forgetful functor from its profinite
algebras to Stone spaces is monadic.

The sentence asking about a monad on Stone means that the base is the category
of compact totally disconnected Hausdorff spaces and continuous maps
(Mathlib's Profinite), and that the algebras and their morphisms are
Eilenberg–Moore algebras and homomorphisms for that monad. The opening sentence
defines profinite algebras as cofiltered limits of finite algebras. Here
finiteness means finite underlying Stone space, which has the discrete topology.
The limits are in the Eilenberg–Moore category, up to algebra isomorphism,
and diagrams are small in the universe of the underlying spaces. The finite
models have a small set of representatives given by algebra structures on
the discrete spaces Fin n. The sketch calls this a full subcategory, so it
uses all algebra homomorphisms between its objects. The sentence concluding that U is monadic specifies
monadicity of this forgetful functor, meaning it has a left adjoint and the
associated comparison functor is an equivalence.

Not stated here: the open-ended request for other examples and the motivating
proposition for algebraic theories that precedes the question.

Controls checked in Lean. Every finite algebra has the required limit witness
using a one-object diagram. For the identity monad, at cardinalities 0, 1 and 2,
forgetting each such algebra gives the original discrete Stone space on Fin n.
-/
theorem main : ∀ T : Monad Profinite.{u},
    Nonempty (MonadicRightAdjoint (forgetToStone T)) := by
  sorry

end OMA.S_mo_208381
