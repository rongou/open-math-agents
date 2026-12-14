import Mathlib

namespace OMA.S_mo_468866

open AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

universe u

abbrev EuclideanModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev homology (k : ℕ) (A : ModuleCat.{u} ℤ) (X : TopCat.{u}) :=
  (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj A).obj X)

noncomputable def reduceCoefficients (p k : ℕ) (X : TopCat.{u}) :
    homology k (ModuleCat.of ℤ (ULift.{u} ℤ)) X ⟶
      homology k (ModuleCat.of ℤ (ULift.{u} (ZMod p))) X :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) k).map
    (ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
      { toFun := fun x => ULift.up (x.down : ZMod p)
        map_zero' := by
          apply ULift.ext
          change ((0 : ℤ) : ZMod p) = 0
          exact Int.cast_zero
        map_add' := by
          intro x y
          apply ULift.ext
          change ((x.down + y.down : ℤ) : ZMod p) = (x.down : ZMod p) + (y.down : ZMod p)
          exact Int.cast_add x.down y.down }))).app X

/--
https://mathoverflow.net/questions/468866
Asked by Crash Bandicoot.

For every integer modulus p greater than two, is every degree-k singular
homology class with coefficients in ℤ/pℤ the pushforward of the fundamental
class of a connected, closed, orientable smooth k-manifold?

The first paragraph specifies the source manifold and the equation
α = i_*[Y]. Here closed means compact without boundary. On a connected
closed orientable manifold a choice of integral fundamental class is
equivalently a generator of its infinite cyclic top integral homology.
We encode the generator as the image of 1 under an additive isomorphism
from ℤ and reduce it along ℤ → ℤ/pℤ.
The final edit specifies smooth maps, so the target is a smooth manifold
and the pushforward is the singular homology map of the underlying
continuous map. Both manifolds use the usual Hausdorff, second-countable,
finite-dimensional real manifold convention, with charts modeled on
Euclidean space. The modulus ranges over all integers greater than two,
as in the final question, using their equivalent positive natural numbers.

Not stated here: the follow-up about restricting to even moduli is a
separate restriction of the question in the post.

For p = 3 and p = 4, compare the degree-two cellular homology of the
connected smooth lens space L(p,1) over ℤ and over ℤ/pℤ. The degree-three
boundary is zero and the degree-two boundary is multiplication by p, so
the groups are zero and ℤ/pℤ, respectively. Enumerating residue classes
gave kernel sizes 3 and 4 and image size 1 in both cases, in agreement
with these mod-p calculations. Every pushforward of a reduced integral
fundamental class is therefore zero in degree two. The cellular
differentials are those in Hatcher, Algebraic Topology, Example 2.43.
https://pi.math.cornell.edu/~hatcher/AT/AT..pdf#page=153
-/
theorem main :
    ∀ (p : ℕ), 2 < p → ∀ (k n : ℕ)
    (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanModel n) X] [IsManifold (𝓘(ℝ, EuclideanModel n)) ∞ X]
    (α : homology k (ModuleCat.of ℤ (ULift.{u} (ZMod p))) (TopCat.of X)),
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : SecondCountableTopology Y) (_ : ChartedSpace (EuclideanModel k) Y)
      (_ : IsManifold (𝓘(ℝ, EuclideanModel k)) ∞ Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (f : Y → X)
      (hf : ContMDiff (𝓘(ℝ, EuclideanModel k)) (𝓘(ℝ, EuclideanModel n)) ∞ f)
      (orientation : ℤ ≃+ homology k (ModuleCat.of ℤ (ULift.{u} ℤ)) (TopCat.of Y)),
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod p)))).map
        (TopCat.ofHom ⟨f, hf.continuous⟩))
        (reduceCoefficients p k (TopCat.of Y) (orientation 1)) = α := by
  sorry

end OMA.S_mo_468866
