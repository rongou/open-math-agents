import Mathlib

namespace OMA.S_mo_511248

open scoped Manifold ContDiff

instance realMinSmoothnessLeInfty : ENat.LEInfty (minSmoothness ℝ 3) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  infer_instance

/-- A Lie algebra is reductive when its solvable radical equals its center. -/
def IsReductive (L : Type*) [LieRing L] [LieAlgebra ℝ L] : Prop :=
  LieAlgebra.radical ℝ L = LieAlgebra.center ℝ L

/--
Alf Onshuus asks whether a surjective homomorphism of semisimple Lie groups
maps the center of its domain onto the center of its codomain, even for
reductive Lie groups. https://mathoverflow.net/questions/511248

The body asks about Lie groups and uses their Lie algebras. We use the usual
finite-dimensional, Hausdorff, second-countable real smooth Lie groups, with
a smooth homomorphism as in the asker's use of its differential. The title
includes the reductive case, interpreted at the Lie algebra level as in the
asker's comment on splitting the kernel of the differential. In finite
dimension over the reals this means that the solvable radical is the center,
and includes the semisimple case.

We use the connected Lie group convention. The asker's comment says that
the connected subgroup corresponding to the complementary ideal surjects
onto the target. Kenta Suzuki's comment uses the product of simple factors
description of the adjoint group of the source.
https://mathoverflow.net/questions/511248#comment1333144_511248
https://mathoverflow.net/questions/511248#comment1333148_511248

Controls. For the covering SU(2) → SO(3), the center {±1} maps to the
trivial center. For the circle cubing map, both centers are the full circles.
Enumerating the twelfth roots in the source and the fourth roots in the
target gives all four target roots as images of central source elements.
Enumerating the order-eight dihedral group and its quotient by the center
gives center-image size one and target-center size four. Taking the product
of this quotient map with the identity on SU(2) gives the same strict
containment with nonzero semisimple Lie algebras when disconnected groups
are allowed.

Not stated here: the request for references is bibliographic.
-/
theorem main :
    ∀ (d e : ℕ)
      (G H : Type*) [Group G] [Group H]
      [TopologicalSpace G] [TopologicalSpace H] [T2Space G] [T2Space H]
      [SecondCountableTopology G] [SecondCountableTopology H]
      [ConnectedSpace G] [ConnectedSpace H]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
      [ChartedSpace (EuclideanSpace ℝ (Fin e)) H]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ H]
      (hG : IsReductive (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) G))
      (hH : IsReductive (GroupLieAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) H))
      (f : G →* H)
      (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, EuclideanSpace ℝ (Fin e)) ∞ f)
      (hsurj : Function.Surjective f),
      (Subgroup.center G).map f = Subgroup.center H := by
  sorry

end OMA.S_mo_511248
