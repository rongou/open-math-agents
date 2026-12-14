import Mathlib

/-!
# Punctured neighbourhood of quotient singularity is not simply connected?

Source https://mathoverflow.net/questions/481251, asked by Dave.

Let X be an irreducible normal variety over an algebraically closed field of characteristic
zero. If its unique singular point p is a quotient singularity, must the entire open
complement of p fail to be simply connected?

The opening sentence specifies a variety over k. We use the convention of an integral
separated scheme of finite type over k, with normality expressed by integrally closed
local rings. The next sentence makes p the unique singular point. We require that the
underlying set of the smooth locus be the complement of the singleton p.

The quotient-singularity paragraph gives an étale neighbourhood of the form W/F with W
smooth and F finite. We represent it by the spectrum of the invariant coordinate ring of
a smooth affine variety, with an étale k-morphism to X and a point above p. This affine
description allows arbitrary smooth affine W. Restricting a finite group quotient to an
affine open around the chosen point makes its inverse image affine since the quotient map
is finite. Over the given field, the residue fields at the two points of the étale
neighbourhood are k.

We use étale simple connectedness because the first sentence allows an arbitrary
algebraically closed field of characteristic zero. For the connected complement this
means that every connected finite étale cover is an isomorphism.

Not stated here: The punctured étale neighbourhood is background for the question about
the entire complement. The final paragraph gives the motivating affine homogeneous case
and explicitly leaves its additional assumptions out of the general question.

Jason Starr gives the projective quadric cone as a counterexample in
https://mathoverflow.net/questions/481251#comment1253068_481251.

Controls for that example. On the affine chart at the vertex, we checked all 45 monomials
in two variables of total degree at most eight, comparing invariance under simultaneous
sign change with unique representation as a monomial in x², xy, y² with exponent of xy
at most one. We checked 49 integer pairs for the quotient relation and for vanishing of
its gradient exactly at the origin among those pairs. We also checked 12 rational pairs
on the overlap of the two charts of the vertex complement, comparing projective rescaling
with the line bundle transition (a, b) ↦ (1/a, b/a²).
-/

namespace OMA.S_mo_481251

open AlgebraicGeometry CategoryTheory

universe u

/-- The functions fixed by all elements of a finite group acting by algebra automorphisms. -/
def invariantSubalgebra {k A F : Type u} [Field k] [CommRing A] [Algebra k A]
    [Group F] (action : F →* (A ≃ₐ[k] A)) : Subalgebra k A where
  carrier := {a | ∀ g : F, action g a = a}
  zero_mem' g := map_zero (action g)
  one_mem' g := map_one (action g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  mul_mem' ha hb g := by rw [map_mul, ha g, hb g]
  algebraMap_mem' c g := (action g).commutes c

/-- The structure morphism of the spectrum of a k-algebra. -/
noncomputable def affineStructureMap (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

/-- A pointed étale neighbourhood presented as a finite group quotient. -/
def HasQuotientNeighbourhood {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (p : X) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : IsDomain A)
    (F : Type u) (_ : Group F) (_ : Finite F) (action : F →* (A ≃ₐ[k] A)),
    Smooth (affineStructureMap k A) ∧
    ∃ (f : Spec (CommRingCat.of (invariantSubalgebra action)) ⟶ X),
      Etale f ∧ f ≫ s = affineStructureMap k (invariantSubalgebra action) ∧
        ∃ q : Spec (CommRingCat.of (invariantSubalgebra action)), f q = p

/-- On a connected scheme, every connected finite étale cover is trivial. -/
def EtaleSimplyConnected (Y : Scheme.{u}) : Prop :=
  ∀ (T : Scheme.{u}) (f : T ⟶ Y), ConnectedSpace T → IsFinite f → Etale f → IsIso f

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (p : X) (uniqueSingularity : (s.smoothLocus : Set X) = ({p} : Set X)ᶜ)
    (quotientSingularity : HasQuotientNeighbourhood s p),
    ¬ EtaleSimplyConnected (s.smoothLocus : Scheme.{u}) := by
  sorry

end OMA.S_mo_481251
