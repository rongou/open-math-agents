import Mathlib

/-!
# Inverse limits of finite unramified covers

https://mathoverflow.net/questions/15277

For a cofiltered system of finite surjective unramified morphisms over a
scheme, its limit is formally unramified. A point of the limit is unramified
precisely when, over some affine open neighborhood at a finite stage, the
projection from its entire inverse image is a closed immersion. On this
affine chart all functions on the limit already come from one stage.

The spectra of the finite subextensions of the algebraic closure of the
two-element field give a system of finite étale covers. Its limit has a single
point, just like the base, but the residue extension has infinite degree and
the map is nowhere unramified. Its infinitesimal lifting uniqueness persists.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_15277

universe u

/-- Unramified in the locally finite type convention, on a neighborhood of a point. -/
def UnramifiedAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ FormallyUnramified (U.ι ≫ f) ∧ LocallyOfFiniteType (U.ι ≫ f)

/-- The limit is already cut out as a closed subscheme of an affine open at one stage. -/
def FromFiniteStage {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}}
    (c : Cone D) (x : c.pt) : Prop :=
  ∃ (i : I) (V : (D.obj i).Opens), IsAffineOpen V ∧ c.π.app i x ∈ V ∧
    IsClosedImmersion ((c.π.app i).resLE V (c.π.app i ⁻¹ᵁ V) le_rfl)

abbrev BaseRing := ZMod 2

abbrev ClosureRing := AlgebraicClosure BaseRing

noncomputable def closureMap : Spec (.of ClosureRing) ⟶ Spec (.of BaseRing) :=
  Spec.map (CommRingCat.ofHom (algebraMap BaseRing ClosureRing))

/-- The pointwise criterion, infinitesimal uniqueness, and a finite étale example. -/
theorem main :
    (∀ {I : Type u} [Category.{u} I] [IsCofiltered I] {S : Scheme.{u}}
      {D : I ⥤ Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) (c : Cone D)
      (_ : IsLimit c) (f : c.pt ⟶ S) (_ : ∀ i, c.π.app i ≫ t.app i = f)
      (_ : ∀ i, IsFinite (t.app i) ∧ FormallyUnramified (t.app i) ∧
        Function.Surjective (t.app i)),
      FormallyUnramified f ∧
      (∀ x : c.pt, (f.stalkMap x).hom.FormallyUnramified) ∧
      (∀ x : c.pt, UnramifiedAt f x ↔ FromFiniteStage c x)) ∧
    (∃ (I : Type) (_ : Category.{0} I) (_ : IsCofiltered I)
      (D : I ⥤ Scheme) (t : D ⟶ (Functor.const I).obj (Spec (.of BaseRing)))
      (c : Cone D) (e : c.pt = Spec (.of ClosureRing)), Nonempty (IsLimit c) ∧
      (∀ i, c.π.app i ≫ t.app i = eqToHom e ≫ closureMap) ∧
      (∀ i, IsFinite (t.app i) ∧ Etale (t.app i) ∧ Function.Surjective (t.app i)) ∧
      Function.Bijective closureMap ∧
      FormallyUnramified closureMap ∧ ¬ Module.Finite BaseRing ClosureRing ∧
      (∀ x : Spec (.of ClosureRing), ¬ UnramifiedAt closureMap x)) := by
  sorry

end OMA.S_mo_15277
