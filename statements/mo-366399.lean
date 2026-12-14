import Mathlib

/-!
# Effective descent of modules along commutative ring maps

Source: https://mathoverflow.net/questions/366399
The sole comment (https://mathoverflow.net/questions/366399#comment925363_366399)
points to the module interpretation and the purity criterion in
https://stacks.math.columbia.edu/tag/08WE (Mesablishvili).

We use the comonadic definition of effective descent. The comparison functor for
extension and restriction of scalars sends an A-module X to B ⊗ X with its
canonical coaction b ⊗ x ↦ b ⊗ (1 ⊗ x). Its target is the entire category of
coalgebras for this adjunction, including their compatible morphisms.

The regular monomorphism question refers to commutative rings. For the
topology question we give an exactness test along a single affine cover.
Faithful flatness allows exactness to be checked after pullback in both
directions. Even a split effective descent cover can destroy an injection.
This compares properties of cover maps, without asserting that different
classes of generators necessarily give different Grothendieck topologies.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace OMA.S_mo_366399

def PureMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module A X],
    Function.Injective (fun x : X => (1 : B) ⊗ₜ[A] x)

abbrev Effective (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  (Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A B))).IsEquivalence

theorem main :
    (∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B],
      (Effective A B ↔ PureMap A B) ∧
      (Module.FaithfullyFlat A B → Effective A B ∧
        ∀ (X Y Z : Type u) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
          [Module A X] [Module A Y] [Module A Z] (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z),
          Function.Exact (f.lTensor B) (g.lTensor B) ↔ Function.Exact f g)) ∧
    (∃ (f g : ℤ × ℤ →+* ZMod 2),
      IsRegularMono (CommRingCat.ofHom (algebraMap (f.eqLocus g) (ℤ × ℤ))) ∧
      ¬ Effective (f.eqLocus g) (ℤ × ℤ)) ∧
    Effective ℤ (ℤ × ZMod 2) ∧ ¬ Module.Flat ℤ (ℤ × ZMod 2) ∧
    (∃ f : ℤ →ₗ[ℤ] ℤ, Function.Injective f ∧
      ¬ Function.Injective (f.lTensor (ℤ × ZMod 2))) := by
  sorry

end OMA.S_mo_366399
