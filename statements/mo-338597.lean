import Mathlib

/-!
# Isomorphism in fibers and flatness

Source: https://mathoverflow.net/questions/338597
Credit: @bufoproover

Let `A` be a commutative local Noetherian ring with residue field `k`.
Let `X` and `Y` be reduced affine varieties over `k`, using the convention
that a variety is nonempty and irreducible as well as reduced and of finite
type. Let `f : X ⟶ Y` be a finite morphism over `k` that is an isomorphism
over a dense open of `Y`, in the sense that its restriction to the full
inverse image of that open is an isomorphism.

Let `X_A` and `Y_A` be flat schemes over `Spec A`, and let
`f_A : X_A ⟶ Y_A` be finite over `Spec A`. The special fibers are taken
along `Spec k ⟶ Spec A` and are identified with `X` and `Y` so that the
induced morphism is `f`. Affineness is assumed for the special fibers,
not for the total spaces. Neither total space is assumed locally
Noetherian or of finite type over `A`.

Does `f_A` carry a nonempty open `U₁` of `X_A` isomorphically onto a
nonempty open `U₂` of `Y_A`? Can the opens be chosen dense? If not in
general, is this true when `A` is Artinian? The isomorphism of the open
subschemes must be induced by `f_A`, but `U₁` need not be the entire
inverse image of `U₂`.

The density flags distinguish three versions: no density requirement,
density of `U₂` alone, and density of both opens in their respective
total spaces. The statement records a negative answer in general and an
affirmative answer over Artinian bases in each version.
-/

namespace OMA.S_mo_338597

open CategoryTheory AlgebraicGeometry

def LiftsOpenIsomorphism (A : Type*) [CommRing A] [IsLocalRing A]
    (denseSource denseTarget : Bool) : Prop :=
  let S := Spec (CommRingCat.of A)
  let K := Spec (CommRingCat.of (IsLocalRing.ResidueField A))
  let s : K ⟶ S := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  ∀ (X Y X_A Y_A : Scheme) (f : X ⟶ Y) (f_A : X_A ⟶ Y_A)
    (pX : X_A ⟶ S) (pY : Y_A ⟶ S)
    (iX : X ⟶ X_A) (iY : Y ⟶ Y_A) (qX : X ⟶ K) (qY : Y ⟶ K),
    IsAffine X → IsAffine Y →
    AlgebraicGeometry.IsIntegral X → AlgebraicGeometry.IsIntegral Y →
    LocallyOfFiniteType qX → LocallyOfFiniteType qY →
    AlgebraicGeometry.IsFinite f →
    (∃ V : Y.Opens, Dense (V : Set Y) ∧ IsIso (morphismRestrict f V)) →
    Flat pX → Flat pY → AlgebraicGeometry.IsFinite f_A →
    f_A ≫ pY = pX →
    IsPullback iX qX pX s → IsPullback iY qY pY s →
    f ≫ iY = iX ≫ f_A → f ≫ qY = qX →
    ∃ (U₁ : X_A.Opens) (U₂ : Y_A.Opens),
      (U₁ : Set X_A).Nonempty ∧ (U₂ : Set Y_A).Nonempty ∧
      (denseSource = true → Dense (U₁ : Set X_A)) ∧
      (denseTarget = true → Dense (U₂ : Set Y_A)) ∧
      ∃ e : U₁.toScheme ≅ U₂.toScheme, e.hom ≫ U₂.ι = U₁.ι ≫ f_A

theorem main :
    ∀ (denseSource denseTarget : Bool),
      (denseSource = true → denseTarget = true) →
      (¬ (∀ (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
        LiftsOpenIsomorphism A denseSource denseTarget)) ∧
      (∀ (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
        [IsArtinianRing A], LiftsOpenIsomorphism A denseSource denseTarget) := by
  sorry

end OMA.S_mo_338597
