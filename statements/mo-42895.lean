import Mathlib

namespace OMA.S_mo_42895

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

abbrev MapsOver {S T X : Scheme.{u}} (t : T ⟶ S) (x : X ⟶ S) :=
  { f : T ⟶ X // f ≫ x = t }

noncomputable def restrictMaps {S V Y X : Scheme.{u}} (v : V ⟶ S)
    (y : Y ⟶ S) (x : X ⟶ S) :
    MapsOver y x → MapsOver (pullback.fst y v ≫ y) x :=
  fun f => ⟨pullback.fst y v ≫ f.val, by rw [Category.assoc, f.property]⟩

noncomputable abbrev closedPoint (R : Type u) [CommRing R] [IsLocalRing R] :
    Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/--
David Holmes, https://mathoverflow.net/questions/42895

For a Henselian local scheme S, a smooth S-scheme X, and a smooth morphism
Y → X whose composite Y → S is proper, does every S-morphism Y_v → X extend
to an S-morphism Y → X?

The opening sentence describes S as Henselian local with closed point v.
Accordingly S is the spectrum of a Henselian local ring R, and v is the
spectrum of its residue field. The notation Y_v denotes the pullback along
v → S. The question specifies that all maps are S-maps, so the restriction
uses precomposition with the projection Y_v → Y on morphisms over S.
Holmes's follow-up comment confirms both the direction X(Y) → X(Y_v) and
the properness assumption on Y → S from his edit.

The introductory surjectivity on S-points is background. The statement uses
the general Henselian local base in the question, including the p-adic bases
singled out there.

For the elliptic-curve case suggested by BCnrd, a numerical check on
y² = x³ − x + 1 over the 5-adic integers gave discriminant −368, nonzero
modulo 5, and j-invariant −6912/23, a nonintegral rational number. Counting
the affine points for x = 0, 1, 2, 3, 4 gave 2, 2, 0, 1, 2, respectively,
for eight points including infinity. The residual Frobenius has degree 5,
which is outside the square degrees of nonzero multiplication maps.
-/
theorem main : ∀ (R : Type u) [CommRing R] [HenselianLocalRing R] (X Y : Scheme.{u})
    (x : X ⟶ Spec (CommRingCat.of R)) (y : Y ⟶ X)
    [Smooth x] [Smooth y] [IsProper (y ≫ x)],
    Function.Surjective (restrictMaps (closedPoint R) (y ≫ x) x) := by
  sorry

end OMA.S_mo_42895

