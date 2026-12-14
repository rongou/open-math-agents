import Mathlib

namespace OMA.S_mo_68048

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

abbrev GroupScheme (S : Scheme.{u}) := Grp (Over S)

noncomputable abbrev baseChange {S T : Scheme.{u}} (f : T ⟶ S)
    (G : GroupScheme S) : GroupScheme T :=
  (Over.pullback f).mapGrp.obj G

noncomputable abbrev genericPoint (K : Type u) [Field K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (NumberField.RingOfIntegers K) K))

noncomputable abbrev residuePoint {K : Type u} [Field K] (v : Ideal (NumberField.RingOfIntegers K)) :
    Spec (CommRingCat.of (NumberField.RingOfIntegers K ⧸ v)) ⟶
      Spec (CommRingCat.of (NumberField.RingOfIntegers K)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk v))

def IsAbelianVariety {S : Scheme.{u}} (A : GroupScheme S) : Prop :=
  IsProper A.X.hom ∧ Smooth A.X.hom ∧ GeometricallyConnected A.X.hom ∧ IsCommMonObj A.X

noncomputable def IsNeronModel {S T : Scheme.{u}} (generic : T ⟶ S)
    (A : GroupScheme T) (N : GroupScheme S) : Prop :=
  Nonempty (baseChange generic N ≅ A) ∧
    Smooth N.X.hom ∧ IsSeparated N.X.hom ∧ QuasiCompact N.X.hom ∧
    ∀ Z : Over S, Smooth Z.hom →
      Function.Bijective (fun f : Z ⟶ N.X => (Over.pullback generic).map f)

abbrev Points {S : Scheme.{u}} (G : GroupScheme S) :=
  (𝟙_ (Over S)) ⟶ G.X

noncomputable abbrev pointsMap {S : Scheme.{u}} {G H : GroupScheme S} (f : G ⟶ H) :
    Points G →* Points H :=
  IsMonHom.monoidHom f.hom.hom (𝟙_ (Over S))

structure IsComponentSequence {S : Scheme.{u}} {G H Φ : GroupScheme S}
    (i : H ⟶ G) (q : G ⟶ Φ) : Prop where
  finite : IsFinite Φ.X.hom
  etale : Etale Φ.X.hom
  surjective : Surjective q.hom.hom.left
  isKernel : IsPullback i.hom.hom (toUnit H.X) q.hom.hom η[Φ.X]
  openImmersion : IsOpenImmersion i.hom.hom.left
  identityComponent :
    ∀ s : S, Set.range (⇑i.hom.hom.left) = connectedComponent ((η[G.X]).left s)

def pointsRange_eq_ker {S : Scheme.{u}} {G H Φ : GroupScheme S}
    {i : H ⟶ G} {q : G ⟶ Φ}
    (h : IsPullback i.hom.hom (toUnit H.X) q.hom.hom η[Φ.X]) :
    (pointsMap i).range = (pointsMap q).ker := by
  ext x
  change (∃ y : Points H, pointsMap i y = x) ↔ pointsMap q x = 1
  constructor
  · rintro ⟨y, rfl⟩
    change (y ≫ i.hom.hom) ≫ q.hom.hom = 1
    rw [Category.assoc, h.w, Hom.one_def, ← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  · intro hx
    change x ≫ q.hom.hom = 1 at hx
    rw [Hom.one_def] at hx
    obtain ⟨y, hy, _⟩ := h.exists_lift x _ hx
    exact ⟨y, hy⟩

/--
Stefan Keil asks at https://mathoverflow.net/questions/68048 whether the rational points of
the component group are canonically the quotient of the rational points of the special fiber
by the rational points of its identity component.

The opening sentence gives a number field, an abelian variety, and its Néron model.
An abelian variety is a smooth proper geometrically connected commutative group scheme.
The Néron model is smooth, separated, and of finite type over the ring of integers.
It has the indicated generic fiber and the unique extension property for maps from
smooth schemes. The finite prime in the second sentence is a maximal ideal of the ring
of integers, with residue field its quotient. The special fiber is pullback to that field.

The question gives the exact sequence of group schemes. Its component group is finite
étale, as in the introduction of Bosch and Liu at
https://www.math.u-bordeaux.fr/~qliu/articles/rational-neron.pdf.
The first map is the open immersion onto the connected component of the identity.
The quotient projection is surjective, and its kernel is the pullback along the identity
section. The displayed equality asks for the isomorphism induced by this projection on
rational points. The denominator is the image of the identity component on rational points,
viewed as a normal subgroup by the kernel condition.

Numerical checks over the rational field at 5 used two elliptic curves. For the good
reduction curve y² = x³ + x + 1, counting points over the residue field gives 9 points
including infinity, so the quotient has order 9 / 9 = 1. For y² + xy = x³ + 125, the
discriminant has valuation 3 and the node has two rational tangents. The split I₃ fiber
has three rational components with 4 smooth rational points each, so the quotient has
order 12 / 4 = 3, the number of rational components. For y² = x³ + 2x² + 125, the
discriminant again has valuation 3 and the two tangents are conjugate. The smooth locus of
the nodal cubic has 6 rational points including infinity. In this nonsplit I₃ fiber,
Frobenius acts by inversion on the three component classes and fixes only the identity.
The quotient order is 6 / 6 = 1, matching the order of the rational component group.
-/
theorem main : ∀ (K : Type u) [Field K] [NumberField K]
    (A : GroupScheme (Spec (CommRingCat.of K))) (_hA : IsAbelianVariety A)
    (N : GroupScheme (Spec (CommRingCat.of (NumberField.RingOfIntegers K))))
    (_hN : IsNeronModel (genericPoint K) A N)
    (v : Ideal (NumberField.RingOfIntegers K)) [v.IsMaximal]
    (H Φ : GroupScheme (Spec (CommRingCat.of (NumberField.RingOfIntegers K ⧸ v))))
    (i : H ⟶ baseChange (residuePoint v) N)
    (q : baseChange (residuePoint v) N ⟶ Φ)
    (hseq : IsComponentSequence i q),
    letI : (pointsMap i).range.Normal :=
      (pointsRange_eq_ker hseq.isKernel).symm ▸ inferInstanceAs (pointsMap q).ker.Normal
    ∃ e : (Points (baseChange (residuePoint v) N) ⧸ (pointsMap i).range) ≃* Points Φ,
      ∀ x : Points (baseChange (residuePoint v) N), e (QuotientGroup.mk x) = pointsMap q x := by
  sorry

end OMA.S_mo_68048
