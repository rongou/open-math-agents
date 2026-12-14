import Mathlib

/-!
# Bijective to algebraic space implies isomorphism

Source: https://mathoverflow.net/questions/394045
Asked by Kim. Credit: @evnsnclr

For a smooth irreducible complex variety X and a smooth proper complex algebraic
space Y, is a morphism from X to Y that is bijective on complex points an
isomorphism?

The first sentence is read with variety meaning a separated scheme of finite
type over Spec ℂ. Smoothness ensures reducedness, and irreducibility is required
explicitly. The smooth proper algebraic space in the same sentence is modeled
as an étale sheaf with a smooth quasi-compact scheme atlas. The atlas is
representable, étale and surjective. The closed immersion condition on the
atlas relation expresses separatedness. The atlas is of finite type over
Spec ℂ by smoothness and quasi-compactness. Universal closedness is expressed
using closed subsets of each base-changed atlas that are saturated for the
base-changed relation, since these are precisely the inverse images of closed
subsets of the base-changed space. See https://stacks.math.columbia.edu/tag/03HH
and https://stacks.math.columbia.edu/tag/03ZL.
The assumption on complex points uses sections over Spec ℂ, and the morphism
commutes with the structure maps to Spec ℂ. Schemes use Lean's base universe.

A separate Lean check constructed the target from a smooth proper scheme
using its identity atlas, and checked that Spec ℂ has one complex point and
its identity induces a bijection on those points. For a numerical control
on the complex projective line, I compared the identity
map and the map z ↦ z² on −2, −1, 0, 1, 2 and infinity. Both gave one preimage
of 0 and of infinity in the sample. The fiber over 1 gave one for the identity
and two for the square map, detecting failure of injectivity.

Not stated here: That Y is a variety follows from the isomorphism in the first
question, which is the conclusion formalized here.
-/

namespace OMA.S_mo_394045

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

abbrev SchemePresheaf := Scheme.{0}ᵒᵖ ⥤ Type

/-- A scheme presenting the fiber product of two schemes over a presheaf. -/
structure SchemeFiberProduct {U T : Scheme.{0}} {F : SchemePresheaf}
    (a : yoneda.obj U ⟶ F) (b : yoneda.obj T ⟶ F) where
  W : Scheme.{0}
  left : W ⟶ U
  right : W ⟶ T
  comm : yoneda.map left ≫ a = yoneda.map right ≫ b
  isLimit : IsLimit (PullbackCone.mk (yoneda.map left) (yoneda.map right) comm)

/-- Universal closedness tested on saturated closed subsets of an atlas. -/
def UniversallyClosedFromAtlas {S U : Scheme.{0}} {F : SchemePresheaf}
    (u : U ⟶ S) (a : yoneda.obj U ⟶ F) : Prop :=
  ∀ (T : Scheme.{0}) (t : T ⟶ S) (A : Set ↥(pullback u t)),
    IsClosed A →
    (∀ (W : Scheme.{0}) (i j : W ⟶ pullback u t),
      i ≫ pullback.snd u t = j ≫ pullback.snd u t →
      yoneda.map (i ≫ pullback.fst u t) ≫ a =
        yoneda.map (j ≫ pullback.fst u t) ≫ a →
      i ⁻¹' A = j ⁻¹' A) →
    IsClosed (pullback.snd u t '' A)

/-- A smooth proper algebraic space over S, given with an étale atlas. -/
structure SmoothProperSpace (S : Scheme.{0}) where
  F : SchemePresheaf
  p : F ⟶ yoneda.obj S
  sheaf : Presheaf.IsSheaf Scheme.etaleTopology F
  U : Scheme.{0}
  a : yoneda.obj U ⟶ F
  u : U ⟶ S
  overBase : a ≫ p = yoneda.map u
  smooth : Smooth u
  quasiCompact : QuasiCompact u
  atlas : ∀ (T : Scheme.{0}) (b : yoneda.obj T ⟶ F),
    ∃ P : SchemeFiberProduct a b, Etale P.right ∧ Surjective P.right
  separated :
    ∃ (R : Scheme.{0}) (i : R ⟶ pullback u u)
      (comm : yoneda.map (i ≫ pullback.fst u u) ≫ a =
        yoneda.map (i ≫ pullback.snd u u) ≫ a),
      IsClosedImmersion i ∧ Nonempty (IsLimit (PullbackCone.mk
        (yoneda.map (i ≫ pullback.fst u u)) (yoneda.map (i ≫ pullback.snd u u)) comm))
  universallyClosed : UniversallyClosedFromAtlas u a

/-- Points of a presheaf over the base, valued in the base itself. -/
def SectionsOver {S : Scheme.{0}} {F : SchemePresheaf} (p : F ⟶ yoneda.obj S) :=
  {x : yoneda.obj S ⟶ F // x ≫ p = 𝟙 (yoneda.obj S)}

def mapSectionsOver {S : Scheme.{0}} {F G : SchemePresheaf}
    {p : F ⟶ yoneda.obj S} {q : G ⟶ yoneda.obj S}
    (f : F ⟶ G) (hf : f ≫ q = p) : SectionsOver p → SectionsOver q :=
  fun x => ⟨x.val ≫ f, by rw [Category.assoc, hf, x.property]⟩

noncomputable abbrev ComplexSpectrum := Spec (CommRingCat.of ℂ)

theorem main :
    ∀ (X : Scheme.{0}) (pX : X ⟶ ComplexSpectrum),
      IrreducibleSpace X → IsSeparated pX → QuasiCompact pX → Smooth pX →
      ∀ (Y : SmoothProperSpace ComplexSpectrum)
        (f : yoneda.obj X ⟶ Y.F) (hf : f ≫ Y.p = yoneda.map pX),
        Function.Bijective (mapSectionsOver f hf) → IsIso f := by
  sorry

end OMA.S_mo_394045
