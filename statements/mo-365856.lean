import Mathlib

namespace OMA.S_mo_365856

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable abbrev ComplexBase : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable local instance (r : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra

/-- Projective space over the complex numbers, with the total-degree grading. -/
noncomputable def projectiveSpace (r : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)

/-- The structure map of complex projective space, induced by constant polynomials. -/
noncomputable def projectiveSpaceToBase (r : ℕ) : projectiveSpace r ⟶ ComplexBase :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)).comp
        MvPolynomial.C))

/-- Projection from relative projective space obtained by base change from the complex numbers. -/
noncomputable def projectiveProjection {S : Scheme.{0}} (sS : S ⟶ ComplexBase) (r : ℕ) :
    pullback (projectiveSpaceToBase r) sS ⟶ S :=
  pullback.snd _ _

/-- A projective morphism factors through a closed immersion into relative projective space. -/
def ProjectiveMorphism {T S : Scheme.{0}} (sS : S ⟶ ComplexBase) (p : T ⟶ S) : Prop :=
  ∃ (r : ℕ) (i : T ⟶ pullback (projectiveSpaceToBase r) sS),
    IsClosedImmersion i ∧ i ≫ projectiveProjection sS r = p

/-- Zariski local triviality with projective space of relative dimension `r` as fiber. -/
def ProjectiveBundle {T S : Scheme.{0}} (sS : S ⟶ ComplexBase) (p : T ⟶ S) (r : ℕ) :
    Prop :=
  ∀ x : S, ∃ V : S.Opens, x ∈ V ∧
    ∃ e : (p ⁻¹ᵁ V).toScheme ≅ pullback (projectiveSpaceToBase r) (V.ι ≫ sS),
      e.hom ≫ projectiveProjection (V.ι ≫ sS) r = morphismRestrict p V

noncomputable abbrev complementIdeal {Z : Scheme.{0}} (U : Z.Opens) : Z.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set Z)ᶜ, U.2.isClosed_compl⟩

/-- Codimension of a closed set, given by the infimum of the codimensions of its
irreducible closed subsets. The empty closed set has infinite codimension. -/
noncomputable def closedCodimension {Z : Scheme.{0}} (W : Set Z) : ℕ∞ :=
  ⨅ C : {C : TopologicalSpace.IrreducibleCloseds Z // (C : Set Z) ⊆ W}, Order.coheight C.1

/--
Hajime_Saito, https://mathoverflow.net/questions/365856

Is the fiber product of two normal irreducible complex projective varieties
over a third such variety integral when the two maps are projective and birational,
are isomorphisms over a common open, and restrict to projective bundles of ranks
`m` and `n` over its complement of codimension `1 + m + n`?

The opening sentence permits normality, imposed here by integrally closed stalks
on integral schemes. The same sentence specifies projectivity over the complex
numbers and projective morphisms, both expressed by closed embeddings into relative
projective space. The first bullet together with birationality gives the common
dense open on which the actual restrictions of the morphisms are isomorphisms.
In the second bullet `W := Z - U` has its induced reduced closed subscheme
structure, and the inverse images are scheme-theoretic base changes. The bundle
ranks in that bullet are read as projective fiber dimensions, with Zariski local
triviality over the base. With this reading, the third bullet makes the fiber
product over the complement one dimension smaller than `Z`. The codimension
condition uses the minimum over irreducible components, with infinite codimension
for the empty set. The final question uses the scheme-theoretic fiber product.

Controls. For the comment's blow-ups at a smooth point in dimensions 3 through 6,
the codimensions 3, 4, 5, 6 were compared with the required 5, 7, 9, 11.
For the cone `ad = bc` in projective 4-space with coordinates `[a:b:c:d:e]`,
take both maps to be the incidence resolution `av = bu, cv = du` with
additional coordinate `[u:v]` in the projective line. The vertex has
codimension 3 and both fibers over it have dimension 1, giving `1 + 1 + 1 = 3`.
Substitution checks put `[1:0]` and `[0:1]` in the fiber of the vertex
`[0:0:0:0:1]`, while only `[1:0]` of those two lies over
`[1:0:2:0:3]`. The diagonal contains the open part of the fiber product over
the complement of the vertex, and the two distinct points over the vertex
give a point off the diagonal.
-/
theorem main : ∀ {X Y Z : Scheme.{0}}
    (sX : X ⟶ ComplexBase) (sY : Y ⟶ ComplexBase) (sZ : Z ⟶ ComplexBase)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z]
    (hNX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hNY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (hNZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (hPX : ProjectiveMorphism (𝟙 ComplexBase) sX)
    (hPY : ProjectiveMorphism (𝟙 ComplexBase) sY)
    (hPZ : ProjectiveMorphism (𝟙 ComplexBase) sZ)
    (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : f ≫ sZ = sX) (hg : g ≫ sZ = sY)
    (hPf : ProjectiveMorphism sZ f) (hPg : ProjectiveMorphism sZ g)
    (U : Z.Opens) (hU : Dense (U : Set Z))
    (hfU : IsIso (morphismRestrict f U)) (hgU : IsIso (morphismRestrict g U))
    (m n : ℕ)
    (hfW : ProjectiveBundle ((complementIdeal U).subschemeι ≫ sZ)
      (pullback.snd f (complementIdeal U).subschemeι) m)
    (hgW : ProjectiveBundle ((complementIdeal U).subschemeι ≫ sZ)
      (pullback.snd g (complementIdeal U).subschemeι) n)
    (hcodim : closedCodimension (Z := Z) ((U : Set Z)ᶜ) = 1 + (m : ℕ∞) + (n : ℕ∞)),
    IsIntegral (pullback f g) := by
  sorry

end OMA.S_mo_365856
