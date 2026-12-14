import Mathlib

/-!
# Henselian couples and finite étale morphisms

Source: https://mathoverflow.net/questions/149231
Asker: Kestutis Cesnavicius

Does base change from a scheme to a closed subscheme induce an equivalence of
the categories of finite étale schemes whenever the two form a Henselian couple?

The opening sentence takes a scheme and a closed subscheme. We represent the
latter by a closed immersion of schemes in the same arbitrary universe.
The definition in the question tests every finite morphism to the scheme.
We take the inverse image of clopen subsets along the projection from the
scheme-theoretic fibre product to the source of the finite morphism.
The question about equivalence refers to the base change functor. Its source
and target are full subcategories of the corresponding categories of schemes
over the base, on objects whose structure morphism is finite and étale.

Not stated here: The closing request for the status of the question is a
request for historical information. The theorem states the equivalence asked
about for arbitrary Henselian couples.

Controls: For split covers of ranks 0, 1 and 2 over the spectrum of the dual
numbers over the two-element field, we enumerated clopens and compared their
restrictions to the residue-field fibre. Both sides had 1, 2 and 4 clopens at
ranks 0, 1 and 2 respectively, with bijective restriction in each case. For the identity
cover of two discrete field spectra with one point retained in the closed
subscheme, the four source clopens mapped onto two target clopens.

Theorem B and Proposition 5.5 of https://hexagonmath.org/pdf/2612.00026v3
give a nondegenerate counterexample to the equivalence by gluing two strictly
henselian affine schemes. The closed subscheme has a connected finite étale
double cover, while every finite étale cover of the ambient scheme splits.
-/

namespace OMA.S_mo_149231

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

noncomputable def restrictClopens {S S₀ X : Scheme.{u}} (i : S₀ ⟶ S) (f : X ⟶ S)
    (U : Clopens X) : Clopens ↥(pullback f i : Scheme.{u}) :=
  ⟨(pullback.fst f i) ⁻¹' (U : Set X), U.isClopen.preimage (pullback.fst f i).continuous⟩

def IsHenselianCouple {S S₀ : Scheme.{u}} (i : S₀ ⟶ S) : Prop :=
  IsClosedImmersion i ∧
    ∀ (X : Scheme.{u}) (f : X ⟶ S), IsFinite f → Function.Bijective (restrictClopens i f)

abbrev finiteEtale : MorphismProperty Scheme.{u} :=
  @IsFinite ⊓ @Etale

abbrev FiniteEtaleOver (S : Scheme.{u}) :=
  MorphismProperty.Over finiteEtale ⊤ S

noncomputable def finiteEtaleBaseChange {S S₀ : Scheme.{u}} (i : S₀ ⟶ S) :
    FiniteEtaleOver S ⥤ FiniteEtaleOver S₀ :=
  letI : MorphismProperty.IsStableUnderBaseChange finiteEtale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @IsFinite) (Q := @Etale)
  MorphismProperty.Over.pullback finiteEtale ⊤ i

theorem main : ∀ {S S₀ : Scheme.{u}} (i : S₀ ⟶ S),
    IsHenselianCouple i → (finiteEtaleBaseChange i).IsEquivalence := by
  sorry

end OMA.S_mo_149231
