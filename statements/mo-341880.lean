import Mathlib

/-!
# Invariance of the Grothendieck group under reduction

MathOverflow question https://mathoverflow.net/questions/341880 by user139827.

For every Noetherian scheme X, the Grothendieck group of coherent sheaves on X
is isomorphic, as an abelian group, to that of its reduction.

The opening sentence, “Let X be a noetherian scheme,” gives the hypothesis
`IsNoetherian X`. The sentence defining M(X) as the category of coherent sheaves
uses coherence over the structure sheaf. On a Noetherian scheme, including its
reduction, this is equivalent to local finite presentation. The notation
sentence defining G₀(X) as K₀(M(X)) gives the free abelian group on coherent
sheaves modulo the relations from short exact sequences of sheaves. These
relations identify isomorphic sheaves and kill the class of the zero sheaf.
The displayed isomorphism uses X_red, the subscheme cut out by the nilradical,
and asks for the existence of an additive group isomorphism.

In the affine example F₂[ε]/(ε²) with reduction F₂, a numerical check enumerated
all square-zero operators on F₂-vector spaces of dimensions zero through four.
For each operator T, the dimensions of its image and its cokernel over F₂
summed to the original dimension, comparing the two filtration factors with
the original module. For the empty scheme, both groups are zero because the
only sheaf of modules up to isomorphism is the zero sheaf.

Not stated here: The final question about the sufficiency of the affine-case
argument concerns a method of proof. The theorem states the displayed
scheme-level isomorphism.
-/

namespace OMA.S_mo_341880

open AlgebraicGeometry CategoryTheory

universe u

/-- Coherent modules on a Noetherian scheme, expressed by local finite presentation. -/
abbrev CoherentSheaf (X : Scheme.{u}) :=
  {M : X.Modules // SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) M}

/-- The relation subgroup for the Grothendieck group of coherent sheaves. -/
def relations (X : Scheme.{u}) : AddSubgroup (FreeAbelianGroup (CoherentSheaf X)) :=
  AddSubgroup.closure
    {r | ∃ (S : ShortComplex X.Modules) (h₁ : SheafOfModules.IsFinitePresentation
        (R := X.ringCatSheaf) S.X₁) (h₂ : SheafOfModules.IsFinitePresentation
        (R := X.ringCatSheaf) S.X₂) (h₃ : SheafOfModules.IsFinitePresentation
        (R := X.ringCatSheaf) S.X₃),
      S.ShortExact ∧
        r = FreeAbelianGroup.of ⟨S.X₂, h₂⟩ -
          (FreeAbelianGroup.of ⟨S.X₁, h₁⟩ + FreeAbelianGroup.of ⟨S.X₃, h₃⟩)}

/-- The degree-zero G group of a Noetherian scheme. -/
abbrev G₀ (X : Scheme.{u}) := FreeAbelianGroup (CoherentSheaf X) ⧸ relations X

theorem main : ∀ (X : Scheme.{u}) [IsNoetherian X],
    Nonempty (G₀ X ≃+ G₀ X.nilradical.subscheme) := by
  sorry

end OMA.S_mo_341880
