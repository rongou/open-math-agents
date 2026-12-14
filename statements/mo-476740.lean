import Mathlib

namespace OMA.S_mo_476740

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u v

abbrev SimplicialPresheaf (C : Type*) [Category* C] :=
  Cᵒᵖ ⥤ SSet.{u}

abbrev Elements {C : Type u} [SmallCategory C] (X : SimplicialPresheaf.{u} C) :=
  ((prodOpEquiv (D := C) SimplexCategory).functor ⋙ Functor.uncurry.obj X.flip).Elementsᵒᵖ

def kanFibrations : MorphismProperty SSet.{u} :=
  SSet.modelCategoryQuillen.J.rlp

def kanTrivialFibrations : MorphismProperty SSet.{u} :=
  SSet.modelCategoryQuillen.I.rlp

def kanWeakEquivalences : MorphismProperty SSet.{u} :=
  fun A B f ↦ ∃ (M : SSet.{u}) (i : A ⟶ M) (p : M ⟶ B),
    i ≫ p = f ∧ kanFibrations.llp i ∧ kanTrivialFibrations p

def admitsQuillenEquivalence
    {A : Type u} {B : Type v} [Category* A] [Category* B]
    [HasInitial A] [HasTerminal B]
    (fibA trivialFibA weakA : MorphismProperty A)
    (fibB trivialFibB weakB : MorphismProperty B) : Prop :=
  ∃ (L : A ⥤ B) (R : B ⥤ A) (adj : L ⊣ R),
    (∀ ⦃Y Z : B⦄ (g : Y ⟶ Z), fibB g → fibA (R.map g)) ∧
    (∀ ⦃Y Z : B⦄ (g : Y ⟶ Z), trivialFibB g → trivialFibA (R.map g)) ∧
    (∀ ⦃Y : A⦄ ⦃Z : B⦄, trivialFibA.llp (initial.to Y) →
      fibB (terminal.from Z) → ∀ f : L.obj Y ⟶ Z,
        weakB f ↔ weakA (adj.homEquiv Y Z f))

/--
Source https://mathoverflow.net/questions/476740, asked by Emilio Minichiello.

For every small category C and simplicial presheaf X on C, is the slice over X Quillen
equivalent to simplicial presheaves on the specified category EX?

The question identifies EX with the category of elements of X viewed as a set-valued
presheaf on Δ × C. Mathlib's covariant elements construction
is applied to the uncurried presheaf, and its opposite gives the presheaf convention:
an arrow over (σ, f) pulls the target simplex back to the source simplex. Smallness
is expressed with C small in the universe of the sets of simplices.

The displayed equivalence and the following sentence specify the projective structures
and the induced slice structure. The projective fibrations, trivial fibrations, and
weak equivalences are objectwise. For simplicial sets these are the Kan–Quillen classes:
fibrations lift against horns, trivial fibrations lift against boundaries, and weak
equivalences are composites of an anodyne extension followed by a trivial fibration.
In the slice the classes are read on the underlying maps. Cofibrancy is tested by the
initial map lifting against trivial fibrations, and fibrancy by the terminal map.
The displayed equivalence leaves the direction of the left adjoint open, so either
direction of a Quillen equivalence is allowed.

Not stated here: the search for other indexing categories, the later localization at
representable simplex maps, and the motivation involving Čech model structures and
truncations. The question about the specified EX with projective structures is the
part stated here.

For C terminal and X the standard 1-simplex, a finite check enumerated the simplices
through degree 2 and counted their arrows to each endpoint in EX. At the two vertices
the counts are (1, 0) and (0, 1), giving incomparable supports for the two endpoint
representables. Both endpoints have an arrow to the nondegenerate edge. Over X every
nonempty Kan fibration has a section by lifting either endpoint inclusion into X.
-/
theorem main :
    ∀ (C : Type u) [SmallCategory C] (X : SimplicialPresheaf.{u} C),
    let sliceFib := (kanFibrations.functorCategory Cᵒᵖ).inverseImage (Over.forget X)
    let sliceTrivialFib :=
      (kanTrivialFibrations.functorCategory Cᵒᵖ).inverseImage (Over.forget X)
    let sliceWeak := (kanWeakEquivalences.functorCategory Cᵒᵖ).inverseImage (Over.forget X)
    let elementsFib := kanFibrations.functorCategory (Elements X)ᵒᵖ
    let elementsTrivialFib := kanTrivialFibrations.functorCategory (Elements X)ᵒᵖ
    let elementsWeak := kanWeakEquivalences.functorCategory (Elements X)ᵒᵖ
    admitsQuillenEquivalence sliceFib sliceTrivialFib sliceWeak
        elementsFib elementsTrivialFib elementsWeak ∨
      admitsQuillenEquivalence elementsFib elementsTrivialFib elementsWeak
        sliceFib sliceTrivialFib sliceWeak := by
  sorry

end OMA.S_mo_476740
