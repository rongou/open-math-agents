import Mathlib

namespace OMA.S_mo_466187

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open TopologicalSpace

abbrev Coefficients := ModuleCat.{0} ℚ
abbrev PlaneSheaf := (TopCat.of ℂ).Sheaf Coefficients

noncomputable instance : HasDerivedCategory PlaneSheaf :=
  HasDerivedCategory.standard PlaneSheaf

abbrev SheafComplex := DerivedCategory PlaneSheaf

noncomputable def usualCohomology (C : SheafComplex) (n : ℤ) : PlaneSheaf :=
  (DerivedCategory.homologyFunctor PlaneSheaf n).obj C

noncomputable def inDegreeZero (F : PlaneSheaf) : SheafComplex :=
  (DerivedCategory.singleFunctor PlaneSheaf 0).obj F

noncomputable def stalk (F : PlaneSheaf) (x : ℂ) : Coefficients :=
  (TopCat.Presheaf.stalkFunctor Coefficients x).obj F.presheaf

noncomputable def restrictToOpen (F : PlaneSheaf) (U : Opens (TopCat.of ℂ)) :
    (TopCat.of U).Sheaf Coefficients :=
  (TopCat.Sheaf.pullback Coefficients
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ TopCat.of ℂ)).obj F

def IsConstructible (F : PlaneSheaf) : Prop :=
  (∀ x : ℂ, FiniteDimensional ℚ (stalk F x)) ∧
    ∃ S : Set ℂ, S.Finite ∧ ∀ x : ℂ, x ∉ S →
      ∃ U : Opens (TopCat.of ℂ), x ∈ U ∧ (U : Set ℂ) ⊆ Sᶜ ∧
        (restrictToOpen F U).IsConstant

noncomputable def boundedConstructible : ObjectProperty SheafComplex :=
  fun C => DerivedCategory.TStructure.t.bounded C ∧
    ∀ n : ℤ, IsConstructible (usualCohomology C n)

abbrev ConstructibleDerived := boundedConstructible.FullSubcategory

noncomputable def constantRationals : PlaneSheaf :=
  (constantSheaf _ Coefficients).obj (ModuleCat.of ℚ ℚ)

def HasZeroGlobalCohomology (C : SheafComplex) : Prop :=
  ∀ (n : ℤ) (f : inDegreeZero constantRationals ⟶ C⟦n⟧), f = 0

variable [boundedConstructible.IsTriangulated]

def IsPerverseStructure (p : TStructure ConstructibleDerived) : Prop :=
  ∀ (C : ConstructibleDerived) (n : ℤ),
    p.le n C ↔ C.obj.IsLE n ∧
      {x : ℂ | ¬ IsZero (stalk (usualCohomology C.obj n) x)}.Finite

noncomputable def perverseCohomology (p : TStructure ConstructibleDerived)
    (C : ConstructibleDerived) (n : ℤ) : SheafComplex :=
  ((p.truncGELE n n).obj C).obj⟦n⟧

def InPervZero (p : TStructure ConstructibleDerived) (C : ConstructibleDerived) : Prop :=
  p.le 0 C ∧ p.ge 0 C ∧ HasZeroGlobalCohomology C.obj

def IsProjector (projector : ConstructibleDerived ⥤ ConstructibleDerived) : Prop :=
  (∀ C, HasZeroGlobalCohomology (projector.obj C).obj) ∧
    ∃ η : 𝟭 ConstructibleDerived ⟶ projector,
      ∀ (C Y : ConstructibleDerived), HasZeroGlobalCohomology Y.obj →
        Function.Bijective (fun f : projector.obj C ⟶ Y => η.app C ≫ f)

def ProjectorPerverseExact (p : TStructure ConstructibleDerived)
    (projector : ConstructibleDerived ⥤ ConstructibleDerived) : Prop :=
  ∃ (_ : projector.CommShift ℤ), projector.IsTriangulated ∧
    ∀ (C : ConstructibleDerived) (n : ℤ),
      (p.le n C → p.le n (projector.obj C)) ∧ (p.ge n C → p.ge n (projector.obj C))

def PervZeroCharacterization (p : TStructure ConstructibleDerived) : Prop :=
  ∀ C : ConstructibleDerived, InPervZero p C ↔
    ∃ F : PlaneSheaf, IsConstructible F ∧ HasZeroGlobalCohomology (inDegreeZero F) ∧
      Nonempty (C.obj ≅ (inDegreeZero F)⟦(1 : ℤ)⟧)

/--
Mathstudent asks why the degree-n perverse cohomology of the projected complex is
isomorphic to its degree-(n-1) usual cohomology sheaf shifted by one.
https://mathoverflow.net/questions/466187
Manuscript: https://www.jossenpeter.ch/PdfDvi/ExpMot.pdf

The opening reference to Corollary 3.2.3 of Fresán and Jossen fixes the conventions.
The complex plane is the analytic space of the complex affine line. The coefficients
are rational, and the derived category is the full triangulated subcategory of
bounded complexes with algebraically constructible cohomology sheaves, as in
Definition 2.4.1. On this line, constructibility means finite-dimensional stalks
and local constancy off a finite subset. The triangulated-subcategory instance
records closure for this object predicate.

The question uses the middle perverse t-structure of the same manuscript. Its
nonpositive aisle on the line requires usual cohomology to vanish above degree zero
and degree-zero cohomology to have finite support. Its shifts give the aisle in
each degree, which determines the t-structure. The double truncation cuts out
degree n, and shift by n puts that piece in the perverse heart. The displayed
formula uses the cohomological shift convention of the paper.

The sentence identifying Π as the projector refers to Definition 2.4.1.
The universal property in IsProjector describes that projector up to natural
isomorphism. The counit triangle (2.4.4.2) and vanishing of the global cohomology
of Π(C) (Proposition 2.4.4(1)) give reflection into the complexes with zero
derived global sections. Global cohomology in degree n is represented by maps
from the constant rational sheaf to C shifted by n. Thus InPervZero uses
Definition 2.3.1. The exactness hypothesis is the one in the question and
Proposition 2.4.4(2), with Π acting as a triangulated functor. The exactness
and the range of IsProjector imply that Π takes the perverse heart to Perv₀.
PervZeroCharacterization is the full statement of
Lemma 2.3.3, used in the comment and the proof of Corollary 3.2.3.

Controls. For a projected perverse sheaf F[1], both sides are F[1] at n = 0
and zero elsewhere. For additional shifts of 0, -2 and 3, a degree check
compared the indicators that the left and right sides occupy degree n for
each n from -5 through 5. The pairs of perverse and usual degrees were
(0, -1), (2, 1) and (-3, -4).

Not stated here: the alternate request for descriptions and references for
perverse truncation, and the separate counterexample already recorded in the remark.
-/
theorem main :
    ∀ (p : TStructure ConstructibleDerived) (projector : ConstructibleDerived ⥤ ConstructibleDerived),
      IsPerverseStructure p → IsProjector projector → ProjectorPerverseExact p projector →
        PervZeroCharacterization p →
        ∀ (C : ConstructibleDerived) (n : ℤ),
          Nonempty (perverseCohomology p (projector.obj C) n ≅
            (inDegreeZero (usualCohomology (projector.obj C).obj (n - 1)))⟦(1 : ℤ)⟧) := by
  sorry

end OMA.S_mo_466187
