import Mathlib

/-!
# Exact categories admitting a forgetful functor to finite-dimensional vector spaces

Source: https://mathoverflow.net/questions/479600
Asker: Ivan Karpov
Credit: @evnsnclr

Does a full additive subcategory B satisfying (a) and (b) in the question admit
a faithful functor to finite-dimensional complex vector spaces that preserves
short exact sequences inherited from A?

The full subcategory has the homs of A and has finite biproducts, as required
by the question's assumption that B is full and additive. Essential smallness
uses an equivalent small category in an arbitrary universe.

In (a), a filtration is strict, with zero quotients omitted. Its steps are
subobjects of the filtered object, and differences of steps are taken in A.
We express a filtration with B-quotients by requiring the quotient between
any two steps to belong to B up to isomorphism. For a finite filtration, this
is equivalent to the successive-quotient condition, since the torsion-free
class in (b) is extension closed. This convention also describes a chain
of admissible subobjects when testing for infinite filtrations.

In (b), the asker's edit identifies the canonical functorial filtration as the
one for a torsion pair with B as its torsion-free class. Orthogonality of the
two classes makes the short exact sequence unique up to unique isomorphism
over X and functorial in X. The vanishing is from the torsion term to the
torsion-free term, in the direction specified in (b).

The question specifies complex linearity for A and asks for an exact faithful
functor. Linearity over ℂ is imposed on A. The conclusion uses precisely
faithfulness and the short exact sequence test given in the question.
Finite-dimensional complex spaces have models in the universe of ℂ.

Controls: checked the exactness condition against the split sequence
0 → U → U ⊕ V → V → 0. Enumerated standard coordinate flags in dimensions
0 through 6 and checked that the successive quotient dimensions were
positive, summed to the ambient dimension, and allowed maximal length
equal to that dimension. For the possible obstruction using rank-two
multigraded free modules, specialized the pairs (xᵢ, yᵢ) to (1, i) for
five labels and checked that xᵢ yⱼ − yᵢ xⱼ vanished exactly on the diagonal.
-/

namespace OMA.S_mo_479600

open CategoryTheory CategoryTheory.Limits

universe u v w

def HasTorsionFiltration {A : Type u} [Category.{v} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  ∃ T : ObjectProperty A,
    (∀ {U V : A}, T U → B V → ∀ f : U ⟶ V, f = 0) ∧
    ∀ X : A, ∃ S : ShortComplex A,
      S.X₂ = X ∧ T S.X₁ ∧ B S.X₃ ∧ S.ShortExact

def HasFiniteFiltrations {A : Type u} [Category.{v} A] [Abelian A]
    (B : ObjectProperty A) : Prop :=
  ∀ (Y : A), B Y →
    ∀ (I : Type (max u v)) [LinearOrder I] (s : I → Subobject Y),
      ∀ hs : StrictMono s,
        (∀ (i j : I) (h : i < j),
          B.isoClosure (cokernel (Subobject.ofLE (s i) (s j) (hs.monotone h.le)))) →
        Finite I

def PreservesInheritedShortExactSequences
    {A : Type u} [Category.{v} A] [Abelian A] {B : ObjectProperty A}
    (F : B.FullSubcategory ⥤ ModuleCat.{0} ℂ) : Prop :=
  ∀ {X Y Z : B.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : B.ι.map f ≫ B.ι.map g = 0),
    (ShortComplex.mk (B.ι.map f) (B.ι.map g) h).ShortExact →
      ∃ hF : F.map f ≫ F.map g = 0, (ShortComplex.mk (F.map f) (F.map g) hF).ShortExact

theorem main :
  ∀ (A : Type u) [Category.{v} A] [EssentiallySmall.{w} A] [Abelian A]
    [Linear ℂ A] [∀ X Y : A, FiniteDimensional ℂ (X ⟶ Y)]
    (B : ObjectProperty A) [HasFiniteBiproducts B.FullSubcategory],
    HasFiniteFiltrations B → HasTorsionFiltration B →
    ∃ F : B.FullSubcategory ⥤ ModuleCat.{0} ℂ,
      F.Faithful ∧ (∀ X : B.FullSubcategory, FiniteDimensional ℂ (F.obj X)) ∧
        PreservesInheritedShortExactSequences F := by
  sorry

end OMA.S_mo_479600
