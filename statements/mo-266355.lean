import Mathlib

namespace OMA.S_mo_266355

open CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [Field k]

abbrev A := DualNumber k

abbrev VectorSpaces := ModuleCat.{u} k

abbrev Modules := ModuleCat.{u} (A k)

abbrev CochainShape := ComplexShape.up ℤ

abbrev ModuleHomotopy := HomotopyCategory (Modules k) CochainShape

noncomputable abbrev forgetToField : Modules k ⥤ VectorSpaces k :=
  ModuleCat.restrictScalars (algebraMap k (A k))

def finiteTerms : ObjectProperty (ModuleHomotopy k) :=
  fun X => ∀ n, Module.Finite k ((forgetToField k).obj (X.as.X n))

abbrev FiniteHomotopy := (finiteTerms k).FullSubcategory

abbrev residueMap : A k →+* k :=
  (TrivSqZeroExt.fstHom k k k).toRingHom

noncomputable def residueHom : Modules k ⥤ VectorSpaces k :=
  ModuleCat.coextendScalars (residueMap k)

instance : (residueHom k).Additive where
  map_add := by
    intro M N f g
    ext h
    rfl

def finiteQuasiIsomorphisms (X : FiniteHomotopy k) : ObjectProperty (Under X) :=
  fun q => HomotopyCategory.quasiIso (Modules k) CochainShape q.hom.hom

noncomputable local instance : HasDerivedCategory.{u + 1} (VectorSpaces k) :=
  HasDerivedCategory.standard _

noncomputable def derivedValueDiagram (X : FiniteHomotopy k) :
    (finiteQuasiIsomorphisms k X).FullSubcategory ⥤ DerivedCategory (VectorSpaces k) :=
  (finiteQuasiIsomorphisms k X).ι ⋙ Under.forget X ⋙ (finiteTerms k).ι ⋙
    (residueHom k).mapHomotopyCategory CochainShape ⋙ DerivedCategory.Qh

/--
Pierre-Yves Gaillard, Existence of a certain derived functor,
https://mathoverflow.net/questions/266355.

Question 1 asks whether the indicated colimit construction gives the right derived functor of
the restriction of Hom from the residue module to finite-dimensional dual-number modules.

The opening description of the field and algebra is implemented by an arbitrary field k and
Mathlib's dual numbers. The residue module A/Aε is k with A acting through the projection
a + bε ↦ a. This projection gives the Hom functor specified in the question by coextension
of scalars.

The list of homotopy and derived categories uses unbounded cochain complexes indexed by ℤ.
The homotopy category of finite-dimensional A-modules is realized as the full subcategory
of the ambient module homotopy category on complexes with finite-dimensional terms.
The inclusion preserves and reflects quasi-isomorphisms, since kernels and cokernels of
maps of finite-dimensional modules are computed in the ambient category.
The colimit formula in the question indexes the diagram by the full subcategory of the
category under X on quasi-isomorphisms. Each arrow q : X ⟶ Y is sent to the image of K(F)(Y)
in D(k) under the localization functor. Here X is a homotopy-category representative of
the derived-category object. The cocone point represents the value of F' at X.

The opening sentence calls this a sequel to https://mathoverflow.net/q/265098/461, where
Gaillard defines right derived functors by preservation of these colimits under every
functor out of D(k). The target universes in the statement include all the covariant
representable functors Hom(T, −) to types. Preservation by those functors already
characterizes absolute colimits, so these universe choices suffice.

Not stated here: Question 2 asks separately whether the canonical comparison to RHom is an
isomorphism. Question 1 is the existence question named in the title.

Controls: Over the fields with two and three elements, exhaustive enumeration confirmed
that the kernel and image of multiplication by ε on A both equal the embedded residue
module. For direct sums of one, two and three shifted residue coresolutions beginning in
degrees 0, −1 and −2, the computed degree-zero cohomology after applying Hom from the
residue module had cardinality |k| to the power of the number of summands, as expected
from one copy of k per summand.
-/
theorem main :
    ∀ X : FiniteHomotopy k, ∃ c : Cocone (derivedValueDiagram k X),
      Nonempty (IsColimit c) ∧
        ∀ (E : Type (u + 2)) [Category.{u + 1} E]
          (G : DerivedCategory (VectorSpaces k) ⥤ E),
          Nonempty (IsColimit (G.mapCocone c)) := by
  sorry

end OMA.S_mo_266355
