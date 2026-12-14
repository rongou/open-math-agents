import Mathlib

/-!
# Category of D-modules on a singular variety

Source https://mathoverflow.net/questions/338810, asked by FunctionOfX.

For a closed embedding into a smooth affine variety, the canonical functor from the
bounded derived category of quasi-coherent D-modules supported on the closed subvariety
to the full subcategory of the ambient bounded derived category with supported
cohomology is an equivalence.

The opening sentence about a closed embedding is represented by a smooth coordinate
algebra A and an ideal I defining the closed locus. Support depends only on its zero locus.
The reference to Kashiwara’s theorem is read in the usual algebraic characteristic-zero
setting. The sentence allowing either quasi-coherent or coherent objects and requiring
boundedness is read in its quasi-coherent version, using left modules over the global
ring of differential operators on the affine ambient variety. Support is tested by
local nilpotence of every element of I, equivalently vanishing on every principal open
in the complement. The source is constructed by localizing termwise bounded supported
cochain complexes at quasi-isomorphisms. Since the supported modules form a Serre
subcategory, ambient cohomology computes the quasi-isomorphisms there as well.

For the affine line over the rationals, integer computations on monomials of
degrees 0 through 8 gave the identity commutator of differentiation with
multiplication by the coordinate. For support at the origin, coordinate powers
killed the corresponding derivatives of the delta generator at the predicted
exponents n + 1, while multiplication on ordinary monomials stayed nonzero
through exponent 9.

Not stated here: the coherent variant and the later question about the other derived
category, since the primary equivalence is stated in its quasi-coherent version.
-/

namespace OMA.S_mo_338810

open CategoryTheory CategoryTheory.Limits

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A]

/-- Order zero means commuting with multiplication. Each commutator with a
multiplication operator lowers order by one. -/
def HasOrderAtMost : ℕ → Module.End k A → Prop
  | 0, d => ∀ a : A, d * Algebra.lmul k A a = Algebra.lmul k A a * d
  | n + 1, d => ∀ a : A, HasOrderAtMost n (d * Algebra.lmul k A a - Algebra.lmul k A a * d)

/-- The ring of finite-order differential operators, with composition as multiplication.
The finite-order operators are closed under ring operations. -/
abbrev DifferentialOperators : Subring (Module.End k A) :=
  Subring.closure {d | ∃ n, HasOrderAtMost k A n d}

def multiplicationOperator : A →+* DifferentialOperators k A :=
  (Algebra.lmul k A).toRingHom.codRestrict _ fun a =>
    Subring.subset_closure ⟨0, fun b => by
      change Algebra.lmul k A a * Algebra.lmul k A b =
        Algebra.lmul k A b * Algebra.lmul k A a
      rw [← map_mul, ← map_mul, mul_comm a b]⟩

abbrev DModule := ModuleCat.{u} (DifferentialOperators k A)

abbrev AmbientComplex := CochainComplex (DModule k A) ℤ

variable {A}

/-- The underlying module vanishes off the zero locus of I. -/
def Supported (I : Ideal A) (M : DModule k A) : Prop :=
  ∀ a ∈ I, ∀ x : M, ∃ n : ℕ, (multiplicationOperator k A a ^ n) • x = 0

def SupportedBoundedComplex (I : Ideal A) : ObjectProperty (AmbientComplex k A) :=
  fun K => (∀ j : ℤ, Supported k I (K.X j)) ∧
    ∃ lo hi : ℤ, ∀ j : ℤ, j < lo ∨ hi < j → IsZero (K.X j)

noncomputable instance : HasDerivedCategory (DModule k A) :=
  HasDerivedCategory.standard _

def SupportedBoundedDerived (I : Ideal A) :
    ObjectProperty (DerivedCategory (DModule k A)) :=
  fun Y =>
    (∀ j : ℤ, Supported k I ((DerivedCategory.homologyFunctor _ j).obj Y)) ∧
    ∃ lo hi : ℤ, ∀ j : ℤ, j < lo ∨ hi < j →
      IsZero ((DerivedCategory.homologyFunctor _ j).obj Y)

/-- The ambient localization restricted to bounded complexes of supported modules. -/
noncomputable def toSupportedDerived (I : Ideal A) :
    (SupportedBoundedComplex k I).FullSubcategory ⥤
      (SupportedBoundedDerived k I).FullSubcategory :=
  (SupportedBoundedDerived k I).lift
    ((SupportedBoundedComplex k I).ι ⋙ DerivedCategory.Q) (by
      intro K
      constructor
      · intro j a ha x
        let e : ((DerivedCategory.homologyFunctor (DModule k A) j).obj
            (DerivedCategory.Q.obj K.obj)) ≅ K.obj.homology j :=
          (DerivedCategory.homologyFunctorFactors (DModule k A) j).app K.obj
        obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.obj.homologyπ j)).mp
          inferInstance (e.hom x)
        obtain ⟨n, hn⟩ := K.property.1 j a ha (K.obj.iCycles j z)
        have hz' : (multiplicationOperator k A a ^ n) • z = 0 := by
          apply (ModuleCat.mono_iff_injective (K.obj.iCycles j)).mp inferInstance
          simpa only [map_smul, map_zero] using hn
        have hπ : (multiplicationOperator k A a ^ n) • (K.obj.homologyπ j) z = 0 := by
          rw [← map_smul, hz', map_zero]
        refine ⟨n, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
        simpa only [map_smul, map_zero, ← hz] using hπ
      · obtain ⟨lo, hi, h⟩ := K.property.2
        refine ⟨lo, hi, fun j hj => ?_⟩
        let e := (DerivedCategory.homologyFunctorFactors (DModule k A) j).app K.obj
        apply (Iso.isZero_iff e).2
        apply HomologicalComplex.ExactAt.isZero_homology
        exact (K.obj.sc j).exact_of_isZero_X₂ (h j hj))

abbrev supportedQuasiIso (I : Ideal A) :
    MorphismProperty (SupportedBoundedComplex k I).FullSubcategory :=
  (HomologicalComplex.quasiIso (DModule k A) (ComplexShape.up ℤ)).inverseImage
    (SupportedBoundedComplex k I).ι

noncomputable def derivedComparison (I : Ideal A) :
    (supportedQuasiIso k I).Localization ⥤
      (SupportedBoundedDerived k I).FullSubcategory :=
  Localization.Construction.lift (toSupportedDerived k I) (by
    intro X Y f hf
    let : QuasiIso f.hom := hf
    have : IsIso ((SupportedBoundedDerived k I).ι.map ((toSupportedDerived k I).map f)) := by
      change IsIso (DerivedCategory.Q.map f.hom)
      infer_instance
    exact isIso_of_fully_faithful (SupportedBoundedDerived k I).ι _)

theorem main : ∀ (k A : Type u) [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (I : Ideal A), (derivedComparison k I).IsEquivalence := by
  sorry

end OMA.S_mo_338810
