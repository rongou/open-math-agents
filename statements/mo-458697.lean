import Mathlib

open CategoryTheory Opposite

namespace OMA.S_mo_458697

/-- The full subcategory of finitely presentable commutative rings, i.e. the finitely presented
`ℤ`-algebras (the finitely presentable objects of `CommRing`). -/
def FP : Type 1 := ObjectProperty.FullSubcategory fun A : CommRingCat.{0} => Algebra.FinitePresentation ℤ A

instance : Category FP := by unfold FP; infer_instance

/-- The inclusion of the finitely presentable commutative rings. -/
def ι : FP ⥤ CommRingCat.{0} := ObjectProperty.ι _

/-- The natural functor `C^op ⥤ PSh(C_fp^op) = (C_fp ⥤ Type)`, `A ↦ Hom(A, -)` restricted to
finitely presentable objects. -/
def F : CommRingCat.{0}ᵒᵖ ⥤ (FP ⥤ Type) := coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ι

/-- MathOverflow 458697, "In what algebraic categories do finitely presentable objects form a
dense cogenerator?", Question 1, "In particular, is this true for the category of commutative
rings?": is the natural functor `C^op → PSh(C_fp^op)`, `A ↦ Hom(A, -)|_{C_fp}`, a full
embedding (full and faithful) for `C` the category of commutative rings? The general
classification asked in Question 1 and Question 2 is open-ended and not formalized. `main`
asserts that the answer for commutative rings is yes; it is false. -/
theorem main : F.Full ∧ F.Faithful := by
  sorry

end OMA.S_mo_458697
