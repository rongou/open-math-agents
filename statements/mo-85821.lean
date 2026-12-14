import Mathlib

/-! # Sub-bundles of globally generated vector bundles
Source: https://mathoverflow.net/questions/85821
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_85821

noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- A family of global sections generates if the associated map from the free
sheaf onto the given sheaf is an epimorphism. -/
def GloballyGenerated {X : Scheme.{u}} (E : X.Modules) : Prop :=
  ∃ (I : Type u) (p : (∐ fun _ : I => structureModule X) ⟶ E), Epi p

/-- A sufficient condition: the quotient is a direct summand of a finite trivial
bundle and global sections of the quotient lift to global sections of the middle
bundle. The result works for arbitrary sheaves of modules as well as bundles. -/
theorem main :
    ∀ {X : Scheme.{u}} (S : ShortComplex X.Modules),
      S.ShortExact → GloballyGenerated S.X₂ →
      (∃ (n : ℕ)
        (j : S.X₃ ⟶ (∐ fun _ : Fin n => structureModule X))
        (p : (∐ fun _ : Fin n => structureModule X) ⟶ S.X₃), j ≫ p = 𝟙 S.X₃) →
      (∀ t : structureModule X ⟶ S.X₃,
        ∃ l : structureModule X ⟶ S.X₂, l ≫ S.g = t) →
      GloballyGenerated S.X₁ := by sorry

end OMA.S_mo_85821
