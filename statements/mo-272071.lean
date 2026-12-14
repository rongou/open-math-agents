import Mathlib
/-! # Higher push forwards and etale cohomology
https://mathoverflow.net/questions/272071

Injective-resolution formulation for abelian sheaf categories: `P` is direct image,
`L` inverse image, `G` and `G'` global sections. The comparison identifies the
complexes computing hypercohomology and ordinary cohomology in every degree.
-/
namespace OMA.S_mo_272071
open CategoryTheory CategoryTheory.Limits
 theorem main : ∀ {A B : Type} [Category A] [Category B] [Abelian A] [Abelian B]
    (L : B ⥤ A) (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits L]
    (_ : Nonempty (L ⊣ P)) (G : B ⥤ AddCommGrpCat) (G' : A ⥤ AddCommGrpCat)
    [G.Additive] [G'.Additive] (_ : Nonempty (P ⋙ G ≅ G')) (F : A) (I : InjectiveResolution F),
    (∀ n, Injective (P.obj (I.cocomplex.X n))) ∧ ∀ q : ℕ,
    Nonempty ((((G.mapHomologicalComplex _).obj ((P.mapHomologicalComplex _).obj I.cocomplex)).homology q) ≅
      (((G'.mapHomologicalComplex _).obj I.cocomplex).homology q)) := by sorry
end OMA.S_mo_272071
