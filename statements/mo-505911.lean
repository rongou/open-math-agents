import Mathlib
/-! # One-sided localization of abelian categories
https://mathoverflow.net/questions/505911 -/
namespace OMA.S_mo_505911
open CategoryTheory
/-- A reflective localization: every object has a universal arrow to the full subcategory, and the denominators are precisely the maps orthogonal to its objects. -/
theorem main : ∃ (P : ObjectProperty AddCommGrpCat.{0}) (S : MorphismProperty AddCommGrpCat.{0}), (∀ X, ∃ (Y : P.FullSubcategory) (q : X ⟶ Y.obj), ∀ (Z : P.FullSubcategory), Function.Bijective (fun f : Y.obj ⟶ Z.obj => q ≫ f)) ∧ (∀ {X Y} (f : X ⟶ Y), S f ↔ ∀ (Z : P.FullSubcategory), Function.Bijective (fun g : Y ⟶ Z.obj => f ≫ g)) ∧ S.HasLeftCalculusOfFractions ∧ ∃ (X Y : P.FullSubcategory) (f : X ⟶ Y), Mono f ∧ Epi f ∧ ¬ IsIso f := by sorry
end OMA.S_mo_505911
