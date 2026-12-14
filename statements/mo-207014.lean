import Mathlib
/-! # A generalization of the Spanier-Whitehead construction
https://mathoverflow.net/questions/207014 -/
namespace OMA.S_mo_207014
open CategoryTheory
structure E where
  C : Type
  [cat : SmallCategory C]
  S : C ⥤ C
instance (X : E) : SmallCategory X.C := X.cat
structure Map (X Y : E) where
  f : X.C ⥤ Y.C
  comm : X.S ⋙ f = f ⋙ Y.S
def Good (fro : Bool) (X : E) : Prop := ∃ F G : X.C ⥤ X.C, Nonempty (F ⊣ X.S) ∧ Nonempty (X.S ⊣ G) ∧ (fro = true → F = G)
def Reflects (b : Bool) : Prop := ∀ X : E, ∃ R : E, Good b R ∧ ∃ i : Map X R, ∀ Y : E, Good b Y → ∀ h : Map X Y, ∃! g : Map R Y, i.f ⋙ g.f = h.f
theorem main : ¬ Reflects true ∧ ¬ Reflects false := by sorry
end OMA.S_mo_207014
