import Mathlib
/-! # Category in a coend depends on the integration variable of an outer coend
https://mathoverflow.net/questions/356473
-/
namespace OMA.S_mo_356473
open CategoryTheory Opposite
universe u v
variable {C : Type u} [SmallCategory C] (T : Cᵒᵖ ⥤ C ⥤ Type v)
abbrev Rep (k : C) := Σ p : C, (k ⟶ p) × (T.obj (op p)).obj p
inductive Slide (k : C) : Rep T k → Rep T k → Prop where
 | step {p q : C} (f : k ⟶ p) (g : p ⟶ q) (x : (T.obj (op q)).obj p) : Slide k ⟨p,f,(T.map g.op).app p x⟩ ⟨q,f ≫ g,(T.obj (op q)).map g x⟩
abbrev Inner (k : C) := Quot (Slide T k)
def pull {i j : C} (h : i ⟶ j) : Inner T j → Inner T i := Quot.map (fun r => ⟨r.1,h ≫ r.2.1,r.2.2⟩) (by
 intro a b e
 cases e with
 | step f g x => simpa only [Category.assoc] using Slide.step (T := T) (h ≫ f) g x)
abbrev OuterRep (k : C) := Σ i : C, (k ⟶ i) × Inner T i
inductive OuterSlide (k : C) : OuterRep T k → OuterRep T k → Prop where
 | step {i j : C} (f : k ⟶ i) (h : i ⟶ j) (z : Inner T j) : OuterSlide k ⟨i,f,pull T h z⟩ ⟨j,f ≫ h,z⟩
abbrev Iterated (k : C) := Quot (OuterSlide T k)
theorem main : ∀ k : C, ∃ e : Iterated T k ≃ Inner T k, ∀ (i p : C) (f : k ⟶ i) (g : i ⟶ p) (x : (T.obj (op p)).obj p), e (Quot.mk _ ⟨i,f,Quot.mk _ ⟨p,g,x⟩⟩) = Quot.mk _ ⟨p,f ≫ g,x⟩ := by sorry
end OMA.S_mo_356473
