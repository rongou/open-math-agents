import OMAStatements.S_mo_356473
import Mathlib
open CategoryTheory Opposite OMA.S_mo_356473
theorem OMA.solution : type_of% @OMA.S_mo_356473.main := by
 intro C inst T k
 let collapse : Iterated T k → Inner T k := Quot.lift (fun r : OuterRep T k => pull T r.2.1 r.2.2) (by
  intro a b s
  cases s with
  | step f h z =>
   induction z using Quot.ind with
   | _ r =>
    rcases r with ⟨p,g,x⟩
    change Quot.mk (Slide T k) ⟨p,f ≫ h ≫ g,x⟩ = Quot.mk _ ⟨p,(f ≫ h) ≫ g,x⟩
    rw [Category.assoc])
 refine ⟨⟨collapse,fun z => Quot.mk _ ⟨k,𝟙 k,z⟩,?_,?_⟩,?_⟩
 · intro z
   induction z using Quot.ind with
   | _ r =>
    rcases r with ⟨i,f,z⟩
    simpa only [Category.id_comp] using Quot.sound (OuterSlide.step (T := T) (𝟙 k) f z)
 · intro z
   induction z using Quot.ind with
   | _ r =>
    rcases r with ⟨p,g,x⟩
    change Quot.mk (Slide T k) ⟨p,𝟙 k ≫ g,x⟩ = Quot.mk _ ⟨p,g,x⟩
    rw [Category.id_comp]
 · intros
   rfl
