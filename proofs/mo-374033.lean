import OMAStatements.S_mo_374033
open OMA.S_mo_374033
abbrev a : Letter 3 := (0,true)
abbrev b : Letter 3 := (1,true)
abbrev A : Letter 3 := (0,false)
abbrev B : Letter 3 := (1,false)
abbrev w : Word 3 := [a,a,a,B,B,B]
abbrev D : Word 3 := [a,b,a]
abbrev E : Word 3 := [A,B,A]
def Step (u v : Word 3) : Prop := ∃ p q x y : Word 3,
  Artin 3 x y ∧ u = p ++ x ++ q ∧ v = p ++ y ++ q
abbrev R := Relation.EqvGen Step
theorem ctx {u v : Word 3} (h : R u v) (p q : Word 3) : R (p ++ u ++ q) (p ++ v ++ q) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨p',q',x,y,h,rfl,rfl⟩ := h
    exact .rel _ _ ⟨p++p',q'++q,x,y,h,by simp [List.append_assoc],by simp [List.append_assoc]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
theorem cancel (i : Fin 2) (s : Bool) : R [(i,s),(i,!s)] [] :=
  .rel _ _ ⟨[],[],_,_,.cancel i s,rfl,rfl⟩
theorem br : R D [b,a,b] := .rel _ _ ⟨[],[],_,_,.braid 0 1 (by decide),rfl,rfl⟩
theorem da : R (D ++ [a]) ([b] ++ D) := ctx br [] [a]
theorem db : R (D ++ [b]) ([a] ++ D) := ctx br.symm [a] []
theorem dB : R (D ++ [B]) ([A] ++ D) := by
  calc
    R (D ++ [B]) ([A,a] ++ D ++ [B]) := (ctx (cancel 0 false) [] (D ++ [B])).symm
    R _ ([A] ++ D ++ [b,B]) := ctx db.symm [A] [B]
    R _ ([A] ++ D) := ctx (cancel 1 true) ([A] ++ D) []
theorem de : R (D ++ E) [] := by
  calc
    R (D ++ E) [a,b,B,A] := ctx (cancel 0 true) [a,b] [B,A]
    R _ [a,A] := ctx (cancel 1 true) [a] [A]
    R _ [] := cancel 0 true
theorem ed : R (E ++ D) [] := by
  calc
    R (E ++ D) [A,B,b,a] := ctx (cancel 0 false) [A,B] [b,a]
    R _ [A,a] := ctx (cancel 1 false) [A] [a]
    R _ [] := cancel 0 false
theorem slide (u v : Word 3) : ClosedEq (u ++ v) (v ++ u) :=
  .rel _ _ (Or.inr ⟨u,v,rfl,rfl⟩)
theorem close {u v : Word 3} (h : R u v) : ClosedEq u v := by
  induction h with
  | rel _ _ h => exact .rel _ _ (Or.inl h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
theorem push : R (D ++ w) ([b,b,b,A,A,A] ++ D) := by
  calc
    R (D ++ w) ([b] ++ D ++ [a,a,B,B,B]) := ctx da [] [a,a,B,B,B]
    R _ ([b,b] ++ D ++ [a,B,B,B]) := ctx da [b] [a,B,B,B]
    R _ ([b,b,b] ++ D ++ [B,B,B]) := ctx da [b,b] [B,B,B]
    R _ ([b,b,b,A] ++ D ++ [B,B]) := ctx dB [b,b,b] [B,B]
    R _ ([b,b,b,A,A] ++ D ++ [B]) := ctx dB [b,b,b,A] [B]
    R _ ([b,b,b,A,A,A] ++ D) := ctx dB [b,b,b,A,A] []
local instance : Trans (@ClosedEq 3) (@ClosedEq 3) (@ClosedEq 3) := ⟨fun h k => Relation.EqvGen.trans _ _ _ h k⟩
theorem OMA.solution : type_of% @OMA.S_mo_374033.main := by
  refine ⟨3,w,by decide,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, 0, 1, by decide⟩
    funext i
    fin_cases i <;> decide
  · calc
      ClosedEq w (w ++ (E ++ D)) := close (ctx ed w []).symm
      ClosedEq _ ((D ++ w) ++ E) := slide (w ++ E) D
      ClosedEq _ ([b,b,b,A,A,A] ++ (D ++ E)) := close (ctx push [] E)
      ClosedEq _ [b,b,b,A,A,A] := close (ctx de [b,b,b,A,A,A] [])
      ClosedEq _ (mirror w) := slide [b,b,b] [A,A,A]
