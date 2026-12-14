import OMAStatements.S_mo_271096

open OMA.S_mo_271096

namespace OMA.P_mo_271096
open CategoryTheory Opposite

universe u v

variable {C : Type u} [Category.{v, u} C] (J : GrothendieckTopology C)

def toSub (I : Ideals J) : SubOne J :=
  ⟨{ obj := fun U => {_x | U.unop ∈ I.1}
     map := fun {U V} i _x hx => I.2.1 i.unop hx },
   by
    intro X S hS x _
    refine ⟨⟨PUnit.unit, I.2.2 X S hS (fun f hf => (x f hf).2)⟩, ?_, ?_⟩
    · intro Y f hf
      exact Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
    · intro y _
      exact Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

def fromSub (F : SubOne J) : Ideals J :=
  ⟨{X | PUnit.unit ∈ F.1.obj (op X)},
   by
    refine ⟨?_, ?_⟩
    · intro X Y f hX
      exact F.1.map f.op hX
    · intro X S hS h
      let x : Presieve.FamilyOfElements F.1.toFunctor S.arrows :=
        fun Y f hf => ⟨PUnit.unit, h f hf⟩
      have hx : x.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
        exact Subtype.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
      obtain ⟨t, _⟩ := F.2 S hS x hx
      have ht := t.2
      have : t.1 = PUnit.unit := Subsingleton.elim (α := PUnit.{1}) _ _
      rw [this] at ht
      exact ht⟩

end OMA.P_mo_271096

open OMA.P_mo_271096 in
theorem OMA.solution : type_of% @OMA.S_mo_271096.main := by
  intro C _ J
  refine ⟨
    { toFun := toSub J
      invFun := fromSub J
      left_inv := fun I => Subtype.ext (Set.ext fun X => Iff.rfl)
      right_inv := fun F => by
        apply Subtype.ext
        apply CategoryTheory.Subfunctor.ext
        funext U
        apply Set.ext
        intro x
        cases x
        exact Iff.rfl
      map_rel_iff' := ?_ }⟩
  intro I I'
  constructor
  · intro h X hX
    exact @h (Opposite.op X) PUnit.unit hX
  · intro h U x hx
    exact h hx
