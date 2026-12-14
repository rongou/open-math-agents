import OMAStatements.S_mo_405172

open OMA.S_mo_405172
open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by
  intro V _ _ A _
  constructor
  · intro X Y P f hf
    exact hf
  · intro T b hb
    let R : Module A :=
      { obj := A
        act := MonObj.mul
        unit_act := MonObj.one_mul A
        assoc_act := MonObj.mul_assoc A }
    let k : T ⟶ A := (ρ_ T).inv ≫ T ◁ MonObj.one ≫ b R
    refine ⟨k, ?_, ?_⟩
    · intro X
      have h := hb R X X.obj X.act X.assoc_act
      change b R ▷ X.obj ≫ X.act =
        (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X at h
      calc
        k ▷ X.obj ≫ X.act =
            (ρ_ T).inv ▷ X.obj ≫ (T ◁ MonObj.one) ▷ X.obj ≫
              b R ▷ X.obj ≫ X.act := by simp [k, Category.assoc]
        _ = (ρ_ T).inv ▷ X.obj ≫ (T ◁ MonObj.one) ▷ X.obj ≫
              (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X := by rw [h]
        _ = b X := by
          rw [associator_naturality_middle_assoc]
          rw [← whiskerLeft_comp_assoc, X.unit_act]
          simp
    · intro j hj
      have h := hj R
      change j ▷ A ≫ MonObj.mul = b R at h
      calc
        j = (ρ_ T).inv ≫ T ◁ MonObj.one ≫ j ▷ A ≫ MonObj.mul := by
          rw [whisker_exchange_assoc, MonObj.mul_one]
          simp
        _ = k := by rw [h]
