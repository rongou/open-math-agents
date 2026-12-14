import OMAStatements.S_mo_316126

open OMA.S_mo_316126

theorem OMA.solution : type_of% @OMA.S_mo_316126.main := by
  intro G _
  let q : OMA.S_mo_316126.Quandle G := {
    op := fun a b => b⁻¹ * a * b
    invOp := fun a b => b * a * b⁻¹
    q1 := fun a => by group
    q2_left := fun a b => by group
    q2_right := fun a b => by group
    q3 := fun a b c => by group
  }
  refine ⟨q, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro a c
  constructor
  · intro h
    induction h with
    | refl => exact IsConj.refl a
    | tail _ hstep ih =>
      rcases hstep with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · refine ih.trans ?_
        rw [isConj_iff]
        exact ⟨b⁻¹, by dsimp [q]; group⟩
      · refine ih.trans ?_
        rw [isConj_iff]
        exact ⟨b, rfl⟩
  · intro h
    rw [isConj_iff] at h
    rcases h with ⟨b, rfl⟩
    exact Relation.ReflTransGen.single (Or.inr ⟨b, rfl⟩)
