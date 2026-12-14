import OMAStatements.S_mo_414822

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  refine ⟨{ toFun := fun t => t.val _ (Pi.π K)
            invFun := fun c => ⟨fun X a => H.map (Pi.lift a).op c, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun t => rfl, fun c X a => rfl⟩
  · intro X Y f a
    have : Pi.lift (fun i => f ≫ a i) = f ≫ Pi.lift a := by
      ext i; simp
    show H.map (Pi.lift (fun i => f ≫ a i)).op c = H.map f.op (H.map (Pi.lift a).op c)
    rw [this, op_comp, Functor.map_comp_apply]
  · intro t
    apply Subtype.ext
    funext X a
    simp only
    rw [← t.property X _ (Pi.lift a) (Pi.π K)]
    simp
  · intro c
    simp only
    have : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by ext i; simp
    rw [this, op_id, Functor.map_id_apply]
