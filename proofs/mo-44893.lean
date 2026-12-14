import OMAStatements.S_mo_44893

open OMA.S_mo_44893

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  have h1 := isColimitOfPreserves yoneda (colimit.isColimit (pair (PUnit : Type) (PUnit : Type)))
  have h2 := isColimitOfPreserves ((evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))) h1
  let s : Cocone (pair (PUnit : Type) (PUnit : Type) ⋙ yoneda ⋙
      (evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))) :=
    { pt := Bool
      ι :=
        { app := fun j => TypeCat.ofHom (fun _ => decide (j.as = WalkingPair.right))
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ f
            have hij : i = j := Discrete.eq_of_hom f
            subst hij
            rfl } }
  let c := ((evaluation Typeᵒᵖ Type).obj (Opposite.op (PEmpty : Type))).mapCocone
    (yoneda.mapCocone (colimit.cocone (pair (PUnit : Type) (PUnit : Type))))
  let x0 : (PEmpty : Type) ⟶ (PUnit : Type) := TypeCat.ofHom (fun e => PEmpty.elim e)
  have e1 : h2.desc s (c.ι.app ⟨WalkingPair.left⟩ x0) = false :=
    ConcreteCategory.congr_hom (h2.fac s ⟨WalkingPair.left⟩) x0
  have e2 : h2.desc s (c.ι.app ⟨WalkingPair.right⟩ x0) = true :=
    ConcreteCategory.congr_hom (h2.fac s ⟨WalkingPair.right⟩) x0
  have heq : ∀ (a b : (PEmpty : Type) ⟶ colimit (pair (PUnit : Type) (PUnit : Type))), a = b :=
    fun a b => ConcreteCategory.hom_ext a b (fun e => PEmpty.elim e)
  have e3 : c.ι.app ⟨WalkingPair.left⟩ x0 = c.ι.app ⟨WalkingPair.right⟩ x0 := heq _ _
  exact Bool.false_ne_true (e1.symm.trans ((congrArg (fun y => h2.desc s y) e3).trans e2))
