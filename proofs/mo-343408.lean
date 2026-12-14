import OMAStatements.S_mo_343408
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Limits OMA.S_mo_343408

theorem OMA.x202_wd {C D : Type} [SmallCategory C] [SmallCategory D] {S : D}
    (s : Cocone ((Functor.const C).obj S)) (a b : C) (h : Zigzag a b) :
    s.ι.app a = s.ι.app b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    rcases hbc with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have := s.w f
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
      exact this.symm
    · have := s.w f
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at this
      exact this

noncomputable def OMA.x202_desc {C D : Type} [SmallCategory C] [SmallCategory D]
    [HasCoproducts.{0} D] {S : D} (s : Cocone ((Functor.const C).obj S)) :
    (∐ (fun _ : ConnectedComponents C => S)) ⟶ s.pt :=
  Sigma.desc (fun c => Quotient.lift (s := Zigzag.setoid C) (fun j => s.ι.app j)
    (fun a b h => OMA.x202_wd s a b h) c)

noncomputable def OMA.x202_isColimit (C : Type) [SmallCategory C] {D : Type} [SmallCategory D]
    [HasCoproducts.{0} D] (S : D) : IsColimit (OMA.S_mo_343408.constCocone C S) where
  desc s := OMA.x202_desc s
  fac s j := by
    simp only [OMA.S_mo_343408.constCocone, OMA.x202_desc, Sigma.ι_desc]
    rfl
  uniq s m hm := by
    apply Sigma.hom_ext
    intro c
    induction c using Quotient.inductionOn with
    | h j =>
      have := hm j
      simp only [OMA.S_mo_343408.constCocone] at this
      rw [OMA.x202_desc]
      exact this.trans (Sigma.ι_desc (fun c => Quotient.lift (s := Zigzag.setoid C) (fun j => s.ι.app j)
        (fun a b h => OMA.x202_wd s a b h) c) (CategoryTheory.ConnectedComponents.mk j)).symm

theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  refine ⟨⟨OMA.x202_isColimit C S⟩, fun hC => ?_⟩
  obtain ⟨j0⟩ := (inferInstance : Nonempty C)
  let u : Unique (ConnectedComponents C) :=
    { default := Quotient.mk _ j0
      uniq := fun c => by
        induction c using Quotient.inductionOn with
        | h j => exact Quotient.sound (isPreconnected_zigzag j j0) }
  exact ⟨coproductUniqueIso (fun _ : ConnectedComponents C => S)⟩
