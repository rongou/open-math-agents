import OMAStatements.S_mo_312051

namespace OMA.S312051Aux

open CategoryTheory Limits

structure Obj : Type 1 where
  x : Type

instance cat : Category.{0} Obj where
  Hom X Y := PLift (X = Y) × Bool
  id X := (⟨rfl⟩, false)
  comp f g := (⟨f.1.down.trans g.1.down⟩, xor f.2 g.2)
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by simp [Bool.xor_assoc]

instance allIso {X Y : Obj} (f : X ⟶ Y) : IsIso f :=
  ⟨⟨((⟨f.1.down.symm⟩, f.2) : Y ⟶ X), by
    refine ⟨?_, ?_⟩ <;> (show (_, _) = (_, _); simp)⟩⟩

def U : Obj ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (fun b => xor f.2 b)
  map_id _ := by ext b; show xor false b = b; simp
  map_comp f g := by
    ext b
    simp
    show xor (xor f.2 g.2) b = xor g.2 (xor f.2 b)
    cases f.2 <;> cases g.2 <;> simp

noncomputable def isLimitAllIso {C : Type*} [Category C] {J : Type} [SmallCategory J] [IsConnected J]
    {F : J ⥤ C} (c : Cone F) (h : ∀ j, IsIso (c.π.app j)) : IsLimit c := by
  have key : ∀ (s : Cone F) (j : J), s.π.app j ≫ inv (c.π.app j) =
      s.π.app (Classical.arbitrary J) ≫ inv (c.π.app (Classical.arbitrary J)) := by
    intro s j
    apply constant_of_preserves_morphisms (fun j => s.π.app j ≫ inv (c.π.app j))
    intro j1 j2 f
    have e : F.map f = inv (c.π.app j1) ≫ c.π.app j2 := by rw [← c.w f]; simp
    show s.π.app j1 ≫ inv (c.π.app j1) = s.π.app j2 ≫ inv (c.π.app j2)
    rw [← s.w f, e]; simp
  exact
  { lift := fun s => s.π.app (Classical.arbitrary J) ≫ inv (c.π.app (Classical.arbitrary J))
    fac := fun s j => by rw [← key s j]; simp
    uniq := fun s m hm => by rw [← hm (Classical.arbitrary J)]; simp }

end OMA.S312051Aux

open CategoryTheory Limits OMA.S312051Aux in
theorem OMA.solution : type_of% @OMA.S_mo_312051.main := by
  refine ⟨Obj, cat, U, ?_, ?_, ?_, ?_⟩
  · constructor
    intro X Y f g h
    have h' := congrArg (fun φ => φ false) h
    have this : f.2 = g.2 := by
      change xor f.2 false = xor g.2 false at h'
      simpa using h'
    exact Prod.ext (Subsingleton.elim _ _) this
  · exact ⟨fun f _ => inferInstance⟩
  · intro J _ _
    constructor
    intro F
    constructor
    intro c _
    exact ⟨isLimitAllIso _ (fun j => Functor.map_isIso U (c.π.app j))⟩
  · rintro ⟨S, hS, hsep⟩
    have hall : ∀ X : Obj, S X := by
      intro X
      by_contra hX
      have := hsep (X := X) (Y := X) ((⟨rfl⟩, false) : X ⟶ X) ((⟨rfl⟩, true) : X ⟶ X) (by
        intro G hG h
        exfalso
        have : G = X := h.1.down
        subst this
        exact hX hG)
      exact Bool.false_ne_true (congrArg Prod.snd this)
    have h1 : Small.{0} Obj := by
      refine small_of_surjective (f := fun Z : S.FullSubcategory => Z.obj) ?_
      intro X; exact ⟨⟨X, hall X⟩, rfl⟩
    have h2 : Small.{0} Type := small_of_surjective (f := Obj.x) (fun T => ⟨⟨T⟩, rfl⟩)
    exact not_small_type.{0, 0} h2
