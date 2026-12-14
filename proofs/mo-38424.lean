import OMAStatements.S_mo_38424

open OMA.S_mo_38424 CategoryTheory Limits

private theorem membership_map (A : Type) :
    (fun s : Set A => {x | ∃ r : mems A, r.val.1 = s ∧ r.val.2 = x}) = id := by
  funext s
  ext x
  constructor
  · rintro ⟨⟨⟨r,y⟩,h⟩,rfl,rfl⟩
    exact h
  · intro hx
    exact ⟨⟨(s,x), hx⟩, rfl, rfl⟩


private theorem first_preserves : PreservesFiniteLimits (CategoryTheory.Prod.fst Type Type) := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  let pair (s : Cone (K ⋙ CategoryTheory.Prod.fst Type Type)) : Cone K :=
    { pt := (s.pt, c.pt.2)
      π :=
        { app := fun j => (s.π.app j, (c.π.app j).2)
          naturality := by
            intro i j f
            have h := congrArg Prod.snd (c.π.naturality f)
            exact Prod.ext (s.π.naturality f) h } }
  refine ⟨{ lift := fun s => (hc.lift (pair s)).1, fac := ?_, uniq := ?_ }⟩
  · intro s j
    exact congrArg Prod.fst (hc.fac (pair s) j)
  · intro s m hm
    have hu := hc.uniq (pair s) (m, 𝟙 _) (fun j => Prod.ext (hm j) (Category.id_comp _))
    exact congrArg Prod.fst hu

private theorem second_preserves : PreservesFiniteLimits (CategoryTheory.Prod.snd Type Type) := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  let pair (s : Cone (K ⋙ CategoryTheory.Prod.snd Type Type)) : Cone K :=
    { pt := (c.pt.1, s.pt)
      π :=
        { app := fun j => ((c.π.app j).1, s.π.app j)
          naturality := by
            intro i j f
            have h := congrArg Prod.fst (c.π.naturality f)
            exact Prod.ext h (s.π.naturality f) } }
  refine ⟨{ lift := fun s => (hc.lift (pair s)).2, fac := ?_, uniq := ?_ }⟩
  · intro s j
    exact congrArg Prod.snd (hc.fac (pair s) j)
  · intro s m hm
    have hu := hc.uniq (pair s) (𝟙 _, m) (fun j => Prod.ext (Category.id_comp _) (hm j))
    exact congrArg Prod.snd hu

private def firstModel : Models := ⟨CategoryTheory.Prod.fst Type Type, by
  refine ⟨first_preserves, ?_, ?_, ⟨()⟩, (by change Subsingleton Unit; infer_instance)⟩
  · intro X
    change Function.Bijective
      (fun s : Set X.1 => {x | ∃ r : mems X.1, r.val.1 = s ∧ r.val.2 = x})
    rw [membership_map]
    exact Function.bijective_id
  · intro X Y
    change Function.Bijective (Sum.elim (@Sum.inl X.1 Y.1) Sum.inr)
    convert Function.bijective_id using 1
    funext x
    cases x <;> rfl⟩

private def secondModel : Models := ⟨CategoryTheory.Prod.snd Type Type, by
  refine ⟨second_preserves, ?_, ?_, ⟨()⟩, (by change Subsingleton Unit; infer_instance)⟩
  · intro X
    change Function.Bijective
      (fun s : Set X.2 => {x | ∃ r : mems X.2, r.val.1 = s ∧ r.val.2 = x})
    rw [membership_map]
    exact Function.bijective_id
  · intro X Y
    change Function.Bijective (Sum.elim (@Sum.inl X.2 Y.2) Sum.inr)
    convert Function.bijective_id using 1
    funext x
    cases x <;> rfl⟩

private abbrev L : E := (Unit, Empty)
private abbrev R : E := (Empty, Unit)
private abbrev terminalPair : E := (Unit, Unit)

private def sumIso : plus L R ≅ terminalPair where
  hom := (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))
  inv := (TypeCat.ofHom (fun _ => Sum.inl ()), TypeCat.ofHom (fun _ => Sum.inr ()))
  hom_inv_id := by
    apply Prod.ext
    · apply ConcreteCategory.hom_ext
      intro x
      cases x with
      | inl a => cases a; rfl
      | inr e => exact e.elim
    · apply ConcreteCategory.hom_ext
      intro x
      cases x with
      | inl e => exact e.elim
      | inr a => cases a; rfl
  inv_hom_id := by
    apply Prod.ext <;> apply ConcreteCategory.hom_ext <;> intro x <;> cases x <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  constructor
  · intro h
    let P := firstModel ⨯ secondModel
    let f : P ⟶ firstModel := prod.fst
    let g : P ⟶ secondModel := prod.snd
    let F := P.obj
    obtain ⟨z⟩ := P.property.2.2.2.1
    obtain ⟨s, _⟩ := (P.property.2.2.1 L R).surjective (F.map sumIso.inv z)
    exact (Sum.elim (g.hom.app L) (f.hom.app R) s : Empty).elim
  · intro h
    let P := firstModel ⨿ secondModel
    let f : firstModel ⟶ P := coprod.inl
    let g : secondModel ⟶ P := coprod.inr
    let F := P.obj
    let x : F.obj L := f.hom.app L ()
    let y : F.obj R := g.hom.app R ()
    let b := Sum.elim (F.map (OMA.S_mo_38424.inl L R)) (F.map (OMA.S_mo_38424.inr L R))
    let : Subsingleton (F.obj terminalPair) := P.property.2.2.2.2
    have hm : Function.Injective (F.map sumIso.hom) := by
      intro u v huv
      have hv := congrArg (F.map sumIso.inv) huv
      change ((F.map sumIso.hom) ≫ (F.map sumIso.inv)) u =
        ((F.map sumIso.hom) ≫ (F.map sumIso.inv)) v at hv
      rwa [← F.map_comp, sumIso.hom_inv_id, F.map_id] at hv
    have he : b (Sum.inl x) = b (Sum.inr y) := hm (Subsingleton.elim _ _)
    exact Sum.inl_ne_inr ((P.property.2.2.1 L R).injective he)
