import OMAStatements.S_mo_509886

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_509886.main := by
  classical
  intro C _ _ _ rank hr he J _ _ F
  have : Nonempty J := IsSifted.nonempty
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
    Set.exists_max_image (Set.range F.obj) rank (Set.toFinite _) (Set.range_nonempty _)
  have same {k : J} (f : j ⟶ k) : F.obj k = F.obj j := by
    by_contra h
    exact (not_lt_of_ge (hj _ ⟨k, rfl⟩)) (hr (F.map f) (Ne.symm h))
  have canonical {X Y : C} (e : X = Y) (f : X ⟶ Y) : f = eqToHom e := by
    subst Y
    simpa using he X f
  let S (i : J) := StructuredArrow (j, i) (Functor.diag J)
  let leg (i : J) (a : S i) := F.map a.hom.2 ≫ eqToHom (same a.hom.1)
  have connected (i : J) : IsConnected (S i) := Functor.Final.out _
  have eqLeg (i : J) (a b : S i) : leg i a = leg i b := by
    have := connected i
    apply constant_of_preserves_morphisms (leg i) _ a b
    intro x y g
    have h := congrArg Prod.snd (StructuredArrow.w g)
    simp only [prod_comp_snd, Functor.diag_map] at h
    dsimp [leg]
    rw [← h, F.map_comp, Category.assoc,
      canonical ((same x.hom.1).trans (same y.hom.1).symm) (F.map g.right)]
    simp
  let span (i : J) : S i :=
    haveI := connected i
    Classical.arbitrary _
  let κ (i : J) := leg i (span i)
  have legs (i k : J) (f : j ⟶ k) (g : i ⟶ k) :
      κ i = F.map g ≫ eqToHom (same f) :=
    eqLeg i (span i) (StructuredArrow.mk (Y := k) (f, g))
  let c : Cocone F := ⟨F.obj j, ⟨κ, by
    intro x y f
    change F.map f ≫ κ y = κ x ≫ 𝟙 _
    rw [legs y _ (span y).hom.1 (span y).hom.2,
      legs x _ (span y).hom.1 (f ≫ (span y).hom.2)]
    simp⟩⟩
  refine HasColimit.mk ⟨c, ⟨fun s => s.ι.app j, ?_, ?_⟩⟩
  · intro s i
    change κ i ≫ s.ι.app j = s.ι.app i
    let a := span i
    rw [legs i _ a.hom.1 a.hom.2, ← s.w a.hom.1,
      canonical (same a.hom.1).symm (F.map a.hom.1)]
    simpa using s.w a.hom.2
  · intro s m hm
    have h := hm j
    change κ j ≫ m = s.ι.app j at h
    rw [legs j j (𝟙 j) (𝟙 j)] at h
    simpa using h
