import OMAStatements.S_mo_230380

/-!
Proof for MathOverflow 230380: splitting the pulled-back idempotent `F.preimage (r ≫ i)` in
an idempotent-complete category `C` exhibits every retract `Y` of `F.obj X` as isomorphic to
`F.obj X'`, giving `F.EssSurj` and hence `F.IsEquivalence`.
Credit: @yhay81
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_230380.main := by
  intro C D _ _ _ F _ _ hret
  have hess : F.EssSurj := by
    refine ⟨fun Y => ?_⟩
    obtain ⟨X, ⟨R⟩⟩ := hret Y
    let e : F.obj X ⟶ F.obj X := R.r ≫ R.i
    have he : e ≫ e = e := by
      dsimp [e]
      rw [Category.assoc, ← Category.assoc R.i R.r R.i, R.retract, Category.id_comp]
    let e' : X ⟶ X := F.preimage e
    have he' : e' ≫ e' = e' := by
      apply F.map_injective
      rw [F.map_comp, F.map_preimage, he]
    obtain ⟨X', i', r', hi'r', hr'i'⟩ := IsIdempotentComplete.idempotents_split X e' he'
    have hmap : F.map r' ≫ F.map i' = R.r ≫ R.i := by
      rw [← F.map_comp, hr'i', F.map_preimage]
    refine ⟨X', ⟨{
      hom := F.map i' ≫ R.r
      inv := R.i ≫ F.map r'
      hom_inv_id := by
        calc (F.map i' ≫ R.r) ≫ (R.i ≫ F.map r')
            = F.map i' ≫ (R.r ≫ R.i) ≫ F.map r' := by simp [Category.assoc]
          _ = F.map i' ≫ (F.map r' ≫ F.map i') ≫ F.map r' := by rw [← hmap]
          _ = (F.map i' ≫ F.map r') ≫ (F.map i' ≫ F.map r') := by simp [Category.assoc]
          _ = F.map (i' ≫ r') ≫ F.map (i' ≫ r') := by rw [← F.map_comp]
          _ = 𝟙 (F.obj X') := by rw [hi'r', F.map_id, Category.comp_id]
      inv_hom_id := by
        calc (R.i ≫ F.map r') ≫ (F.map i' ≫ R.r)
            = R.i ≫ (F.map r' ≫ F.map i') ≫ R.r := by simp [Category.assoc]
          _ = R.i ≫ (R.r ≫ R.i) ≫ R.r := by rw [hmap]
          _ = (R.i ≫ R.r) ≫ (R.i ≫ R.r) := by simp [Category.assoc]
          _ = 𝟙 Y := by rw [R.retract, Category.comp_id]
    }⟩⟩
  exact ⟨hess, ⟨inferInstance, inferInstance, hess⟩⟩
