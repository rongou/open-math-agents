import OMAStatements.S_mo_499501

open CategoryTheory CategoryTheory.Limits OMA.S_mo_499501

theorem OMA.solution : type_of% @OMA.S_mo_499501.main := by
  intro C _ _ F P hP A'' A f hf
  induction hf with
  | id X =>
    intro A' h x' x'' hEq
    let l : A' ⟶ pullback h (𝟙 X) := pullback.lift (𝟙 A') h (by simp)
    refine ⟨F.map l x', ?_, ?_⟩
    · change (F.map l ≫ F.map (pullback.fst h (𝟙 X))) x' = x'
      rw [← F.map_comp, pullback.lift_fst, F.map_id]
      rfl
    · change (F.map l ≫ F.map (pullback.snd h (𝟙 X))) x' = x''
      rw [← F.map_comp, pullback.lift_snd]
      rw [hEq, F.map_id]
      rfl
  | @comp X Y Z g f hg hf ih =>
    intro A' h x' x'' hEq
    have hEq' : F.map h x' = F.map f (F.map g x'') := by
      simpa [F.map_comp] using hEq
    obtain ⟨y, hy1, hy2⟩ := ih h x' (F.map g x'') hEq'
    obtain ⟨w, hw1, hw2⟩ := hP g hg (pullback.snd h f) y x'' hy2
    let φ : pullback (pullback.snd h f) g ⟶ pullback h (g ≫ f) :=
      pullback.lift
        (pullback.fst (pullback.snd h f) g ≫ pullback.fst h f)
        (pullback.snd (pullback.snd h f) g)
        (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
            Category.assoc])
    refine ⟨F.map φ w, ?_, ?_⟩
    · change (F.map φ ≫ F.map (pullback.fst h (g ≫ f))) w = x'
      rw [← F.map_comp, pullback.lift_fst, F.map_comp]
      change F.map (pullback.fst h f) (F.map (pullback.fst (pullback.snd h f) g) w) = x'
      rw [hw1, hy1]
    · change (F.map φ ≫ F.map (pullback.snd h (g ≫ f))) w = x''
      rw [← F.map_comp, pullback.lift_snd]
      exact hw2
