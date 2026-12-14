import OMAStatements.S_mo_218327

open OMA.S_mo_218327
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_218327.main := by
  intro Y X _ _ f x h k h0 h1 hx k0 hfk
  refine ⟨⟨fun p => ⟨k (1, p.1.1), by rw [hfk, h1]⟩, by fun_prop⟩, ?_, ?_⟩
  · refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun q => ⟨k (q.1, q.2.1), by rw [hfk, q.2.2, hx]⟩
        continuous_toFun := by fun_prop
        map_zero_left := by intro y; apply Subtype.ext; simp [k0]
        map_one_left := by intro y; rfl }⟩
  · have hc : Continuous fun q : I × HF f x => (⟨fun u => h (q.1, q.2.1.2 u), by fun_prop⟩ : C(I, X)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      show Continuous fun z : (I × HF f x) × I => h (z.1.1, z.1.2.1.2 z.2)
      fun_prop
    refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun q => ⟨(k (q.1, q.2.1.1), ⟨fun u => h (q.1, q.2.1.2 u), by fun_prop⟩),
          by simp [hfk, q.2.2.1], by simp [q.2.2.2, hx]⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact Continuous.prodMk (by fun_prop) hc
        map_zero_left := by
          intro p; apply Subtype.ext; apply Prod.ext
          · simp [k0]
          · ext u; simp [h0]
        map_one_left := by
          intro p; apply Subtype.ext; apply Prod.ext
          · rfl
          · ext u; simp [h1, OMA.S_mo_218327.cmp] }⟩
