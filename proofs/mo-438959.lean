import OMAStatements.S_mo_438959

open OMA.S_mo_438959

theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have h : mappingSet n i i = {{i}} := by
      ext S
      simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro ⟨hi, _, hle⟩
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => le_antisymm (hle x hx).2 (hle x hx).1, fun hx => hx ▸ hi⟩
      · rintro rfl
        exact ⟨Finset.mem_singleton_self i, Finset.mem_singleton_self i, fun x hx => by
          rw [Finset.mem_singleton.mp hx]; exact ⟨le_rfl, le_rfl⟩⟩
    rw [h, Finset.card_singleton]
  · intro hij
    let f : Finset (Fin n) → Finset (Fin n) := fun T => insert i (insert j T)
    have himg : mappingSet n i j = (Finset.Ioo i j).powerset.image f := by
      ext S
      simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_image]
      constructor
      · intro ⟨hi, hj, hle⟩
        refine ⟨(S.erase i).erase j, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_erase] at hx
          simp only [Finset.mem_Ioo]
          exact ⟨lt_of_le_of_ne (hle x hx.2.2).1 (Ne.symm hx.2.1),
            lt_of_le_of_ne (hle x hx.2.2).2 hx.1⟩
        · ext x
          simp only [f, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨_, _, hx⟩)
            · exact hi
            · exact hj
            · exact hx
          · intro hx
            by_cases hxi : x = i
            · exact Or.inl hxi
            · by_cases hxj : x = j
              · exact Or.inr (Or.inl hxj)
              · exact Or.inr (Or.inr ⟨hxj, hxi, hx⟩)
      · rintro ⟨T, hT, rfl⟩
        refine ⟨Finset.mem_insert_self i _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self j _), ?_⟩
        intro x hx
        simp only [f, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact ⟨le_rfl, hij.le⟩
        · exact ⟨hij.le, le_rfl⟩
        · have hmem := Finset.mem_Ioo.mp (hT hx)
          exact ⟨hmem.1.le, hmem.2.le⟩
    have hinj : Set.InjOn f ((Finset.Ioo i j).powerset : Set (Finset (Fin n))) := by
      intro T₁ hT₁ T₂ hT₂ heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      ext x
      constructor
      · intro hx
        have hmem := Finset.mem_Ioo.mp (hT₁ hx)
        have hx' : x ∈ f T₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        simp only [f, Finset.mem_insert] at hx'
        rcases hx' with rfl | rfl | hx'
        · exact absurd hmem.1 (lt_irrefl _)
        · exact absurd hmem.2 (lt_irrefl _)
        · exact hx'
      · intro hx
        have hmem := Finset.mem_Ioo.mp (hT₂ hx)
        have hx' : x ∈ f T₁ := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        simp only [f, Finset.mem_insert] at hx'
        rcases hx' with rfl | rfl | hx'
        · exact absurd hmem.1 (lt_irrefl _)
        · exact absurd hmem.2 (lt_irrefl _)
        · exact hx'
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_powerset, Fin.card_Ioo]
  · intro hji
    have h : mappingSet n i j = ∅ := by
      ext S
      simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro ⟨hi, _, hle⟩
      exact not_le.mpr hji (hle i hi).2
    rw [h, Finset.card_empty]
