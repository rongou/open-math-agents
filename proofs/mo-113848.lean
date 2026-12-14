import OMAStatements.S_mo_113848

open OMA.S_mo_113848 Set

theorem OMA.solution : type_of% @OMA.S_mo_113848.main := by
  intro X
  constructor
  · intro H
    by_contra hX
    rw [not_finite_iff_infinite] at hX
    obtain ⟨A, hA, hub, hleast⟩ := H {C | ∃ R, R.Finite ∧ C = {R}}
      (by rintro _ ⟨R, _, rfl⟩; exact IsAntichain.singleton)
    obtain ⟨a, ha, -⟩ := hub {∅} ⟨∅, by simp⟩ ∅ rfl
    have hainf : a.Infinite := fun hfin => by
      obtain ⟨z, hz⟩ := hfin.infinite_compl.nonempty
      obtain ⟨a', ha', hsub⟩ := hub {insert z a} ⟨insert z a, hfin.insert z, rfl⟩ (insert z a) rfl
      by_cases h : a = a'
      · exact hz (h ▸ hsub (mem_insert z a))
      · exact hA ha ha' h fun x hx => hsub (mem_insert_of_mem z hx)
    have hV : IsAntichain (· ⊆ ·) {S : Set X | ∃ x ∈ a, S = {x}ᶜ} := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne hle
      exact hle (fun h => hne (h ▸ rfl)) rfl
    obtain ⟨S, ⟨x, hxa, rfl⟩, hsub⟩ := hleast _ hV (by
      rintro _ ⟨R, hR, rfl⟩ _ rfl
      obtain ⟨x, hxa, hxR⟩ := (hainf.sdiff hR).nonempty
      exact ⟨{x}ᶜ, ⟨x, hxa, rfl⟩, fun y hy hyx => hxR (hyx ▸ hy)⟩) a ha
    exact hsub hxa rfl
  · intro hX Q _
    refine ⟨{b | Maximal (· ∈ ⋃₀ Q) b}, fun _ hb _ hb' hne hle => hne (le_antisymm hle (hb.2 hb'.1 hle)),
      fun C hC c hc => let ⟨b, hcb, hb⟩ := (Set.toFinite _).exists_le_maximal (mem_sUnion.2 ⟨C, hC, hc⟩); ⟨b, hb, hcb⟩,
      fun U _ hU a ha => let ⟨C, hC, haC⟩ := mem_sUnion.1 ha.1; hU C hC a haC⟩
