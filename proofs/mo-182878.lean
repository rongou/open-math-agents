import OMAStatements.S_mo_182878

open OMA.S_mo_182878

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  have avoids_compl_of_candidate {s : Finset (Fin n)} (hs : s ∈ candidates B) :
      ∀ b ∈ B, ¬ b ⊆ sᶜ := by
    rcases hs with ⟨c, hc, rfl⟩
    intro b hb hsub
    have hmem : c ⟨b, hb⟩ ∈ B.attach.image c :=
      Finset.mem_image_of_mem c (Finset.mem_attach B ⟨b, hb⟩)
    exact Finset.mem_compl.mp (hsub (hc ⟨b, hb⟩)) hmem
  have candidate_subset_compl (y : Finset (Fin n)) (hy : ∀ b ∈ B, ¬ b ⊆ y) :
      ∃ s ∈ candidates B, s ⊆ yᶜ := by
    have hex (b : B) : ∃ a ∈ b.val, a ∉ y := Finset.not_subset.mp (hy b.val b.property)
    choose c hc hcy using hex
    refine ⟨B.attach.image c, ⟨c, hc, rfl⟩, ?_⟩
    intro a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_compl.mpr (hcy b)
  constructor
  · rintro ⟨hx, hmax⟩
    have candidate_eq (s : Finset (Fin n)) (hs : s ∈ candidates B) (hsub : s ⊆ xᶜ) :
        s = xᶜ := by
      have heq := hmax sᶜ (Finset.subset_compl_comm.mp hsub) (avoids_compl_of_candidate hs)
      rw [← heq, compl_compl]
    obtain ⟨s, hs, hsub⟩ := candidate_subset_compl x hx
    exact ⟨candidate_eq s hs hsub ▸ hs, candidate_eq⟩
  · rintro ⟨hx, hmin⟩
    refine ⟨?_, ?_⟩
    · simpa only [compl_compl] using avoids_compl_of_candidate hx
    · intro y hxy hy
      obtain ⟨s, hs, hsub⟩ := candidate_subset_compl y hy
      have hyx : yᶜ ⊆ xᶜ := Finset.compl_subset_compl.mpr hxy
      have heq := hmin s hs (hsub.trans hyx)
      exact compl_injective (Finset.Subset.antisymm hyx (heq ▸ hsub))
