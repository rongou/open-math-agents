import OMAStatements.S_mo_354796

/-!
Credit: @gearashi

The sets of edges containing each matching are intervals in the Boolean
lattice. For the upper bound, every matching in a graph missing a fixed
row projects to at most n-1 rows.
-/

open OMA.S_mo_354796 Finset

theorem OMA.solution : type_of% @OMA.S_mo_354796.main := by
  classical
  constructor
  · intro n k _
    rw [graphs, inclusion_exclusion_card_biUnion]
    apply sum_congr rfl
    intro t _
    congr 1
    have h : t.val.inf' (mem_filter.mp t.prop).2 (fun e => Icc e (univ : Edges n)) =
        Icc (t.val.biUnion id) univ := by ext; simp [mem_inf',biUnion_subset_iff_forall_subset]
    simp [h,card_Icc_finset]
  · intro m
    let U := univ.erase (0 : Fin (m+1))
    let R : Edges (m+1) := U ×ˢ univ
    have sub : graphs (m+1) (m+1) ⊆ R.powersetᶜ := by
      intro g hg
      obtain ⟨p,hp,hg⟩ := mem_biUnion.mp hg
      rw [mem_compl]
      intro free
      have rows : p.image Prod.fst ⊆ U := by
        rintro i hi
        obtain ⟨e,he,rfl⟩ := mem_image.mp hi
        exact (mem_product.mp (mem_powerset.mp free ((mem_Icc.mp hg).1 he))).1
      have many := card_le_card rows
      rw [(mem_filter.mp hp).2.2.1] at many
      simp [U] at many
    simpa [R,U,card_compl] using card_le_card sub
