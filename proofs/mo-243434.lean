import OMAStatements.S_mo_243434

/-! Restrict a cofinal family of small subsets along an embedding. The restricted
family is cofinal because each small subset embeds into the larger ground set.
This is Joel David Hamkins's argument at https://mathoverflow.net/a/243456. -/

open Cardinal OMA.S_mo_243434

theorem OMA.solution : type_of% @OMA.S_mo_243434.main := by
  intro κ _ X Y hXY
  obtain ⟨f⟩ := (le_def X Y).mp hXY
  let restrict (s : SmallSubsets κ Y) : SmallSubsets κ X :=
    ⟨f ⁻¹' s.1, (mk_preimage_of_injective f s.1 f.injective).trans_lt s.2⟩
  refine Order.le_cof_iff.mpr fun S hS => (Order.cof_le (s := restrict '' S) ?_).trans mk_image_le
  intro a
  obtain ⟨b, hb, hab⟩ := hS ⟨f '' a.1, mk_image_le.trans_lt a.2⟩
  exact ⟨_, Set.mem_image_of_mem restrict hb, fun _ hx => hab (Set.mem_image_of_mem f hx)⟩

