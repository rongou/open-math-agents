import OMAStatements.S_mo_355818

open OMA.S_mo_355818

theorem OMA.solution : type_of% @OMA.S_mo_355818.main := by
  intro X _ ι V W J hVJ hJW hV hW hc hcl hfr
  have h3 : ∀ i, {j | (J j ∩ J i).Nonempty}.Finite := by
    intro i
    exact ((hW.finite_nonempty_inter_compact (hc i))).subset (by
      intro j hj
      obtain ⟨x, hx1, hx2⟩ := hj
      exact ⟨x, hJW j hx1, hx2⟩)
  refine ⟨fun x => ?_, hW.subset hJW, h3, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := hV x
    exact ⟨i, hVJ i hi⟩
  · have hS : ({j | (J j ∩ J i).Nonempty} ∩ {j | j ≠ i}).Finite := (h3 i).inter_of_left _
    refine (hS.biUnion (fun j hj => hfr i j (Ne.symm hj.2))).subset ?_
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨j, hj, hx⟩ := hx
    have hxi : x ∈ J i := (hcl i).frontier_subset hx.1
    have hxj : x ∈ J j := (hcl j).frontier_subset hx.2
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
    exact ⟨j, ⟨⟨x, hxj, hxi⟩, hj⟩, hx⟩
