import OMAStatements.S_arxiv_2107_07747

open Set Cardinal TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_07747.main := by
  intro X _ _ hX hom U hU hne
  obtain ⟨x, hx⟩ := hne
  choose h hh using hom x
  let V (y : X) := h y '' U
  obtain ⟨I, hI, hi⟩ :=
    isOpen_iUnion_countable V (fun y => (h y).isOpenMap U hU)
  have hcover : ⋃ y ∈ I, V y = Set.univ := by
    rw [hi, iUnion_eq_univ_iff]
    exact fun y => ⟨y, x, hx, hh y⟩
  refine le_antisymm (mk_subtype_le U) ?_
  by_contra! hlt
  have hb : #(⋃ y ∈ I, V y) ≤ #I * #U :=
    (mk_biUnion_le V I).trans (mul_le_mul' le_rfl (ciSup_le' fun y => (mk_image_eq (h y).injective).le))
  rw [hcover, mk_univ] at hb
  exact (not_lt_of_ge hb)
    (mul_lt_of_lt hX.le ((le_aleph0_iff_set_countable.mpr hI).trans_lt hX) hlt)
