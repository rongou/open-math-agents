import OMAStatements.S_mo_379520

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, ?_⟩
    have hb : b ∈ Finset.univ.filter (fun v => G.Adj a v ∧ G.Adj c v) := by
      simp [hab, hbc.symm]
    have hd : d ∈ Finset.univ.filter (fun v => G.Adj a v ∧ G.Adj c v) := by
      simp [hda.symm, hcd]
    exact Finset.one_lt_card.mpr ⟨b, hb, d, hd, hbd⟩
  · rintro ⟨a, c, hac, hcard⟩
    rcases Finset.one_lt_card.mp hcard with ⟨b, hb, d, hd, hbd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    refine ⟨a, b, c, d, hb.1.ne, hac, hd.1.ne, hb.2.ne.symm, hbd, hd.2.ne,
      hb.1, hb.2.symm, hd.2, hd.1.symm⟩
