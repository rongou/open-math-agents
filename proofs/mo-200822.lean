import OMAStatements.S_mo_200822

open OMA.S_mo_200822

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  have key : (PMF.uniformOfFinset (colorings m n q) hn).toOuterMeasure {c | agrees d h c} =
      ((colorings m n q).filter (agrees d h)).card / ((colorings m n q).card : ENNReal) := by
    classical
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext c
    simp [Finset.mem_filter]
  refine ⟨key, ?_⟩
  rw [key]
  have hc : ((colorings m n q).card : ENNReal) ≠ 0 := by
    exact_mod_cast hn.card_pos.ne'
  have hfin : ((colorings m n q).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_pos_iff]
  simp only [ne_eq, hfin, not_false_eq_true, and_true, Nat.cast_eq_zero, Finset.card_eq_zero]
  constructor
  · intro hne
    obtain ⟨c, hcm⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [Finset.mem_filter] at hcm
    exact ⟨c, (Finset.mem_filter.mp hcm.1).2, hcm.2⟩
  · rintro ⟨c, hl, ha⟩
    apply Finset.nonempty_iff_ne_empty.mp
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, ha⟩⟩
