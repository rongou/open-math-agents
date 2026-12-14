import OMAStatements.S_mo_231256

open OMA.S_mo_231256

theorem OMA.solution : type_of% @OMA.S_mo_231256.main := by
  intro R _ _ _ _
  classical
  constructor
  · intro h
    by_cases hs : ({I : Ideal Rᵐᵒᵖ | I.IsMaximal} : Set (Ideal Rᵐᵒᵖ)).Subsingleton
    · exact hs.finite
    · obtain ⟨I, hI, J, hJ, hn⟩ := Set.not_subsingleton_iff.mp hs
      change I.IsMaximal at hI
      change J.IsMaximal at hJ
      have ht := hI.coprime_of_ne hJ hn
      have hm : (1 : Rᵐᵒᵖ) ∈ I ⊔ J := by rw [ht]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
      have ha0 : a ≠ 0 := by
        intro he
        have he' : b = 1 := by simpa [he] using hab
        exact J.ne_top_iff_one.mp hJ.ne_top (he' ▸ hb)
      have hb0 : b ≠ 0 := by
        intro he
        have he' : a = 1 := by simpa [he] using hab
        exact I.ne_top_iff_one.mp hI.ne_top (he' ▸ ha)
      have hau : ¬ IsUnit a := fun hu => hI.ne_top (I.eq_top_of_isUnit_mem ha hu)
      have hbu : ¬ IsUnit b := fun hu => hJ.ne_top (J.eq_top_of_isUnit_mem hb hu)
      apply ((h a ha0 hau).union (h b hb0 hbu)).subset
      intro K hK
      change K.IsMaximal at hK
      by_cases hka : a ∈ K
      · right
        exact ⟨hK, fun hkb => K.ne_top_iff_one.mp hK.ne_top (hab ▸ K.add_mem hka hkb)⟩
      · left
        exact ⟨hK, hka⟩
  · intro h a _ _
    exact h.subset fun I hI => hI.1
