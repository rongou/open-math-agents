import OMAStatements.S_mo_335432

theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    simp only [OMA.S_mo_335432.affineMonodromy, OMA.S_mo_335432.verticalFlow]
    exact Prod.ext rfl (by ring)
  · intro t p hp
    simp only [OMA.S_mo_335432.hypAreaDensity, OMA.S_mo_335432.verticalFlow]
    have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
    have hy : p.2 ≠ 0 := ne_of_gt hp
    rw [zpow_neg, zpow_neg, zpow_two, zpow_two, Real.exp_neg]
    field_simp [hexp, hy]
  · intro X _ μ E t hpos hfin hE ht ⟨φ, hsurj, hcontr⟩
    have hEc_eq : μ Eᶜ = μ Set.univ := by
      have hsub : μ Set.univ ≤ μ Eᶜ + μ E := by
        calc μ Set.univ = μ (Eᶜ ∪ E) := by rw [Set.compl_union_self]
          _ ≤ μ Eᶜ + μ E := MeasureTheory.measure_union_le Eᶜ E
      have hle : μ Eᶜ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ Eᶜ)
      rw [hE, add_zero] at hsub
      exact le_antisymm hle hsub
    rw [hsurj, hEc_eq] at hcontr
    have hlt : ENNReal.ofReal (Real.exp (-t)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
    have hne0 : μ Set.univ ≠ 0 := ne_of_gt hpos
    have hnetop : μ Set.univ ≠ ⊤ := ne_of_lt hfin
    have hstrict : μ Set.univ * ENNReal.ofReal (Real.exp (-t)) < μ Set.univ * 1 :=
      ENNReal.mul_lt_mul_right hne0 hnetop hlt
    rw [mul_one, mul_comm, ← hcontr] at hstrict
    exact lt_irrefl _ hstrict
