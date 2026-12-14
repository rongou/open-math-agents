import OMAStatements.S_mo_153349

open OMA.S_mo_153349

theorem OMA.solution : type_of% @OMA.S_mo_153349.main := by
  intro I _ willing
  have silent : ∀ d, ∀ s : Set I, s.Infinite → ∀ i, ¬ raises willing d s i := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro s hs i hr
      rw [raises] at hr
      have other (t : Set I) (ht : t.Infinite)
          (he : ∀ j, j ≠ i → (j ∈ t ↔ j ∈ s)) : i ∈ t ↔ i ∈ s := by
        apply hr.2 t ht.nonempty he
        intro b hb j _
        simp [ih b hb t ht j, ih b hb s hs j]
      by_cases hi : i ∈ s
      · have e := other (s \ {i}) (hs.sdiff (Set.finite_singleton i))
            (by grind)
        simpa using e.mpr hi
      · have e := other (insert i s) (hs.mono (Set.subset_insert i s))
            (by grind)
        exact hi (e.mp (by simp))
  rintro ⟨d, i, h⟩
  exact silent d _ Set.infinite_univ i h

