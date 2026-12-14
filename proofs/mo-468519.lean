import OMAStatements.S_mo_468519

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_468519.main := by
  intro α M e he A
  have hi : M.Indep {e} := he.indep
  rw [Matroid.delete_indep_iff, hi.contract_indep_iff]
  by_cases heA : e ∈ A
  · have hU : A \ {e} ∪ {e} = A := Set.diff_union_of_subset (Set.singleton_subset_iff.mpr heA)
    have hD : Disjoint (A \ {e}) {e} := Set.disjoint_sdiff_left
    rw [hU]
    constructor
    · intro h
      exact Or.inr ⟨heA, hD, h⟩
    · rintro (⟨h1, _⟩ | ⟨_, _, h3⟩)
      · exact absurd heA h1
      · exact h3
  · have hD : Disjoint A {e} := Set.disjoint_singleton_right.mpr heA
    constructor
    · intro h
      exact Or.inl ⟨heA, h, hD⟩
    · rintro (⟨_, h2, _⟩ | ⟨h1, _⟩)
      · exact h2
      · exact absurd h1 heA
