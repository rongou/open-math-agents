import OMAStatements.S_mo_186038

open OMA.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy hagree
    apply propext
    constructor
    · intro hx
      apply (hx.union block.finite_toSet).subset
      intro n hn
      by_cases hb : n ∈ block
      · exact Or.inr hb
      · exact Or.inl ((hagree n hb).mpr hn)
    · intro hy
      exact hy.subset hxy
  · intro h
    have h1 := h ∅ Set.univ (Set.empty_subset _)
    have h2 : (∅ : Set ℕ).Finite := Set.finite_empty
    have h3 : (Set.univ : Set ℕ).Finite := by
      have : (fun x : Set ℕ => x.Finite) ∅ = (fun x : Set ℕ => x.Finite) Set.univ := h1
      simp only at this
      rw [← this]
      exact h2
    exact Set.infinite_univ h3
