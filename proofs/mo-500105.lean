import OMAStatements.S_mo_500105

-- The lax monoidal functor from the Option applicative never has a singleton value type.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500105.main) := fun h =>
  let ⟨A, h⟩ := h (CategoryTheory.ofTypeFunctor Option)
  let ⟨u⟩ := h A
  nomatch (u.2 none).trans (u.2 (some id)).symm
