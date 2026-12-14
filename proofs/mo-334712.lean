import OMAStatements.S_mo_334712

open OMA.S_mo_334712

theorem OMA.solution : type_of% @OMA.S_mo_334712.main := by
  intro C _ _ _
  have : CategoryTheory.Limits.HasBinaryProducts C :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks C
  have : CategoryTheory.Limits.HasFiniteProducts C :=
    CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal
  let m : CategoryTheory.CartesianMonoidalCategory C :=
    CategoryTheory.CartesianMonoidalCategory.ofHasFiniteProducts
  let : CategoryTheory.BraidedCategory C :=
    CategoryTheory.BraidedCategory.ofCartesianMonoidalCategory
  exact ⟨m, ⟨CategoryTheory.CartesianMonoidalCategory.toSymmetricCategory⟩⟩
