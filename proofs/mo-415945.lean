import OMAStatements.S_mo_415945

-- A complex place of `L` lies over the real place of `ℚ`, so it is ramified; then its
-- stabilizer has order 2 and the Galois group has even order.

open NumberField NumberField.InfinitePlace in
theorem OMA.solution : type_of% @OMA.S_mo_415945.main := by
  intro L _ _ _ hodd
  refine ⟨fun w => ?_⟩
  by_contra h
  have hc : IsComplex w := not_isReal_iff_isComplex.1 h
  have hr : ¬ IsUnramified ℚ w :=
    not_isUnramified_iff.2 ⟨hc, IsTotallyReal.isReal _⟩
  have he := even_nat_card_aut_of_not_isUnramified hr
  exact (Nat.not_even_iff_odd.2 hodd) he
