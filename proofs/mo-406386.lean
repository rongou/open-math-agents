import OMAStatements.S_mo_406386

open OMA.S_mo_406386

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    simpa [koszulEntry] using h ∅ {i}
  · intro h t s
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    unfold koszulEntry
    refine m.sum_mem ?_
    intro i hi
    split
    · exact m.mul_mem_left _ (h i)
    · exact m.zero_mem
