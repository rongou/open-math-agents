import OMAStatements.S_mo_322734
open OMA.S_mo_322734 in
theorem OMA.solution : type_of% @OMA.S_mo_322734.main := by
  refine ⟨3, {(0, 1), (1, 2), (2, 0)}, by decide, 0, 2, by decide, by decide, 3, 2,
    ⟨⟨by decide, ![0, 1, 2], ?_⟩, ?_⟩, ⟨⟨by decide, ![0, 1, 1], ?_⟩, ?_⟩, by decide⟩
  any_goals (unfold majorityColouring; decide)
  all_goals (rintro k ⟨hk, c, hc⟩; unfold majorityColouring at hc; by_contra!; interval_cases k <;> revert hc c <;> decide)
