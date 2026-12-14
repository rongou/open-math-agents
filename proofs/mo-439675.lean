import OMAStatements.S_mo_439675
open OMA.S_mo_439675 in
theorem OMA.solution : type_of% @OMA.S_mo_439675.main :=
  ⟨by decide, by unfold CoprimeFree; decide, by unfold CoprimeFree; decide, fun p _ h => by interval_cases p <;> decide⟩
