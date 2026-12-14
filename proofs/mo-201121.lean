import OMAStatements.S_mo_201121

open OMA.S_mo_201121

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201121.main) := fun h =>
  h 8 5 (by norm_num) (by norm_num) ⟨fun A => ((List.finRange 8).filter (· ∈ A)).foldr (· ^^^ ·) 0,
    by unfold GoodChoice; decide +kernel⟩
