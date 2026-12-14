import OMAStatements.S_mo_190770

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, ?_⟩
  · intro g h hord
    have h2 := (orderOf_eq_prime_iff (p := 2)).mp hord
    clear hord
    revert h2
    revert g h
    decide
  · decide
