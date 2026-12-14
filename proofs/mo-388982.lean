import OMAStatements.S_mo_388982

theorem OMA.solution : type_of% @OMA.S_mo_388982.main := by
  intro M m x h h'
  have := (ZMod.natCast_eq_natCast_iff' _ _ 8).2 (Nat.ModEq.of_dvd h h')
  push_cast at this
  generalize (x : ZMod 8) = a, (m : ZMod 8) = b at this
  revert a b; decide
