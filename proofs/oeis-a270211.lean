import OMAStatements.S_oeis_a270211

-- The closed form at n = 6 is 15755/3, which cannot equal a natural count.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270211.main) := by
  intro h
  have e := congrArg Rat.den (h 6 (by decide))
  rw [Rat.den_natCast] at e
  revert e
  decide +kernel
