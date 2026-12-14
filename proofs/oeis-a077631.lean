import OMAStatements.S_oeis_a077631

open OMA.S_oeis_a077631

-- The period of the continued fraction of the square root of 242 is 10 (IsLeast plus a bounded decide),
-- so the period sum is 56, which exceeds the square root of 1215.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a077631.main) := fun h => by
  have e : cfPeriod 242 = 10 := IsLeast.csInf_eq ⟨by decide +kernel, fun b => by contrapose!; revert b; decide +kernel⟩
  have : cfPeriodSum 242 = 56 := by rw [cfPeriodSum, e]; decide +kernel
  have := (h 2 (by decide)).2
  norm_num [*, Real.lt_sqrt] at this
