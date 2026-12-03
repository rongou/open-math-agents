import OMAStatements.S_oeis_a088659

open OMA.S_oeis_a088659

set_option maxRecDepth 8000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088659.main) := by
  intro h
  have e := (h 35 (by decide)).1.2 37 (by decide)
  revert e
  simp only [b, proposedPeriod, Nat.choose_eq_fast_choose]
  decide +kernel
