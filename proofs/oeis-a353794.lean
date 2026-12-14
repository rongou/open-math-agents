import OMAStatements.S_oeis_a353794

open OMA.S_oeis_a353794

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a353794.main) := by
  intro h
  apply h 0 (by decide)
  simp [a353793, a353794, a003961]
